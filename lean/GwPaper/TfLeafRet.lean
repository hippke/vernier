-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfRetPoly
import GwPaper.TfPowDefs

/-!
# Tf package `TfLeafRet` (numeric leaf: retained-power lower bounds at the 100 offset atoms)

Statement: `rhat_kj / 2^32 ≤ retCos2 (latMis amp μ_k σ_k ((j+1)/100))` for `k ≤ 1`, `j < 100` (`tfRhat k` in `TfPowDefs`,
data in `TfData`: `rhat = ⌊poly(m̂) 2^32⌋`, `m̂ = amp (√(μ t_j) + σ)² (1 + 1e-15)`,
`amp = 1 + 1e-6`, second design: σ = 0.3437 / 0.2557, so `m̂ ≤ 0.374`).

Proof plan (~150 lines). `latMis amp μ σ t = amp (√(μ t) + σ)²`. For each `(k, j)`: an upper bound `s_kj` (rational) of
`√(μ_k t_j)` (`Real.sqrt_le_sqrt`, `Real.sqrt_le_left`/`Real.sqrt_le_iff`: `μ t ≤ s²`), so `m ≤ m̂ := amp (s + σ)² ≤ 1`,
`retCos2` antitone (`ta_retCos2_antitone` from `GwPaper.TaMain`, or monotonicity of the polynomial on [0,1]: its
derivative `-1 + 2m/3 - m²/5 < 0`) gives `retCos2 m ≥ retCos2 m̂ ≥ poly(m̂) ≥ rhat/2^32` (`tf_retCos2_poly`).
Organisation: a Bool checker over `j` with rational `s_kj` chosen as `⌈√(μ t_j) 2^40⌉/2^40` computed by `Nat.sqrt`
(`decide +kernel`), plus a soundness lemma; or `interval_cases j` with `norm_num` (200 cases, slower). Note `poly` is
DEcreasing on [0,1], so `poly(m̂) ≤ poly(m)`, and `rhat ≤ poly(m̂) 2^32` is a rational check.
-/

open Real

namespace GwPaper.Ct

/-- Bool check for one atom (`T = 2^100` is the scale): `N = ⌊√q⌋ + 1` bounds `√(μ t)·T` from above, and the
polynomial lower bound at `m̂ = u/v` dominates `rhat/2^32`. -/
def tflrOk (T A S rh j : ℕ) : Bool :=
  let N := Nat.sqrt (A * (j + 1) * T ^ 2 / 10 ^ 19) + 1
  let P := N * 10 ^ 4 + S * T
  let Q := T * 10 ^ 4
  let u := (10 ^ 6 + 1) * P ^ 2
  let v := 10 ^ 6 * Q ^ 2
  decide (A * (j + 1) * T ^ 2 < 10 ^ 19 * N ^ 2) && decide (u ≤ v) &&
  decide (rh * 45 * v ^ 3 + 45 * u * v ^ 2 * 2 ^ 32 + 3 * u ^ 3 * 2 ^ 32 ≤ 2 ^ 32 * (45 * v ^ 3 + 15 * u ^ 2 * v))

def tflrAll (A S : ℕ) (l : List ℕ) : Bool :=
  (List.range 100).all fun j => tflrOk (2 ^ 100) A S (l.getD j 0) j

private lemma tflr_poly_anti {m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') (h1 : m' ≤ 1) :
    1 - m' + m' ^ 2 / 3 - m' ^ 3 / 15 ≤ 1 - m + m ^ 2 / 3 - m ^ 3 / 15 := by
  have hd : 0 ≤ m' - m := by linarith
  have : 0 ≤ (m' - m) * (1 - (m + m') / 3 + (m ^ 2 + m * m' + m' ^ 2) / 15) := by
    apply mul_nonneg hd
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h), sq_nonneg m, sq_nonneg m']
  nlinarith

private lemma tflr_sound (T A S rh j : ℕ) (hT : 0 < T) (hok : tflrOk T A S rh j = true) :
    (rh : ℝ) / 2 ^ 32 ≤ retCos2 (latMis (1 + 1 / 10 ^ 6) (A / 10 ^ 17) (S / 10 ^ 4) (((j : ℝ) + 1) / 100)) := by
  unfold tflrOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hq, hu⟩, hp⟩ := hok
  generalize Nat.sqrt (A * (j + 1) * T ^ 2 / 10 ^ 19) + 1 = N at hq hu hp
  generalize hu' : (10 ^ 6 + 1) * (N * 10 ^ 4 + S * T) ^ 2 = u at hu hp
  generalize hv : 10 ^ 6 * (T * 10 ^ 4) ^ 2 = v at hu hp
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hvpos : (0 : ℝ) < v := by rw [← hv]; push_cast; positivity
  have hmh : (u : ℝ) / v = (1 + 1 / 10 ^ 6) * ((N : ℝ) / T + (S : ℝ) / 10 ^ 4) ^ 2 := by
    rw [← hu', ← hv]; push_cast; field_simp; ring
  have hsq : Real.sqrt (((A : ℝ) / 10 ^ 17) * (((j : ℝ) + 1) / 100)) ≤ (N : ℝ) / T := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have hq' : (A : ℝ) * (j + 1) * (T : ℝ) ^ 2 < 10 ^ 19 * (N : ℝ) ^ 2 := by exact_mod_cast hq
    rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hq']
  have hm : latMis (1 + 1 / 10 ^ 6) (A / 10 ^ 17) (S / 10 ^ 4) (((j : ℝ) + 1) / 100) ≤ (u : ℝ) / v := by
    unfold latMis
    have h2 : Real.sqrt (((A : ℝ) / 10 ^ 17) * (((j : ℝ) + 1) / 100)) + (S : ℝ) / 10 ^ 4
        ≤ (N : ℝ) / T + (S : ℝ) / 10 ^ 4 := by linarith
    have h3 : 0 ≤ Real.sqrt (((A : ℝ) / 10 ^ 17) * (((j : ℝ) + 1) / 100)) + (S : ℝ) / 10 ^ 4 := by positivity
    have h4 := pow_le_pow_left₀ h3 h2 2
    rw [hmh]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hm1 : (u : ℝ) / v ≤ 1 := by
    rw [div_le_one hvpos]; exact_mod_cast hu
  have hm0 : 0 ≤ latMis (1 + 1 / 10 ^ 6) (A / 10 ^ 17) (S / 10 ^ 4) (((j : ℝ) + 1) / 100) := by
    unfold latMis; positivity
  refine le_trans ?_ (tf_retCos2_poly _ hm0 (hm.trans hm1))
  refine le_trans ?_ (tflr_poly_anti hm0 hm hm1)
  have hp' : ((rh * 45 * v ^ 3 + 45 * u * v ^ 2 * 2 ^ 32 + 3 * u ^ 3 * 2 ^ 32 : ℕ) : ℝ)
      ≤ ((2 ^ 32 * (45 * v ^ 3 + 15 * u ^ 2 * v) : ℕ) : ℝ) := by exact_mod_cast hp
  push_cast at hp'
  rw [div_le_iff₀ (by positivity)]
  have e : (1 - (u:ℝ) / v + ((u:ℝ) / v) ^ 2 / 3 - ((u:ℝ) / v) ^ 3 / 15) * 2 ^ 32
      = 2 ^ 32 * (45 * (v:ℝ) ^ 3 - 45 * u * v ^ 2 + 15 * u ^ 2 * v - 3 * u ^ 3) / (45 * v ^ 3) := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [hp']

private theorem tflr_all0 : tflrAll 6451041062917685 3437 tfRhat0 = true := by decide +kernel
private theorem tflr_all1 : tflrAll 4958352077405808 2557 tfRhat1 = true := by decide +kernel

theorem tf_rhat_le : ∀ k ≤ 1, ∀ j < 100,
    ((tfRhat k).getD j 0 : ℝ) / 2 ^ 32 ≤ retCos2 (latMis (tfAmp k) (tfMu k) (tfSig k) (((j : ℝ) + 1) / 100)) := by
  intro k hk j hj
  have key : ∀ A S : ℕ, ∀ l : List ℕ, tflrAll A S l = true →
      ((l.getD j 0 : ℕ) : ℝ) / 2 ^ 32 ≤ retCos2 (latMis (1 + 1 / 10 ^ 6) (A / 10 ^ 17) (S / 10 ^ 4) (((j : ℝ) + 1) / 100)) := by
    intro A S l h
    unfold tflrAll at h
    rw [List.all_eq_true] at h
    exact tflr_sound (2 ^ 100) A S _ j (by positivity) (h j (List.mem_range.2 hj))
  interval_cases k
  · have := key _ _ _ tflr_all0
    simpa [tfRhat, tfAmp, tfMu, tfSig, tfTwo] using this
  · have := key _ _ _ tflr_all1
    simpa [tfRhat, tfAmp, tfMu, tfSig, tfTwo] using this

end GwPaper.Ct
