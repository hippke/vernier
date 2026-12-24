-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwCrit
import GwPaper.YxDefs

/-!
# Yx: the depth reached in the converse direction (package)

On the critical family `m = critM τ₀ D`, for `a > 1/2`, `ε > 0`, `C > 0`: for all large `D` and every `q` with
`2^q ≤ C (log n)^{6a}`, the depth `D' = √κ √m / (√π 2^q (log n)^a)` satisfies `gwAmp m D' κ = √π 2^q (log n)^a` and
`D^{1-ε} ≤ D' ≤ D`: the converse transfer loses only a polylogarithmic factor in depth.

Proof plan (as `yw_depth`). `yw_crit_asymp` (with `ε' = 1`): `m ≥ 1`, `D⁶ ≤ n ≤ D⁷`, `κ τ₀ log D ≤ hG² ≤ κ(τ₀ log D + 1)`,
`hG = gwAmp m D κ = √κ √m / D`. So `6 log D ≤ λ = log n ≤ 7 log D`. Equality: unfold `gwAmp`, `yxDepth`;
`field_simp` (`√κ √m > 0`, `h = λ^a > 0`, `2^q > 0`). Upper: `D' = D hG/(√π 2^q h) ≤ D` iff `hG ≤ √π 2^q h`; `2^q ≥ 1`,
`h ≥ (6 log D)^a` and `√(κ(τ₀ log D + 1)) ≤ √π (6 log D)^a` for large `D` (`a > 1/2`: `(log D)^{1/2}/(log D)^a → 0`,
`Real.rpow_le_rpow_left_iff`, `isLittleO_rpow_..`). Lower: `D'/D = hG/(√π 2^q h) ≥ √(κ τ₀ log D)/(√π C (7 log D)^{7a}) ≥ D^{-ε}`
for large `D` (`(log D)^c / D^ε → 0`: `isLittleO_log_rpow_rpow_atTop`); `Real.rpow_sub`, `Real.rpow_one`, `Real.rpow_neg`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_depth {τ₀ κ a ε C : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) (ha : 1 / 2 < a) (hε : 0 < ε) (hC : 0 < C) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ q : ℕ,
      (2 : ℝ) ^ q ≤ C * Real.log ((critM τ₀ D : ℝ) ^ 3) ^ (6 * a) →
      gwAmp (critM τ₀ D) (yxDepth κ a q (critM τ₀ D)) κ = Real.sqrt Real.pi * 2 ^ q * yoH a (critM τ₀ D) ∧
        D ^ (1 - ε) ≤ yxDepth κ a q (critM τ₀ D) ∧ yxDepth κ a q (critM τ₀ D) ≤ D := by
  have h2a : (0:ℝ) < 2 * a - 1 := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  set s : ℝ := Real.sqrt Real.pi with hs
  have hspos : 0 < s := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : s ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  set g : ℝ := Real.sqrt (κ * τ₀) with hg
  have hgpos : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hg2 : g ^ 2 = κ * τ₀ := Real.sq_sqrt (by positivity)
  obtain ⟨Dc, hDc1, hDc⟩ := yw_crit_asymp hτ hκ (ε := 1) one_pos
  set c : ℝ := g / (s * C * 7 ^ (7 * a)) with hc
  have hcpos : 0 < c := by positivity
  have hlit := (isLittleO_log_rpow_rpow_atTop (7 * a) hε).def hcpos
  have hev : ∀ᶠ D : ℝ in Filter.atTop, ‖Real.log D ^ (7 * a)‖ ≤ c * ‖D ^ ε‖ := hlit
  set K : ℝ := κ * (τ₀ + 1) / Real.pi with hK
  have hKev : ∀ᶠ D : ℝ in Filter.atTop, K ≤ Real.log D ^ (2 * a - 1) :=
    ((tendsto_rpow_atTop h2a).comp Real.tendsto_log_atTop).eventually_ge_atTop K
  have hall := (hev.and hKev).and (Filter.eventually_ge_atTop (max Dc (Real.exp 1)))
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.1 hall
  refine ⟨max D₁ (max Dc (Real.exp 1)), le_trans hDc1 (le_trans (le_max_left Dc (Real.exp 1))
    (le_max_right D₁ _)), ?_⟩
  intro D hD q hq
  obtain ⟨⟨hl, hKl⟩, hDm⟩ := hD₁ D (le_trans (le_max_left _ _) hD)
  have hDm' : max Dc (Real.exp 1) ≤ D := le_trans (le_max_right _ _) hD
  have hDc' : Dc ≤ D := le_trans (le_max_left _ _) hDm'
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_right _ _) hDm'
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
  have hD1 : 1 ≤ D := le_trans (Real.one_le_exp (by norm_num)) hDe
  obtain ⟨hm1, hn1, hn2, hG1, hG2⟩ := hDc D hDc'
  set m : ℕ := critM τ₀ D with hm
  set ℓ : ℝ := Real.log D with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hDe
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hn7 : (m:ℝ) ^ 3 ≤ D ^ 7 := by
    have : D ^ ((6:ℝ) + 1) = D ^ 7 := by
      rw [show ((6:ℝ) + 1) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [← this]; exact hn2
  have hnpos : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
  have hlo : 6 * ℓ ≤ Real.log ((m:ℝ) ^ 3) := by
    have := Real.log_le_log (by positivity) hn1
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hhi : Real.log ((m:ℝ) ^ 3) ≤ 7 * ℓ := by
    have := Real.log_le_log hnpos hn7
    rw [Real.log_pow D 7] at this
    push_cast at this
    linarith
  have hlogpos : 0 < Real.log ((m:ℝ) ^ 3) := by linarith
  set h : ℝ := yoH a m with hh
  have hhdef : h = Real.log ((m:ℝ) ^ 3) ^ a := rfl
  have hhpos : 0 < h := by rw [hhdef]; exact Real.rpow_pos_of_pos hlogpos a
  have hh_lo : ℓ ^ a ≤ h := by
    rw [hhdef]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  set X : ℝ := Real.sqrt κ * Real.sqrt m with hX
  have hXpos : 0 < X := by positivity
  have hGdef : gwAmp m D κ = X / D := rfl
  have hXG : X = gwAmp m D κ * D := by rw [hGdef]; field_simp
  have hGpos : 0 < gwAmp m D κ := by rw [hGdef]; positivity
  have hQ1 : (1:ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hQpos : (0:ℝ) < 2 ^ q := by positivity
  have hDdef : yxDepth κ a q m = X / (s * 2 ^ q * h) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hDdef]
    unfold gwAmp
    field_simp
    exact hX.symm
  · -- lower bound
    rw [hDdef]
    have hgG : g ≤ gwAmp m D κ := by
      rw [← pow_le_pow_iff_left₀ hgpos.le hGpos.le (two_ne_zero)]
      rw [hg2]
      have : κ * τ₀ ≤ κ * τ₀ * ℓ := by
        have := mul_le_mul_of_nonneg_left hℓ1 (by positivity : 0 ≤ κ * τ₀)
        linarith
      linarith
    have hshD : s * 2 ^ q * h ≤ g * D ^ ε := by
      have h1 : ℓ ^ (7 * a) ≤ c * D ^ ε := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hDpos.le _)] at hl
        exact hl
      have e1 : 2 ^ q * h ≤ C * Real.log ((m:ℝ) ^ 3) ^ (7 * a) := by
        have : C * Real.log ((m:ℝ) ^ 3) ^ (7 * a) =
            C * Real.log ((m:ℝ) ^ 3) ^ (6 * a) * h := by
          rw [hhdef, mul_assoc, ← Real.rpow_add hlogpos]; ring_nf
        rw [this]
        exact mul_le_mul_of_nonneg_right hq hhpos.le
      have e2 : Real.log ((m:ℝ) ^ 3) ^ (7 * a) ≤ 7 ^ (7 * a) * ℓ ^ (7 * a) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        exact Real.rpow_le_rpow hlogpos.le hhi (by linarith)
      have e3 : 2 ^ q * h ≤ C * (7 ^ (7 * a) * (c * D ^ ε)) :=
        calc 2 ^ q * h ≤ C * Real.log ((m:ℝ) ^ 3) ^ (7 * a) := e1
          _ ≤ C * (7 ^ (7 * a) * ℓ ^ (7 * a)) := mul_le_mul_of_nonneg_left e2 hC.le
          _ ≤ C * (7 ^ (7 * a) * (c * D ^ ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hC.le
      calc s * 2 ^ q * h = s * (2 ^ q * h) := by ring
        _ ≤ s * (C * (7 ^ (7 * a) * (c * D ^ ε))) := mul_le_mul_of_nonneg_left e3 hspos.le
        _ = g * D ^ ε := by rw [hc]; field_simp
    rw [Real.rpow_sub hDpos, Real.rpow_one, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    rw [hXG]
    have h3 : D * (s * 2 ^ q * h) ≤ D * (g * D ^ ε) := mul_le_mul_of_nonneg_left hshD hDpos.le
    have h4 : g * D ≤ gwAmp m D κ * D := mul_le_mul_of_nonneg_right hgG hDpos.le
    have h5 : D * (g * D ^ ε) = g * D * D ^ ε := by ring
    nlinarith [Real.rpow_pos_of_pos hDpos ε]
  · -- upper bound
    rw [hDdef]
    have hGs : gwAmp m D κ ≤ s * h := by
      rw [← pow_le_pow_iff_left₀ hGpos.le (by positivity) (two_ne_zero)]
      have e1 : ℓ ^ (2 * a) = ℓ * ℓ ^ (2 * a - 1) := by
        rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf
      have e2 : (ℓ ^ a) ^ 2 = ℓ ^ (2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      have h1 : (ℓ ^ a) ^ 2 ≤ h ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hh_lo 2
      have h2 : ℓ * K ≤ (ℓ ^ a) ^ 2 := by
        rw [e2, e1]; exact mul_le_mul_of_nonneg_left hKl (by linarith)
      have h3 : (s * h) ^ 2 = Real.pi * h ^ 2 := by rw [mul_pow, hs2]
      have h4 : Real.pi * (ℓ * K) = ℓ * (κ * (τ₀ + 1)) := by
        rw [hK]; field_simp
      have h5 : Real.pi * (ℓ * K) ≤ Real.pi * h ^ 2 :=
        mul_le_mul_of_nonneg_left (h2.trans h1) Real.pi_pos.le
      have : κ * (τ₀ * ℓ + 1) ≤ ℓ * (κ * (τ₀ + 1)) := by nlinarith [mul_pos hκ hτ]
      linarith
    have hsh : s * h ≤ s * 2 ^ q * h := by
      have := mul_le_mul_of_nonneg_left hQ1 (mul_pos hspos hhpos).le
      linarith
    rw [div_le_iff₀ (by positivity), hXG]
    have := mul_le_mul_of_nonneg_right (hGs.trans hsh) hDpos.le
    rw [mul_comm D]; exact this

end GwPaper.Yw
