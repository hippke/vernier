-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkMoment
import GwExponent.Algebra.SpkDeff

/-!
# Theorem 1 with `s = σ²`, Markov tail, Corollary 2 (package `SpkTail`)

For a mean family with frame bound `K ≥ 0` at word length 8 and any lift `A`:
* `E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ K σ¹⁴ ‖M‖_HS²`, and `= 2⁸ K σ¹⁶ d_eff` when `σ > 0` (Theorem 1);
* `Pr_θ[‖M(μ_θ)‖ ≥ s σ] ≤ 2⁸ K d_eff / s¹⁶` for `s > 0` (Theorem 1, tail);
* if that fraction is `≥ ρ`, then `ρ s¹⁶ ≤ 2⁸ K d_eff ≤ 2⁸ K min(d₁, d₂)` (Corollary 2).
(Here `σ = √σ²`; `σ¹⁶ = (σ²)⁸`.)

Source: SPIKE.md sect. 2.1 (Theorem 1, both displays) and sect. 2.2 (Corollary 2).

Proof plan.
1. `spike_moment`: `spike_moment_of_bound` with `s = sigmaSq A` (`sigmaSq_nonneg`, `rowColBound_sigmaSq`).
2. `spike_moment_deff`: `deff A * sigmaSq A = hsSq A` (`deff`, `div_mul_cancel₀`, `hσ.ne'`), `ring`.
3. `labelFrac_le_markov`: pointwise `1[t ≤ φ θ] ≤ φ θ / t` (`split_ifs`, `le_div_iff₀`, `div_nonneg`), sum, `eθ`
   is monotone and `eθ (φ / t) = eθ φ / t` (unfold `eθ`, `Finset.sum_div`).
4. `spike_tail`: with `σ = √σ²`, `0 < σ` (`Real.sqrt_pos`), the events `s σ ≤ ‖M‖` and `(s σ)¹⁶ ≤ ‖M‖¹⁶` agree
   (`pow_le_pow_iff_left₀`, `specNorm_nonneg`); `(s σ)¹⁶ = s¹⁶ (σ²)⁸` (`mul_pow`, `pow_mul`, `Real.sq_sqrt`);
   step 3 with `φ θ = ‖M(μ_θ)‖¹⁶`, step 2, `div_le_div_iff₀`/`field_simp`.
5. `spike_size`: `ρ ≤ frac ≤ 2⁸ K d_eff / s¹⁶` (step 4), `le_div_iff₀ (pow_pos hs 16)`; second part with
   `deff_le_card` and `mul_le_mul_of_nonneg_left` (`2⁸ K ≥ 0`).
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

theorem spike_moment (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) :
    eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤ 2 ^ 8 * K * sigmaSq A ^ 7 * hsSq A := by
  exact spike_moment_of_bound μ hK hF A (sigmaSq_nonneg A) (rowColBound_sigmaSq A)

theorem spike_moment_deff (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) :
    eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤ 2 ^ 8 * K * sigmaSq A ^ 8 * deff A := by
  have h := spike_moment μ hK hF A
  have hdeff : hsSq A = deff A * sigmaSq A := by
    unfold deff
    rw [div_mul_cancel₀ _ hσ.ne']
  calc eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16)
      ≤ 2 ^ 8 * K * sigmaSq A ^ 7 * hsSq A := h
    _ = 2 ^ 8 * K * sigmaSq A ^ 8 * deff A := by rw [hdeff]; ring

theorem labelFrac_le_markov (φ : Θ → ℝ) (hφ : ∀ θ, 0 ≤ φ θ) {t : ℝ} (ht : 0 < t) :
    labelFrac (fun θ => t ≤ φ θ) ≤ eθ φ / t := by
  have hpt : ∀ θ, (if t ≤ φ θ then (1 : ℝ) else 0) ≤ φ θ / t := by
    intro θ
    split_ifs with h
    · rw [le_div_iff₀ ht]
      linarith
    · exact div_nonneg (hφ θ) ht.le
  unfold labelFrac eθ
  have hsum : ∑ θ, (if t ≤ φ θ then (1 : ℝ) else 0) ≤ (∑ θ, φ θ) / t := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun θ _ => hpt θ)
  calc (∑ θ, (if t ≤ φ θ then (1 : ℝ) else 0)) / Fintype.card Θ
      ≤ ((∑ θ, φ θ) / t) / Fintype.card Θ := div_le_div_of_nonneg_right hsum (by positivity)
    _ = (∑ θ, φ θ) / Fintype.card Θ / t := by rw [div_right_comm]

theorem spike_tail (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean μ θ))) ≤
      2 ^ 8 * K * deff A / s ^ 16 := by
  have hσpos : 0 < Real.sqrt (sigmaSq A) := Real.sqrt_pos.mpr hσ
  have hfrac : labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean μ θ))) =
      labelFrac (fun θ => (s * Real.sqrt (sigmaSq A)) ^ 16 ≤ specNorm (liftM A (cmean μ θ)) ^ 16) := by
    unfold labelFrac eθ
    congr 1
    apply Finset.sum_congr rfl
    intro θ _
    exact if_congr (pow_le_pow_iff_left₀ (by positivity) (specNorm_nonneg _) (by norm_num)).symm rfl rfl
  rw [hfrac]
  refine le_trans (labelFrac_le_markov (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16)
    (fun θ => pow_nonneg (specNorm_nonneg _) 16) (t := (s * Real.sqrt (sigmaSq A)) ^ 16)
    (pow_pos (mul_pos hs hσpos) 16)) ?_
  have hmom := spike_moment_deff μ hK hF A hσ
  have hsq : (s * Real.sqrt (sigmaSq A)) ^ 16 = s ^ 16 * sigmaSq A ^ 8 := by
    rw [mul_pow, show Real.sqrt (sigmaSq A) ^ 16 = (Real.sqrt (sigmaSq A) ^ 2) ^ 8 by ring,
      Real.sq_sqrt (sigmaSq_nonneg A)]
  rw [hsq, div_le_div_iff₀ (mul_pos (pow_pos hs 16) (pow_pos hσ 8)) (pow_pos hs 16)]
  have hs16 : 0 ≤ s ^ 16 := (pow_pos hs 16).le
  calc eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) * s ^ 16
      ≤ (2 ^ 8 * K * sigmaSq A ^ 8 * deff A) * s ^ 16 := mul_le_mul_of_nonneg_right hmom hs16
    _ = 2 ^ 8 * K * deff A * (s ^ 16 * sigmaSq A ^ 8) := by ring

theorem spike_size (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean μ θ)))) :
    ρ * s ^ 16 ≤ 2 ^ 8 * K * deff A ∧
      ρ * s ^ 16 ≤ 2 ^ 8 * K * min (Fintype.card r : ℝ) (Fintype.card c : ℝ) := by
  have htail := spike_tail μ hK hF A hσ hs
  have hpos : 0 < s ^ 16 := pow_pos hs 16
  have h1 : ρ * s ^ 16 ≤ 2 ^ 8 * K * deff A := by
    have h := le_trans hρ htail
    rwa [le_div_iff₀ hpos] at h
  refine ⟨h1, ?_⟩
  have hK' : 0 ≤ 2 ^ 8 * K := mul_nonneg (by norm_num) hK
  exact le_trans h1 (mul_le_mul_of_nonneg_left (deff_le_card A hσ) hK')

end GwExponent.Algebra
