-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkBlockLift
import GwExponent.Algebra.SpkTail

/-!
# Several lifts used together (package `SpkBlockTail`)

For a family of lifts `A_k` (`k : P`, all `σ_k > 0`), the fraction of labels at which SOME lift has an outlier
`‖M_k(μ_θ)‖ ≥ s σ_k` is at most `2⁸ K ∑_k d_eff(A_k) / s¹⁶`; hence if it is `≥ ρ`, then
`ρ s¹⁶ ≤ 2⁸ K ∑_k d_eff(A_k)` (Corollary 2, last sentence: "the sum of their effective dimensions").

Source: SPIKE.md sect. 1 and sect. 2.2.

Proof plan.
1. `B := blockLift A`; `spike_moment_of_bound μ hK hF B zero_le_one (rowColBound_blockLift A hσ)`:
   `E_θ ‖M_B(μ_θ)‖¹⁶ ≤ 2⁸ K · 1⁷ · hsSq B = 2⁸ K ∑_k d_eff(A_k)` (`hsSq_blockLift`, `one_pow`).
2. Event inclusion: if `s σ_k ≤ ‖M_k(μ_θ)‖` then `s ≤ σ_k⁻¹ ‖M_k‖ = ‖σ_k⁻¹ • M_k‖ ≤ ‖M_B(μ_θ)‖`
   (`le_inv_mul_iff₀`/`div` lemmas with `Real.sqrt_pos.2 (hσ k)`; `specNorm_smul`, `norm_inv`,
   `Complex.norm_real`; `liftM_blockLift`, `specNorm_le_blockDiagonal`), hence `s¹⁶ ≤ ‖M_B‖¹⁶`
   (`pow_le_pow_left₀`, `hs.le`).
3. `labelFrac` is monotone under implication of events (private helper: unfold `labelFrac`, `eθ`,
   `Finset.sum_le_sum`, `split_ifs`, `div_le_div_of_nonneg_right`).
4. `labelFrac_le_markov` with `φ θ = ‖M_B(μ_θ)‖¹⁶`, `t = s¹⁶`, then step 1 and `div_le_div_of_nonneg_right`.
5. `spike_size_family`: step 4 and `le_div_iff₀ (pow_pos hs 16)`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L P r c : Type*} [Fintype L] [Fintype P] [DecidableEq P] [Fintype r] [Fintype c]
  [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- Label fractions are monotone under pointwise implication of the events. -/
private lemma labelFrac_mono_of {p q : Θ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ θ, p θ → q θ) : labelFrac p ≤ labelFrac q := by
  unfold labelFrac eθ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro θ _
  by_cases hp : p θ
  · simp [hp, h θ hp]
  · split_ifs <;> norm_num

/-- Dividing a block-normalised lift by its own `σ_k`: `specNorm (M_k) / σ_k ≤ specNorm (M_B)`,
where `M_B = liftM (blockLift A)` (test the block-diagonal matrix on the block `k`). -/
private lemma specNorm_div_sqrt_le_blockLift (A : P → L → Matrix r c ℂ)
    (k : P) (w : L → ℂ) :
    specNorm (liftM (A k) w) / Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (blockLift A) w) := by
  rw [liftM_blockLift]
  have h1 := specNorm_le_blockDiagonal
    (fun k' => ((Real.sqrt (sigmaSq (A k')))⁻¹ : ℂ) • liftM (A k') w) k
  simp only [specNorm_smul] at h1
  have hnorm : ‖((Real.sqrt (sigmaSq (A k)))⁻¹ : ℂ)‖ = (Real.sqrt (sigmaSq (A k)))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm] at h1
  rw [div_eq_inv_mul]
  exact h1

/-- Event inclusion: if block `k` of the family has an outlier `≥ s σ_k`, then the block-diagonal
lift has spectral norm `≥ s`. -/
private lemma event_le_blockLift (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k))
    {s : ℝ} (w : L → ℂ) (hw : ∃ k, s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) w)) :
    s ≤ specNorm (liftM (blockLift A) w) := by
  obtain ⟨k, hk⟩ := hw
  refine le_trans ?_ (specNorm_div_sqrt_le_blockLift A k w)
  rw [le_div_iff₀ (Real.sqrt_pos.2 (hσ k))]
  exact hk

theorem spike_tail_family (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k)) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => ∃ k, s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) (cmean μ θ))) ≤
      2 ^ 8 * K * (∑ k, deff (A k)) / s ^ 16 := by
  have hB := spike_moment_of_bound μ hK hF (blockLift A) (s := 1) zero_le_one
    (rowColBound_blockLift A hσ)
  rw [one_pow, mul_one, hsSq_blockLift A hσ] at hB
  have hmono := labelFrac_mono_of (p := fun θ => ∃ k,
      s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) (cmean μ θ)))
    (q := fun θ => s ^ 16 ≤ specNorm (liftM (blockLift A) (cmean μ θ)) ^ 16) (fun θ hθ =>
      pow_le_pow_left₀ hs.le (event_le_blockLift A hσ (cmean μ θ) hθ) 16)
  calc _ ≤ _ := hmono
    _ ≤ eθ (fun θ => specNorm (liftM (blockLift A) (cmean μ θ)) ^ 16) / s ^ 16 :=
      labelFrac_le_markov (fun θ => specNorm (liftM (blockLift A) (cmean μ θ)) ^ 16)
        (fun θ => pow_nonneg (specNorm_nonneg _) 16) (pow_pos hs 16)
    _ ≤ 2 ^ 8 * K * (∑ k, deff (A k)) / s ^ 16 :=
      div_le_div_of_nonneg_right hB (pow_pos hs 16).le

theorem spike_size_family (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k)) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac
      (fun θ => ∃ k, s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) (cmean μ θ)))) :
    ρ * s ^ 16 ≤ 2 ^ 8 * K * ∑ k, deff (A k) := by
  exact (le_div_iff₀ (pow_pos hs 16)).1
    (hρ.trans (spike_tail_family μ hK hF A hσ hs))

end GwExponent.Algebra
