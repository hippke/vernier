-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQLocalWalsh
import GwExponent.Algebra.SQLinearTail

/-!
# Label mass of a local (unary) query (package `SQLocal`)

Source: SQ.md sect. 2.2, Corollary 2.1: for `P = ∑_l ψ_l(X_{l,1}, X_{l,2})` with arbitrary real `ψ_l`, if
`τ ≥ h²/√n` then the label fraction with `|Δ_θ(P)| > τ sd(P)` is at most `2^16 C₀ h^16 / (τ^16 n²)`.
Generic form: `B` bounds `(∑_l (μ_θ(l,0) μ_θ(l,1))²)^{1/2}` (chirp: `B = h²/(2√n)`, so `τ ≥ 2B` is `τ ≥ h²/√n`),
`K` is the frame constant at length 8 (chirp: `C₀ h^16/n²`). Unscaled: `|Δ| > τ sd` iff `|uShiftSum| > τ √uSdSum`.

Statement (`local_count`): `#{θ : τ √(uSdSum φ) < |uShiftSum (μ θ) φ|} ≤ |Θ| 2^16 K / τ^16`.

Proof plan.
* `uShiftSum_eq`, `uSdSum_eq`. Put `A = ∑ aCoef²`, `Bb = ∑ bCoef²`, `sd = √(A + Bb)`; `√A ≤ sd`, `√Bb ≤ sd`
  (`Real.sqrt_le_sqrt`).
* Cauchy-Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`, then `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`/`abs_le_of_sq_le`):
  `|∑_l b_l μ₀μ₁| ≤ √Bb · B ≤ (τ/2) sd` (using `hB θ`, `B ≥ 0`, `2B ≤ τ`).
* If `τ sd < |uShiftSum|` then `|∑ a_i μ_i| > τ sd - (τ/2) sd = (τ/2) sd ≥ (τ/2) √A` (`abs_add`, `linarith`).
  So the filter is contained in the filter of `linear_tail_count μ hK hK0 (aCoef φ) (s := τ/2)`; `(τ/2)^16 = τ^16/2^16`.
-/

open Finset

namespace GwExponent.Algebra

variable {L : Type*} [Fintype L] {Θ : Type*} [Fintype Θ]

/-- Cauchy-Schwarz for the quadratic part: `|∑_l b_l p_l| ≤ √(∑_l b_l²) · B` when `∑_l p_l² ≤ B²`, `B ≥ 0`. -/
private lemma sqlocal_quad_bound {L : Type*} [Fintype L] (b p : L → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hp : ∑ l, p l ^ 2 ≤ B ^ 2) :
    |∑ l, b l * p l| ≤ Real.sqrt (∑ l, b l ^ 2) * B := by
  have hCS : (∑ l, b l * p l) ^ 2 ≤ (∑ l, b l ^ 2) * (∑ l, p l ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hbb : 0 ≤ ∑ l, b l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h2 : (∑ l, b l ^ 2) * (∑ l, p l ^ 2) ≤ (∑ l, b l ^ 2) * B ^ 2 :=
    mul_le_mul_of_nonneg_left hp hbb
  have hsq : (Real.sqrt (∑ l, b l ^ 2) * B) ^ 2 = (∑ l, b l ^ 2) * B ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hbb]
  have hnn : 0 ≤ Real.sqrt (∑ l, b l ^ 2) * B := mul_nonneg (Real.sqrt_nonneg _) hB0
  rw [← abs_of_nonneg hnn]
  exact sq_le_sq.1 (by rw [hsq]; linarith)

/-- SQ.md Corollary 2.1 (unscaled). -/
theorem local_count (μ : Θ → L × Fin 2 → ℝ) {K B τ : ℝ} (hK : FrameBound μ 8 K) (hK0 : 0 ≤ K)
    (hB0 : 0 ≤ B) (hB : ∀ θ, ∑ l, (μ θ (l, 0) * μ θ (l, 1)) ^ 2 ≤ B ^ 2) (hτ : 0 < τ) (hτB : 2 * B ≤ τ)
    (φ : L → (Fin 2 → Bool) → ℝ) :
    ((univ.filter (fun θ => τ * Real.sqrt (uSdSum φ) < |uShiftSum (μ θ) φ|)).card : ℝ) ≤
      Fintype.card Θ * (2 ^ 16 * K / τ ^ 16) := by
  classical
  have hτ2 : 0 < τ / 2 := half_pos hτ
  have hτne : τ ≠ 0 := hτ.ne'
  set A : ℝ := ∑ i, aCoef φ i ^ 2 with hA
  set Bb : ℝ := ∑ l, bCoef φ l ^ 2 with hBb
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hBb0 : 0 ≤ Bb := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hsd : uSdSum φ = A + Bb := uSdSum_eq φ
  -- pointwise: a large local shift forces a large linear part
  have hpt : ∀ θ, τ * Real.sqrt (uSdSum φ) < |uShiftSum (μ θ) φ| →
      τ / 2 * Real.sqrt A < |∑ i, aCoef φ i * μ θ i| := by
    intro θ hθ
    rw [uShiftSum_eq] at hθ
    have hQb : |∑ l, bCoef φ l * (μ θ (l, 0) * μ θ (l, 1))| ≤ Real.sqrt Bb * B :=
      sqlocal_quad_bound (bCoef φ) (fun l => μ θ (l, 0) * μ θ (l, 1)) hB0 (hB θ)
    have hB' : B ≤ τ / 2 := by linarith
    have hsB : Real.sqrt Bb ≤ Real.sqrt (A + Bb) := Real.sqrt_le_sqrt (by linarith)
    have hQS : |∑ l, bCoef φ l * (μ θ (l, 0) * μ θ (l, 1))| ≤ τ / 2 * Real.sqrt (uSdSum φ) := by
      rw [hsd]
      calc |∑ l, bCoef φ l * (μ θ (l, 0) * μ θ (l, 1))| ≤ Real.sqrt Bb * B := hQb
        _ ≤ Real.sqrt (A + Bb) * (τ / 2) := mul_le_mul hsB hB' hB0 (Real.sqrt_nonneg _)
        _ = τ / 2 * Real.sqrt (A + Bb) := mul_comm _ _
    have htri := abs_add_le (∑ i, aCoef φ i * μ θ i) (∑ l, bCoef φ l * (μ θ (l, 0) * μ θ (l, 1)))
    have hSA : Real.sqrt A ≤ Real.sqrt (uSdSum φ) := by
      rw [hsd]; exact Real.sqrt_le_sqrt (by linarith)
    have hA' : τ / 2 * Real.sqrt A ≤ τ / 2 * Real.sqrt (uSdSum φ) :=
      mul_le_mul_of_nonneg_left hSA hτ2.le
    linarith
  have hsub : univ.filter (fun θ => τ * Real.sqrt (uSdSum φ) < |uShiftSum (μ θ) φ|) ⊆
      univ.filter (fun θ => τ / 2 * Real.sqrt A < |∑ i, aCoef φ i * μ θ i|) := by
    intro θ hθ
    rw [Finset.mem_filter] at hθ ⊢
    exact ⟨Finset.mem_univ _, hpt θ hθ.2⟩
  have hcount := linear_tail_count μ hK hK0 (aCoef φ) hτ2
  calc ((univ.filter (fun θ => τ * Real.sqrt (uSdSum φ) < |uShiftSum (μ θ) φ|)).card : ℝ)
      ≤ ((univ.filter (fun θ => τ / 2 * Real.sqrt A < |∑ i, aCoef φ i * μ θ i|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Fintype.card Θ * (K / (τ / 2) ^ 16) := hcount
    _ = Fintype.card Θ * (2 ^ 16 * K / τ ^ 16) := by
        congr 1
        rw [div_pow]
        field_simp

end GwExponent.Algebra
