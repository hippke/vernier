-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkBlockDiag
import GwExponent.Algebra.SpkSigma

/-!
# The block-diagonal lift of a family of lifts (package `SpkBlockLift`)

For a family `A : P → L → Matrix r c ℂ` with all `σ²(A_k) > 0` and `B = blockLift A` (block `k` = `A_k / σ_k`):
* `M_B(w) = blockDiagonal (k ↦ σ_k⁻¹ M_{A_k}(w))`;
* `RowColBound B 1` (each normalised block has `σ ≤ 1`);
* `‖M_B‖_HS² = ∑_k d_eff(A_k)`.

Source: SPIKE.md sect. 1 ("Several lifts used together are one block-diagonal lift (each block normalised
separately)") and sect. 2.2 (Cor. 2, last sentence).

Proof plan.
1. `liftM_blockLift`: unfold `liftM`, `blockLift`; `Matrix.blockDiagonal_smul`-free route: `ext ⟨i, k⟩ ⟨j, k'⟩`,
   `Matrix.sum_apply`, `Matrix.smul_apply`, `Matrix.blockDiagonal_apply`, `split_ifs`, `smul_comm`/`mul_left_comm`,
   `Finset.mul_sum` (or `map_sum` with `Matrix.blockDiagonalAddMonoidHom`).
2. `rowColBound_smul`: `Matrix.smul_mulVec`, `Matrix.conjTranspose_smul`, `cnsq_smul`, `norm_star`,
   `Finset.mul_sum`, `mul_assoc`, `mul_le_mul_of_nonneg_left`.
3. `rowColBound_blockDiagonal`: column part: `cnsq_blockDiagonal_mulVec`, swap sums, `(h k).2`, and
   `cnsq v = ∑_k cnsq (v(·,k))` (`Fintype.sum_prod_type`, `Finset.sum_comm`), `Finset.mul_sum`. Row part:
   `(blockDiagonal M)ᴴ = blockDiagonal (k ↦ (M k)ᴴ)` (`Matrix.blockDiagonal_conjTranspose`), then the same with
   `(h k).1` (`cnsq_blockDiagonal_mulVec` for the matrices `(M k)ᴴ : Matrix c r ℂ`; it needs `DecidableEq r`).
4. `rowColBound_blockLift`: step 2 on `rowColBound_sigmaSq (A k)` with `z = (√σ_k²)⁻¹`:
   `‖z‖² σ_k² = 1` (`norm_inv`, `Complex.norm_real`/`Complex.norm_of_nonneg`, `Real.sqrt_nonneg`, `inv_pow`,
   `Real.sq_sqrt`, `inv_mul_cancel₀`); then step 3.
5. `hsSq_blockLift`: `hsSq`, `cfrob_blockDiagonal`, `cfrob_smul`, the same `‖z‖² = 1/σ_k²`, `Finset.sum_comm`,
   `Finset.sum_div`/`Finset.mul_sum`, `deff`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {L P r c : Type*} [Fintype L] [Fintype P] [DecidableEq P] [Fintype r] [Fintype c]
  [DecidableEq r] [DecidableEq c]

/-- The real normalising factor `(√σ²)⁻¹`, viewed in `ℂ`, has squared modulus `1 / σ²` (for `σ² ≥ 0`). -/
private theorem norm_sq_normaliser (s : ℝ) (hs : 0 ≤ s) :
    ‖((Real.sqrt s)⁻¹ : ℂ)‖ ^ 2 = s⁻¹ := by
  have h1 : ((Real.sqrt s)⁻¹ : ℂ) = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), inv_pow,
    Real.sq_sqrt hs]

omit [DecidableEq r] [DecidableEq c] in
/-- Scaling every matrix of a lift by `z` scales its row/column bound by `‖z‖²`. -/
private theorem rowColBound_smul_aux (A : L → Matrix r c ℂ) {s : ℝ} (h : RowColBound A s) (z : ℂ) :
    RowColBound (fun l => z • A l) (‖z‖ ^ 2 * s) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro x
    have e : ∀ l, cnsq (((z • A l)ᴴ) *ᵥ x) = ‖z‖ ^ 2 * cnsq ((A l)ᴴ *ᵥ x) := by
      intro l
      rw [Matrix.conjTranspose_smul, Matrix.smul_mulVec, cnsq_smul, norm_star]
    simp only [e]
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 x) (sq_nonneg _)
  · intro y
    have e : ∀ l, cnsq ((z • A l) *ᵥ y) = ‖z‖ ^ 2 * cnsq (A l *ᵥ y) := by
      intro l
      rw [Matrix.smul_mulVec, cnsq_smul]
    simp only [e]
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 y) (sq_nonneg _)

/-- Block-diagonal `M` with row/column bounds `s` in each block has the same bound `s` (step 3). -/
private theorem rowColBound_blockDiagonal_aux (M : P → L → Matrix r c ℂ) {s : ℝ}
    (h : ∀ k, RowColBound (M k) s) :
    RowColBound (fun l => Matrix.blockDiagonal (fun k => M k l)) s := by
  constructor
  · intro x
    have e : ∀ l, cnsq ((Matrix.blockDiagonal (fun k => M k l))ᴴ *ᵥ x) =
        ∑ k, cnsq ((M k l)ᴴ *ᵥ fun j => x (j, k)) := by
      intro l
      rw [Matrix.blockDiagonal_conjTranspose, cnsq_blockDiagonal_mulVec]
    have hx : cnsq x = ∑ k, cnsq (fun j => x (j, k)) := by
      unfold cnsq
      rw [Fintype.sum_prod_type_right]
    simp only [e]
    rw [Finset.sum_comm, hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (h k).1 (fun j => x (j, k))
  · intro y
    have e : ∀ l, cnsq ((Matrix.blockDiagonal (fun k => M k l)) *ᵥ y) =
        ∑ k, cnsq (M k l *ᵥ fun j => y (j, k)) := by
      intro l
      rw [cnsq_blockDiagonal_mulVec]
    have hy : cnsq y = ∑ k, cnsq (fun j => y (j, k)) := by
      unfold cnsq
      rw [Fintype.sum_prod_type_right]
    simp only [e]
    rw [Finset.sum_comm, hy, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (h k).2 (fun j => y (j, k))

/-- The `k`-th block `(√σ_k²)⁻¹ A_k` of a normalised block lift has row/column bound `1`. -/
private theorem rowColBound_normalise (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) :
    RowColBound (fun l => ((Real.sqrt (sigmaSq A))⁻¹ : ℂ) • A l) 1 := by
  have h := rowColBound_smul_aux A (rowColBound_sigmaSq A) ((Real.sqrt (sigmaSq A))⁻¹ : ℂ)
  have hz : ‖((Real.sqrt (sigmaSq A))⁻¹ : ℂ)‖ ^ 2 * sigmaSq A = 1 := by
    rw [norm_sq_normaliser _ hσ.le]
    exact inv_mul_cancel₀ hσ.ne'
  rwa [hz] at h

theorem liftM_blockLift (A : P → L → Matrix r c ℂ) (w : L → ℂ) :
    liftM (blockLift A) w =
      Matrix.blockDiagonal (fun k => ((Real.sqrt (sigmaSq (A k)))⁻¹ : ℂ) • liftM (A k) w) := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [liftM, blockLift, Matrix.sum_apply, Matrix.smul_apply, Matrix.blockDiagonal_apply',
    smul_eq_mul]
  split_ifs with h
  · subst h
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp

theorem rowColBound_smul (A : L → Matrix r c ℂ) {s : ℝ} (h : RowColBound A s) (z : ℂ) :
    RowColBound (fun l => z • A l) (‖z‖ ^ 2 * s) := by
  exact rowColBound_smul_aux A h z

theorem rowColBound_blockDiagonal (M : P → L → Matrix r c ℂ) {s : ℝ}
    (h : ∀ k, RowColBound (M k) s) :
    RowColBound (fun l => Matrix.blockDiagonal (fun k => M k l)) s := by
  exact rowColBound_blockDiagonal_aux M h

theorem rowColBound_blockLift (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k)) :
    RowColBound (blockLift A) 1 := by
  exact rowColBound_blockDiagonal (fun k l => ((Real.sqrt (sigmaSq (A k)))⁻¹ : ℂ) • A k l)
    (fun k => rowColBound_normalise (A k) (hσ k))

theorem hsSq_blockLift (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k)) :
    hsSq (blockLift A) = ∑ k, deff (A k) := by
  have hc : ∀ k, ‖((Real.sqrt (sigmaSq (A k)))⁻¹ : ℂ)‖ ^ 2 = (sigmaSq (A k))⁻¹ :=
    fun k => norm_sq_normaliser _ (hσ k).le
  simp only [hsSq, deff, blockLift, cfrob_blockDiagonal, cfrob_smul, hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, div_eq_inv_mul]

end GwExponent.Algebra
