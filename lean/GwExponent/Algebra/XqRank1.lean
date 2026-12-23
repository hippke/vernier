-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs
import GwExponent.Stability.QuadMGF

/-!
# Part Xq: PSD gates from weighted rank-one projectors (package `XqRank1`)

Source: `CROSSCORR.md` Thm CC Step 4, rewritten for a pair-response moment hypothesis
(brief Xq item 2): the three counts use the PSD kernels `uᵢuᵢᵀ`, `A_s⁺ = ∑_{small, aᵢ>0} aᵢ uᵢuᵢᵀ` and
`A_s² = ∑_{small} aᵢ² uᵢuᵢᵀ`, all of the form `xqWMat u c = ∑ cᵢ uᵢuᵢᵀ` with `c ≥ 0`.

* `xq_wmat_qf`: `qf (∑ cᵢ uᵢuᵢᵀ) v = ∑ cᵢ ⟪uᵢ, v⟫²`.
* `xq_wmat_frob`: `frob2 (∑ cᵢ uᵢuᵢᵀ) = ∑ cᵢ²` (orthonormality).
* `xq_wmat_psd`: `c ≥ 0` ⇒ PSD.
* `xq_gate_of_psd`: a PSD `M` with `frob2 M > 0` gives a `Gate` with `response g v = qf M v / √(frob2 M)`.

Proof plan.
* `xq_wmat_qf`: unfold `qf`, `xqWMat`; `Finset.mul_sum`, `Finset.sum_comm` to bring `∑ᵢ` outside; per `i`:
  `∑ₖ∑ₗ vₖ (cᵢ uᵢₖ uᵢₗ) vₗ = cᵢ (∑ₖ uᵢₖ vₖ)²` (`Finset.sum_mul_sum`, `sq`); `⟪uᵢ, v⟫ = ∑ₖ uᵢₖ vₖ`
  (`PiLp.inner_apply`, `RCLike.inner_apply`, `conj_trivial`, `mul_comm`).
* `xq_wmat_frob`: expand the square `(∑ᵢ cᵢ uᵢₖ uᵢₗ)² = ∑ᵢ∑ᵢ' cᵢ cᵢ' uᵢₖ uᵢₗ uᵢ'ₖ uᵢ'ₗ`, swap sums, use
  `∑ₖ uᵢₖ uᵢ'ₖ = ⟪uᵢ, uᵢ'⟫ = if i = i' then 1 else 0` (`orthonormal_iff_ite.mp u.orthonormal`), `Finset.sum_ite_eq`.
* `xq_wmat_psd`: `Matrix.PosSemidef` via `Matrix.posSemidef_iff_eq_sum_vecMulVec`-style or directly: Hermitian (symmetric
  by `mul_comm`), and `0 ≤ star x ⬝ᵥ (M *ᵥ x) = ∑ cᵢ (∑ₖ uᵢₖ xₖ)²` (same computation as `xq_wmat_qf` with `x : Fin d → ℝ`);
  in this Mathlib use `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg` or `Matrix.posSemidef_iff_dotProduct_mulVec`
  (check the exact name; `Finsupp` form `PosSemidef` may need `Matrix.posSemidef_iff_dotProduct_mulVec`).
* `xq_gate_of_psd`: `g := ⟨(√f)⁻¹ • M, 0, hM.smul (inv_nonneg.2 (Real.sqrt_nonneg _)), _, le_rfl⟩` with
  `frob2 (c • M) = c² frob2 M` (`frob2`, `Matrix.smul_apply`, `mul_pow`, `Finset.mul_sum`) and
  `((√f)⁻¹)² f = 1` (`inv_pow`, `Real.sq_sqrt`); `response g v = qf ((√f)⁻¹ • M) v = (√f)⁻¹ qf M v`
  (`qf`, `Finset.mul_sum`, `ring`), `div_eq_inv_mul`.
-/

open MeasureTheory Finset
open scoped Matrix
namespace GwExponent.Algebra
variable {d : ℕ}

/-- The inner product on `Sp d` as a coordinate sum. -/
private lemma inner_eq_sum (u v : Sp d) : inner ℝ u v = ∑ k, v k * u k := by
  simp [PiLp.inner_apply]

/-- The quadratic form of `∑ cᵢ uᵢuᵢᵀ` on a coordinate vector `x`. -/
private lemma qf_wmat_term (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) (x : Fin d → ℝ) :
    ∑ k, ∑ l, x k * (∑ i, c i * u i k * u i l) * x l = ∑ i, c i * (∑ k, x k * u i k) ^ 2 := by
  have h : ∀ k l, x k * (∑ i, c i * u i k * u i l) * x l = ∑ i, c i * (x k * u i k) * (x l * u i l) := by
    intro k l
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  have h2 : ∀ k, ∑ l, ∑ i, c i * (x k * u i k) * (x l * u i l)
      = ∑ i, ∑ l, c i * (x k * u i k) * (x l * u i l) := fun k => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : ∀ k, ∑ l, c i * (x k * u i k) * (x l * u i l) = c i * (x k * u i k) * ∑ l, x l * u i l :=
    fun k => (Finset.mul_sum _ _ _).symm
  simp_rw [h3, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem xq_wmat_qf (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) (v : Sp d) :
    qf (xqWMat u c) v = ∑ i, c i * inner ℝ (u i) v ^ 2 := by
  unfold qf xqWMat
  simp_rw [inner_eq_sum]
  exact qf_wmat_term u c v

/-- Orthonormality of the basis in coordinates. -/
private lemma orth_sum (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (i j : Fin d) :
    ∑ k, u i k * u j k = if i = j then 1 else 0 := by
  have := orthonormal_iff_ite.mp u.orthonormal i j
  rw [inner_eq_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Four-fold sum reordering `k l i j → i j k l`. -/
private lemma sum4_comm (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ k, ∑ l, ∑ i, ∑ j, F k l i j = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j := by
  calc ∑ k, ∑ l, ∑ i, ∑ j, F k l i j
      = ∑ k, ∑ i, ∑ l, ∑ j, F k l i j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, F k l i j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, F k l i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem xq_wmat_frob (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) :
    frob2 (xqWMat u c) = ∑ i, c i ^ 2 := by
  unfold frob2 xqWMat
  have h1 : ∀ k l, (∑ i, c i * u i k * u i l) ^ 2
      = ∑ i, ∑ j, (c i * u i k * u i l) * (c j * u j k * u j l) := by
    intro k l; rw [sq, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [sum4_comm]
  have h2 : ∀ i j, ∑ k, ∑ l, (c i * u i k * u i l) * (c j * u j k * u j l)
      = c i * c j * ((if i = j then 1 else 0) * (if i = j then 1 else 0)) := by
    intro i j
    rw [← orth_sum u i j, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [sq]

theorem xq_wmat_psd (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (xqWMat u c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext k l
    simp only [Matrix.conjTranspose_apply, star_trivial, xqWMat]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro x
    have : star x ⬝ᵥ ((xqWMat u c) *ᵥ x) = ∑ k, ∑ l, x k * (∑ i, c i * u i k * u i l) * x l := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, xqWMat]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, qf_wmat_term]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

theorem xq_gate_of_psd (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) (hf : 0 < frob2 M) :
    ∃ g : Gate d, ∀ v : Sp d, response g v = qf M v / Real.sqrt (frob2 M) := by
  have hs : 0 < Real.sqrt (frob2 M) := Real.sqrt_pos.2 hf
  refine ⟨⟨(Real.sqrt (frob2 M))⁻¹ • M, 0, hM.smul (inv_nonneg.2 hs.le), ?_, le_rfl⟩, fun v => ?_⟩
  · have h : frob2 ((Real.sqrt (frob2 M))⁻¹ • M) = ((Real.sqrt (frob2 M))⁻¹) ^ 2 * frob2 M := by
      unfold frob2
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [h, inv_pow, Real.sq_sqrt hf.le, inv_mul_cancel₀ hf.ne']
  · simp only [response, qf, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end GwExponent.Algebra
