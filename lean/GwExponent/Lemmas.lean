-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Elementary facts about gates and positive events

Algebraic identities for scores (shift and rotation), basic bounds, measurability.

Proof plan. Every identity is first written through the inner product: `qf A x = ⟪A x, x⟫`
(`qf_eq_inner`), and symmetry of `A` gives `⟪A x, y⟫ = ⟪A y, x⟫` (`inner_mulVecE_comm`). Expanding
with bilinearity then yields the shift and rotation identities. The operator bound `‖A x‖ ≤ ‖x‖`
comes from Cauchy-Schwarz and `‖A‖_F = 1`. The quadratic bound `‖A s‖² ≤ sᵀA s` follows by testing
the positivity of `(A s - s)ᵀ A (A s - s)`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ}

/-- `A x` written through the inner product: `⟪A x, y⟫ = ∑ᵢⱼ y i A i j x j`. -/
theorem inner_mulVecE (A : Matrix (Fin d) (Fin d) ℝ) (x y : Sp d) :
    inner ℝ (mulVecE A x) y = ∑ i, ∑ j, y i * A i j * x j := by
  simp only [PiLp.inner_apply, mulVecE, Matrix.mulVec, dotProduct, Finset.mul_sum, conj_trivial,
    RCLike.inner_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Entrywise form of `A x`. -/
private lemma mulVecE_apply (A : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) (i : Fin d) :
    mulVecE A x i = ∑ j, A i j * x j := rfl

/-- The quadratic form is `⟪A x, x⟫`. -/
private lemma qf_eq_inner (A : Matrix (Fin d) (Fin d) ℝ) (x : Sp d) :
    qf A x = inner ℝ (mulVecE A x) x :=
  (inner_mulVecE A x x).symm

/-- Entries of a symmetric matrix from a Hermitian one. -/
private lemma herm_symm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (i j : Fin d) :
    A i j = A j i := by
  simpa using hA.apply j i

/-- Symmetry of the bilinear form `(x, y) ↦ ⟪A x, y⟫` for symmetric `A`. -/
private lemma inner_mulVecE_comm (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, A i j = A j i)
    (x y : Sp d) :
    inner ℝ (mulVecE A x) y = inner ℝ (mulVecE A y) x := by
  rw [inner_mulVecE, inner_mulVecE]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA]
  ring

/-- `A` is linear on `Sp d`, additivity. -/
private lemma mulVecE_add' (A : Matrix (Fin d) (Fin d) ℝ) (x y : Sp d) :
    mulVecE A (x + y) = mulVecE A x + mulVecE A y := by
  ext i
  simp [mulVecE, Matrix.mulVec_add]

/-- `A` is linear on `Sp d`, subtraction. -/
private lemma mulVecE_sub' (A : Matrix (Fin d) (Fin d) ℝ) (x y : Sp d) :
    mulVecE A (x - y) = mulVecE A x - mulVecE A y := by
  ext i
  simp [mulVecE, Matrix.mulVec_sub]

/-- `A` is linear on `Sp d`, scalar multiplication. -/
private lemma mulVecE_smul' (A : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (x : Sp d) :
    mulVecE A (a • x) = a • mulVecE A x := by
  ext i
  simp [mulVecE, Matrix.mulVec_smul]

/-- Quadratic form of a sum for symmetric `A`. -/
private lemma qf_add_symm (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, A i j = A j i) (x s : Sp d) :
    qf A (x + s) = qf A x + qf A s + 2 * inner ℝ (mulVecE A s) x := by
  rw [qf_eq_inner, qf_eq_inner, qf_eq_inner, mulVecE_add', inner_add_left, inner_add_right,
    inner_add_right, inner_mulVecE_comm A hA x s]
  ring

/-- Quadratic form of a linear combination of two vectors for symmetric `A`. -/
private lemma qf_smul_add (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i j, A i j = A j i) (a b : ℝ)
    (x z : Sp d) :
    qf A (a • x + b • z) =
      a ^ 2 * qf A x + b ^ 2 * qf A z + 2 * a * b * inner ℝ (mulVecE A x) z := by
  rw [qf_eq_inner, qf_eq_inner, qf_eq_inner, mulVecE_add', mulVecE_smul', mulVecE_smul']
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [inner_mulVecE_comm A hA z x]
  ring

/-- A positive semidefinite matrix gives a nonnegative quadratic form. -/
private lemma qf_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (x : Sp d) :
    0 ≤ qf A x := by
  have h := hA.dotProduct_mulVec_nonneg (fun i => x i)
  unfold qf
  convert h using 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Shift identity: `F(x+s) = F(x) + sᵀAs + 2⟪As, x⟫` for a gate (symmetric `A`). -/
theorem score_add (g : Gate d) (x s : Sp d) :
    g.score (x + s) = g.score x + response g s + 2 * inner ℝ (mulVecE g.A s) x := by
  unfold Gate.score response
  rw [qf_add_symm g.A (fun i j => herm_symm g.psd.1 i j) x s]
  ring

/-- Rotation identity: with `xₜ = cos t • x + sin t • z`,
`F(xₜ) - F(x) = sin² t (F z - F x) + 2 sin t cos t ⟪A x, z⟫`. -/
theorem score_rotate (g : Gate d) (x z : Sp d) (t : ℝ) :
    g.score (Real.cos t • x + Real.sin t • z) - g.score x =
      Real.sin t ^ 2 * (g.score z - g.score x) +
        2 * Real.sin t * Real.cos t * inner ℝ (g.grad x) z := by
  unfold Gate.score Gate.grad
  rw [qf_smul_add g.A (fun i j => herm_symm g.psd.1 i j)]
  have h := Real.sin_sq_add_cos_sq t
  linear_combination (qf g.A x) * h

/-- The response of a gate is nonnegative. -/
theorem response_nonneg (g : Gate d) (s : Sp d) : 0 ≤ response g s := by
  unfold response
  exact qf_nonneg g.psd s

/-- Operator bound from the Frobenius norm: `‖A x‖ ≤ ‖x‖` when `‖A‖_F = 1`. -/
private lemma mulVecE_norm_le (A : Matrix (Fin d) (Fin d) ℝ) (hF : frob2 A = 1) (x : Sp d) :
    ‖mulVecE A x‖ ≤ ‖x‖ := by
  have hnorm : ∀ v : Sp d, ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  have hsq : ‖mulVecE A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hnorm, hnorm]
    calc ∑ i, mulVecE A x i ^ 2
        = ∑ i, (∑ j, A i j * x j) ^ 2 := by simp only [mulVecE_apply]
      _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, x j ^ 2 := by rw [Finset.sum_mul]
      _ = ∑ j, x j ^ 2 := by
          have hF' : ∑ i, ∑ j, A i j ^ 2 = 1 := hF
          rw [hF', one_mul]
  nlinarith [norm_nonneg (mulVecE A x), norm_nonneg x]

/-- `‖A x‖ ≤ ‖x‖` for a gate. -/
theorem norm_grad_le (g : Gate d) (x : Sp d) : ‖g.grad x‖ ≤ ‖x‖ := by
  exact mulVecE_norm_le g.A g.frob x

/-- `‖A s‖² ≤ sᵀ A s` for a gate (uses `A ⪰ 0` and `‖A‖_op ≤ ‖A‖_F = 1`). -/
theorem norm_mulVecE_sq_le_response (g : Gate d) (s : Sp d) :
    ‖mulVecE g.A s‖ ^ 2 ≤ response g s := by
  have hsym : ∀ i j, g.A i j = g.A j i := fun i j => herm_symm g.psd.1 i j
  -- `w = A s`: the form at `w` is at most `‖w‖²` by the operator bound.
  have hww : qf g.A (mulVecE g.A s) ≤ ‖mulVecE g.A s‖ ^ 2 := by
    rw [qf_eq_inner, sq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_grad_le g _) (norm_nonneg _))
  -- positivity of `(w - s)ᵀ A (w - s)`, expanded.
  have hpos : 0 ≤ qf g.A (mulVecE g.A s - s) := qf_nonneg g.psd _
  have hexp : qf g.A (mulVecE g.A s - s) =
      qf g.A (mulVecE g.A s) - 2 * inner ℝ (mulVecE g.A s) (mulVecE g.A s) + qf g.A s := by
    rw [qf_eq_inner, qf_eq_inner, qf_eq_inner, mulVecE_sub', inner_sub_left, inner_sub_right,
      inner_sub_right, inner_mulVecE_comm g.A hsym (mulVecE g.A s) s]
    ring
  rw [hexp, real_inner_self_eq_norm_sq] at hpos
  unfold response
  linarith

/-- The centred score is continuous (it is a polynomial in the coordinates). -/
theorem continuous_score (g : Gate d) : Continuous g.score := by
  unfold Gate.score qf
  fun_prop

/-- The response is continuous (a polynomial in the coordinates). -/
theorem continuous_response (g : Gate d) : Continuous (response g) := by
  unfold response qf
  fun_prop

/-- The set where a positive event holds is measurable: a finite union of finite intersections of
closed sets `{x | b - u ≤ F(x)}`. -/
theorem PosEvent.measurableSet_set {ι : Type*} (E : PosEvent ι) (bank : ι → Gate d) (u : ℝ) :
    MeasurableSet (E.set bank u) := by
  have hset : E.set bank u =
      ⋃ c ∈ E.clauses, ⋂ i ∈ c, {x : Sp d | (bank i).b - u ≤ (bank i).score x} := by
    ext x
    simp [PosEvent.set, PosEvent.Holds, Gate.Pass]
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun c _ => Finset.measurableSet_biInter _ fun i _ => ?_
  exact measurableSet_le measurable_const (continuous_score (bank i)).measurable

/-- Relaxation is monotone. -/
theorem PosEvent.set_mono {ι : Type*} (E : PosEvent ι) (bank : ι → Gate d) {u v : ℝ}
    (huv : u ≤ v) : E.set bank u ⊆ E.set bank v := by
  intro x hx
  obtain ⟨c, hc, h⟩ := hx
  refine ⟨c, hc, fun i hi => ?_⟩
  have := h i hi
  unfold Gate.Pass at this ⊢
  linarith

end GwExponent
