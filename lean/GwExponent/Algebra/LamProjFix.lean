-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamGlue
import GwExponent.Algebra.CutSplit
import GwExponent.Algebra.CutOrtho
import GwExponent.Algebra.CutParseval

/-!
# A projection fixing a rank-`R` term (package `LamProjFix`, part Lam)

Statement. If `CutRankLE X R T` then there is an orthonormal-or-zero `e : Fin R → (SideA X → ι) → ℝ` with
`projX X e T = T` (the projection onto the column space of the flattening of `T`).

Proof plan. `flat_of_cutRank X hT` gives `u, v` with `flat X T a b = ∑_r u r a * v r b`. `exists_orth_factor (fun _ => True) u`
gives `e` (orthogonal, unit-or-zero) and coefficients `cf r` with `u r = ∑_k cf r k • e k`. Then each column
`a ↦ flat X T a b` is in the span of `e`: coefficient `∑_r v r b * cf r k` (`Finset.sum_comm`, `Finset.mul_sum`).
`reproduce e horth hnorm` gives `flat X T a b = ∑_k e k a * ∑_{a'} e k a' * flat X T a' b`. Evaluate at
`(a, b) = splitW X w`: `flat X T (splitW X w).1 (splitW X w).2 = T w` (`Equiv.symm_apply_apply`) and
`flat X T a' (splitW X w).2 = T (glue X a' w)` (definition of `glue`, `rfl`). `funext w`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Column expansion: if `flat X T a b = ∑ r, u r a * v r b` and each `u r` lies in the span of
the orthonormal-or-zero family `e` (`u r a = ∑ k, cf r k * e k a`), then for every `b` the
column `a ↦ flat X T a b` is the combination `∑ k, (∑ r, v r b * cf r k) * e k a`. -/
private theorem flat_col_span {R : ℕ} (X : Finset κ) {T : (κ → ι) → ℝ}
    (u : Fin R → (SideA X → ι) → ℝ) (v : Fin R → (SideB X → ι) → ℝ)
    (e : Fin R → (SideA X → ι) → ℝ) (cf : Fin R → Fin R → ℝ)
    (hflat : ∀ a b, flat X T a b = ∑ r, u r a * v r b)
    (hcf : ∀ r a, u r a = ∑ k, cf r k * e k a) (b : SideB X → ι) (a : SideA X → ι) :
    flat X T a b = ∑ k, (∑ r, v r b * cf r k) * e k a := by
  rw [hflat a b]
  simp only [hcf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring

theorem exists_projX_fix (X : Finset κ) {R : ℕ} {T : (κ → ι) → ℝ} (hT : CutRankLE X R T) :
    ∃ e : Fin R → (SideA X → ι) → ℝ, OrthoZ e ∧ projX X e T = T := by
  obtain ⟨u, v, hflat⟩ := flat_of_cutRank X hT
  obtain ⟨e, horth, hnorm, -, hspan⟩ :=
    exists_orth_factor (fun _ => True) u (fun r a h => (h trivial).elim)
  choose cf hcf using hspan
  refine ⟨e, ⟨horth, hnorm⟩, ?_⟩
  funext w
  set b : SideB X → ι := (splitW X w).2 with hb
  set a : SideA X → ι := (splitW X w).1 with ha
  -- the flattening at the split point of `w` is `T w`
  have h1 : flat X T a b = T w := by
    unfold flat
    rw [ha, hb]
    show T ((splitW X).symm (splitW X w)) = T w
    rw [Equiv.symm_apply_apply]
  -- reproducing formula for the column at `b`
  have key : ∀ a', flat X T a' b = ∑ k, e k a' * ∑ a'', e k a'' * flat X T a'' b :=
    reproduce e horth hnorm (fun a' => flat X T a' b) (fun k => ∑ r, v r b * cf r k)
      (flat_col_span X u v e cf hflat hcf b)
  unfold projX
  rw [← h1, key a]
  rfl

end GwExponent.Algebra
