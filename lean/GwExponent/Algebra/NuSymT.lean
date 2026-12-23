-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs
import GwExponent.Algebra.SpineSym
import GwExponent.Algebra.SpineWords

/-!
# Symmetrisation, linearity of `tEval`, triangle inequality for `tNorm` (package `NuSymT`)

Source: NORMN.md Thm 1 proof, step "(Symmetry.)": `μ^{⊗j}` is invariant under all `π_*`, so
`⟨Sym x, μ^{⊗j}⟩ = ⟨x, μ^{⊗j}⟩`; Prop 2 (b) uses that `Sym` is self-adjoint.

Statements.
* `nu_tEval_add`, `nu_tEval_finsum`, `nu_tEval_smul`: `tEval` is linear in the tensor.
* `nu_tEval_symT`: `tEval (symT T) y = tEval T y`.
* `nu_symT_comp_perm`: `symT (T ∘ (· ∘ π)) = symT T`.
* `nu_symT_finsum`: `symT` commutes with finite sums.
* `nu_wInner_symT`: `wInner (symT A) B = wInner A (symT B)` (self-adjoint).
* `nu_tNorm_nonneg`, `nu_tNorm_smul`, `nu_tNorm_add_le`, `nu_tNorm_finsum_le` (triangle inequality).

Proof plan.
* linearity: unfold `tEval`; `Finset.sum_add_distrib`, `add_mul`, `Finset.sum_comm`, `Finset.sum_mul`, `Finset.mul_sum`.
* `nu_tEval_symT`: `symT T = (1/j!) ∑_π (T ∘ (· ∘ π))`; linearity; each term is `tEval T y` by
  `tEval_comp_perm` (SpineSym); `∑_π c = card (Perm (Fin j)) • c` with `Fintype.card_perm`, `Fintype.card_fin`;
  `j! ≠ 0` (`Nat.factorial_ne_zero`), `field_simp`.
* `nu_symT_comp_perm`: unfold; reindex the sum over `π'` by `π' ↦ π * π'` (`Equiv.sum_comp (Equiv.mulLeft π)`),
  `(w ∘ π') ∘ π = w ∘ (π' * π)`-type bookkeeping (`Equiv.Perm.coe_mul`, `Function.comp_assoc`); choose the side
  (`mulLeft` or `mulRight`) that matches.
* `nu_symT_finsum`: unfold; `Finset.sum_comm`, `Finset.sum_div`.
* `nu_wInner_symT`: unfold `wInner symT`; `Finset.sum_div`, `Finset.sum_comm`; for fixed `π` reindex
  `w ↦ w ∘ π.symm` (`Equiv.sum_comp` with `Equiv.arrowCongr π (Equiv.refl ι)` or `Equiv.piCongrLeft`), then
  reindex the permutation sum by `π ↦ π⁻¹` (`Equiv.sum_comp (Equiv.inv _)`).
* triangle inequality: `tNorm T = ‖(WithLp.equiv 2 ((Fin j → ι) → ℝ)).symm T‖` in `EuclideanSpace ℝ (Fin j → ι)`
  (`EuclideanSpace.norm_eq`, `Real.norm_eq_abs`, `sq_abs`); then `norm_add_le`, `norm_sum_le`. Alternatively
  Minkowski by hand: `(√a + √b)² ≥ a + b + 2 ∑ |A B|` via Cauchy-Schwarz `Finset.inner_mul_le_norm_mul_norm`.
  `nu_tNorm_smul`: `Real.sqrt_mul_self`, `mul_pow`, `Finset.mul_sum`, `Real.sqrt_mul`, `Real.sqrt_sq_eq_abs`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Reindexing a sum over words by `w ↦ w ∘ π` (private copy of the `SpineSym` helper). -/
private theorem sum_words_perm (π : Equiv.Perm (Fin j)) (F : (Fin j → ι) → ℝ) :
    ∑ w : Fin j → ι, F (w ∘ π) = ∑ w : Fin j → ι, F w := by
  have hb : Function.Bijective (fun w : Fin j → ι => w ∘ π) :=
    ⟨fun a b h => funext fun k => by simpa using congrFun h (π.symm k),
      fun b => ⟨b ∘ π.symm, funext fun k => by simp⟩⟩
  exact Fintype.sum_bijective (fun w => w ∘ π) hb _ _ (fun _ => rfl)

theorem nu_tEval_add (A B : (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w => A w + B w) y = tEval A y + tEval B y := by
  unfold tEval
  simp only [add_mul, Finset.sum_add_distrib]

theorem nu_tEval_smul (a : ℝ) (A : (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w => a * A w) y = a * tEval A y := by
  unfold tEval
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem nu_tEval_finsum {α : Type*} (s : Finset α) (F : α → (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w => ∑ a ∈ s, F a w) y = ∑ a ∈ s, tEval (F a) y := by
  unfold tEval
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem nu_tEval_symT (T : (Fin j → ι) → ℝ) (y : ι → ℝ) : tEval (symT T) y = tEval T y := by
  have key : tEval (symT T) y
      = ∑ π : Equiv.Perm (Fin j), ((j.factorial : ℝ))⁻¹ * tEval (fun w => T (w ∘ π)) y := by
    unfold tEval symT
    simp only [div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  rw [key]
  simp only [tEval_comp_perm]
  have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem nu_symT_comp_perm (T : (Fin j → ι) → ℝ) (π : Equiv.Perm (Fin j)) :
    symT (fun w => T (w ∘ π)) = symT T := by
  funext w
  unfold symT
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight π) (fun τ => T (w ∘ τ))

theorem nu_symT_finsum {α : Type*} (s : Finset α) (F : α → (Fin j → ι) → ℝ) (w : Fin j → ι) :
    symT (fun w' => ∑ a ∈ s, F a w') w = ∑ a ∈ s, symT (F a) w := by
  unfold symT
  rw [Finset.sum_comm, Finset.sum_div]

theorem nu_wInner_symT (A B : (Fin j → ι) → ℝ) : wInner (symT A) B = wInner A (symT B) := by
  -- Both sides equal `(1/j!) ∑_π ∑_w A w * B (w ∘ π)`; the left one is reindexed by `w ↦ w ∘ π`
  -- for each `π` and then by `π ↦ π⁻¹`.
  have hperm : ∀ π : Equiv.Perm (Fin j),
      ∑ w, A (w ∘ π) * B w = ∑ w, A w * B (w ∘ π.symm) := by
    intro π
    calc ∑ w, A (w ∘ π) * B w
        = ∑ w, (fun u => A u * B (u ∘ π.symm)) (w ∘ π) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have hw : (w ∘ π) ∘ π.symm = w := by
            funext k
            simp
          simp only [hw]
      _ = ∑ w, A w * B (w ∘ π.symm) := sum_words_perm π (fun u => A u * B (u ∘ π.symm))
  have hinv : ∑ π : Equiv.Perm (Fin j), ∑ w, A w * B (w ∘ π.symm)
      = ∑ π : Equiv.Perm (Fin j), ∑ w, A w * B (w ∘ π) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin j))) (fun π => ∑ w, A w * B (w ∘ π))
  have hpsum : ∑ π : Equiv.Perm (Fin j), ∑ w, A (w ∘ π) * B w
      = ∑ π : Equiv.Perm (Fin j), ∑ w, A w * B (w ∘ π) :=
    (Finset.sum_congr rfl fun π _ => hperm π).trans hinv
  have hL : wInner (symT A) B
      = (j.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j), ∑ w, A (w ∘ π) * B w := by
    unfold wInner symT
    simp only [div_eq_inv_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hR : wInner A (symT B)
      = (j.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j), ∑ w, A w * B (w ∘ π) := by
    unfold wInner symT
    simp only [div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hL, hpsum, ← hR]

theorem nu_tNorm_nonneg (T : (Fin j → ι) → ℝ) : 0 ≤ tNorm T := by
  unfold tNorm
  exact Real.sqrt_nonneg _

theorem nu_tNorm_smul (a : ℝ) (T : (Fin j → ι) → ℝ) : tNorm (fun w => a * T w) = |a| * tNorm T := by
  unfold tNorm tNormSq
  have h : ∑ w, (a * T w) ^ 2 = a ^ 2 * ∑ w, T w ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem nu_tNorm_add_le (A B : (Fin j → ι) → ℝ) : tNorm (fun w => A w + B w) ≤ tNorm A + tNorm B := by
  unfold tNorm tNormSq
  have ha0 : 0 ≤ ∑ w, A w ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hb0 : 0 ≤ ∑ w, B w ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  -- Cauchy-Schwarz: the cross term is bounded by the product of the norms
  have hS : (∑ w, A w * B w) ^ 2 ≤ (∑ w, A w ^ 2) * ∑ w, B w ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ A B
  have hS' : ∑ w, A w * B w ≤ Real.sqrt (∑ w, A w ^ 2) * Real.sqrt (∑ w, B w ^ 2) := by
    rw [← Real.sqrt_mul ha0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hS)
  have hexp : ∑ w, (A w + B w) ^ 2
      = (∑ w, A w ^ 2) + (∑ w, B w ^ 2) + 2 * ∑ w, A w * B w := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hsq : (Real.sqrt (∑ w, A w ^ 2) + Real.sqrt (∑ w, B w ^ 2)) ^ 2
      = (∑ w, A w ^ 2) + (∑ w, B w ^ 2)
        + 2 * (Real.sqrt (∑ w, A w ^ 2) * Real.sqrt (∑ w, B w ^ 2)) := by
    rw [add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    ring
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hexp, hsq]
  linarith

theorem nu_tNorm_finsum_le {α : Type*} (s : Finset α) (F : α → (Fin j → ι) → ℝ) :
    tNorm (fun w => ∑ a ∈ s, F a w) ≤ ∑ a ∈ s, tNorm (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tNorm, tNormSq]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (nu_tNorm_add_le (F x) (fun w => ∑ a ∈ s, F a w)).trans (add_le_add le_rfl ih)

end GwExponent.Algebra
