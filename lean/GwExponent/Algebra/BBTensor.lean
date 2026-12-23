-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBTensorFin

/-!
# Two-function hypercontractivity on an arbitrary finite cube (package `BBTensor`, part BB)

Statements. For an equivalence `e : ι ≃ κ` of finite types, with `E = e.arrowCongr (Equiv.refl Bool)`
(`E x = x ∘ e.symm`):
* `corrK_arrowCongr`: `corrK r (E x) (E y) = corrK r x y`;
* `corrForm_arrowCongr`: `corrForm r (f ∘ E.symm) (g ∘ E.symm) = corrForm r f g`;
* `cubeNorm_arrowCongr`: `cubeNorm p (f ∘ E.symm) = cubeNorm p f`;
* `bb_tensor`: for `0 < r ≤ 1`, `f, g ≥ 0` on `ι → Bool`: `corrForm r f g ≤ ‖f‖_{1+r} ‖g‖_{1+r}`.

Proof plan.
* `corrK_arrowCongr`: unfold `corrK`, `Equiv.arrowCongr_apply`, `Function.comp`; `Fintype.prod_equiv e.symm`
  (or `(e.symm).prod_comp`): `∏_{k} bitK r (x (e.symm k)) (y (e.symm k)) = ∏_i bitK r (x i) (y i)`.
* `corrForm_arrowCongr`: unfold `corrForm`; reindex both sums by `E` (`(E.symm).sum_comp` or `Fintype.sum_equiv E`),
  `E.symm_apply_apply`, `corrK_arrowCongr`.
* `cubeNorm_arrowCongr`: unfold `cubeNorm`, `expect`; `nullLaw_eq_inv` on both sides with
  `Fintype.card_congr e`; reindex the sum by `E`.
* `bb_tensor`: `e := Fintype.equivFin ι`, `E := e.arrowCongr (Equiv.refl Bool)`; apply `bb_tensor_fin hr0 hr1 _`
  to `f ∘ E.symm`, `g ∘ E.symm` (nonneg) and rewrite with `corrForm_arrowCongr`, `cubeNorm_arrowCongr`.
  (`Fin (card ι)` has `DecidableEq`; the instance on `ι` is not used by these definitions.)
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem corrK_arrowCongr (e : ι ≃ κ) (r : ℝ) (x y : ι → Bool) :
    corrK r (e.arrowCongr (Equiv.refl Bool) x) (e.arrowCongr (Equiv.refl Bool) y) = corrK r x y := by
  unfold corrK
  exact Fintype.prod_equiv e.symm _ _ (fun k => rfl)

theorem corrForm_arrowCongr (e : ι ≃ κ) (r : ℝ) (f g : (ι → Bool) → ℝ) :
    corrForm r (f ∘ (e.arrowCongr (Equiv.refl Bool)).symm) (g ∘ (e.arrowCongr (Equiv.refl Bool)).symm) =
      corrForm r f g := by
  unfold corrForm
  symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun y => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, corrK_arrowCongr]

theorem cubeNorm_arrowCongr (e : ι ≃ κ) (p : ℝ) (f : (ι → Bool) → ℝ) :
    cubeNorm p (f ∘ (e.arrowCongr (Equiv.refl Bool)).symm) = cubeNorm p f := by
  unfold cubeNorm GwExponent.Streaming.expect
  congr 1
  symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun x => ?_)
  rw [nullLaw_eq_inv, nullLaw_eq_inv, Fintype.card_congr e]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem bb_tensor {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f g : (ι → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    corrForm r f g ≤ cubeNorm (1 + r) f * cubeNorm (1 + r) g := by
  set e := Fintype.equivFin ι
  have key := bb_tensor_fin hr0 hr1 (Fintype.card ι) (f ∘ (e.arrowCongr (Equiv.refl Bool)).symm)
    (g ∘ (e.arrowCongr (Equiv.refl Bool)).symm) (fun x => hf _) (fun x => hg _)
  rw [corrForm_arrowCongr, cubeNorm_arrowCongr, cubeNorm_arrowCongr] at key
  exact key

end GwExponent.Algebra
