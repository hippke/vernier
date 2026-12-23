-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT

/-!
# Train frames: reindexing, the permutation action, `V_F` is a subspace (package `NuFrameMem`)

Source: NORMN.md Thm 3 (frames as data, `S_j`-action `π_* F`, "the bases `π_* ψ` give the same matrices").

Statements.
* `nu_tEval_reindex`, `nu_tNormSq_reindex`: reading a tensor through a bijection `e : Fin a ≃ Fin j` of rows does
  not change `tEval` (any `y`) or `tNormSq`.
* `nu_mem_perm_iff`: `T ∈ V_{π_* F}` iff `T ∘ (· ∘ π⁻¹) ∈ V_F`.
* `nu_valid_perm`, `nu_perm_D`: the permuted frame is valid iff the frame is, same depth.
* `nu_mem_zero`, `nu_mem_add`, `nu_mem_smul`, `nu_mem_finsum`: `V_F` is a linear subspace.

Proof plan.
* reindexing: the map `w ↦ fun c => w (e.symm c)` from `Fin a → ι` to `Fin j → ι` is a bijection
  (`Equiv.arrowCongr e (Equiv.refl ι)` or `(e.arrowCongr (Equiv.refl ι))`); `Equiv.sum_comp`; for `tEval` also
  `∏_{k : Fin a} y (w k) = ∏_{c : Fin j} y (w (e.symm c))` (`Equiv.prod_comp e.symm`). Unfold `tEval tNormSq`.
* `nu_mem_perm_iff`: unfold `TFrame.Mem TFrame.perm`; `(F.e.trans π).symm c = F.e.symm (π.symm c)`
  (`Equiv.symm_trans_apply`); both sides are then syntactically the same after `Function.comp` (`Iff.rfl` after `simp only`).
* `nu_valid_perm`, `nu_perm_D`: `Iff.rfl` / `rfl` (only `e` changes).
* subspace: `Q = 0`; `Q + Q'` (`Finset.sum_add_distrib`, `mul_add`); `a • Q` (`Finset.mul_sum`, `mul_left_comm`);
  `nu_mem_finsum` by `Finset.induction_on` from `nu_mem_zero` and `nu_mem_add` (or directly with
  `Q g v = ∑_a Q_a g v`, `Finset.sum_comm`; choose `Q_a` by `choose` on the hypothesis).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j r : ℕ}

theorem nu_tEval_reindex {a : ℕ} (e : Fin a ≃ Fin j) (T : (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w : Fin a → ι => T (fun c => w (e.symm c))) y = tEval T y := by
  unfold tEval
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι)) _ _ (fun w => ?_)
  show T (fun c => w (e.symm c)) * ∏ k, y (w k) = T (fun c => w (e.symm c)) * ∏ c, y (w (e.symm c))
  congr 1
  exact (Equiv.prod_comp e.symm (fun k => y (w k))).symm

theorem nu_tNormSq_reindex {a : ℕ} (e : Fin a ≃ Fin j) (T : (Fin j → ι) → ℝ) :
    tNormSq (fun w : Fin a → ι => T (fun c => w (e.symm c))) = tNormSq T := by
  unfold tNormSq
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl ι)) _ _ (fun w => ?_)
  rfl

theorem nu_mem_perm_iff (F : TFrame ι j r) (π : Equiv.Perm (Fin j)) (T : (Fin j → ι) → ℝ) :
    (F.perm π).Mem T ↔ F.Mem (fun w => T (w ∘ π.symm)) := by
  dsimp only [TFrame.Mem, TFrame.perm]
  simp only [Equiv.symm_trans_apply, Function.comp_def]

theorem nu_perm_D (F : TFrame ι j r) (π : Equiv.Perm (Fin j)) : (F.perm π).D = F.D := by
  rfl

theorem nu_valid_perm (F : TFrame ι j r) (π : Equiv.Perm (Fin j)) : (F.perm π).Valid ↔ F.Valid := by
  exact Iff.rfl

theorem nu_mem_zero (F : TFrame ι j r) : F.Mem (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun u v => ?_⟩
  simp

theorem nu_mem_add (F : TFrame ι j r) {A B : (Fin j → ι) → ℝ} (hA : F.Mem A) (hB : F.Mem B) :
    F.Mem (fun w => A w + B w) := by
  obtain ⟨QA, hQA⟩ := hA
  obtain ⟨QB, hQB⟩ := hB
  refine ⟨fun g v => QA g v + QB g v, fun u v => ?_⟩
  simp only [hQA u v, hQB u v, mul_add, Finset.sum_add_distrib]

theorem nu_mem_smul (F : TFrame ι j r) (a : ℝ) {A : (Fin j → ι) → ℝ} (hA : F.Mem A) :
    F.Mem (fun w => a * A w) := by
  obtain ⟨Q, hQ⟩ := hA
  refine ⟨fun g v => a * Q g v, fun u v => ?_⟩
  simp only [hQ u v, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by ring)

theorem nu_mem_finsum (F : TFrame ι j r) {α : Type*} (s : Finset α) (A : α → (Fin j → ι) → ℝ)
    (hA : ∀ x ∈ s, F.Mem (A x)) : F.Mem (fun w => ∑ x ∈ s, A x w) := by
  have h := Finset.sum_induction A (fun B => F.Mem B)
    (fun a b ha hb => nu_mem_add F ha hb) (nu_mem_zero F) hA
  convert h using 1
  ext w
  simp [Finset.sum_apply]

end GwExponent.Algebra
