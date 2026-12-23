-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircInterp

/-!
# Row components: sections, row dependence, vanishing of leaves (package `CircRows`)

Facts about `compMap` and the values of the component semantics `compI` used by the decomposition
(hamilton Lemma 3.3: "the component at row set `I` depends only on the variables in the rows `I`").

Proof plan.
1. `secOn_injOn`: for `c, c' ∈ I` with `w c = w c'`: `c = χ (w c) = χ (w c') = c'`.
2. `card_image_of_secOn`: `Finset.card_image_of_injOn` with step 1.
3. `rowsDep_mono`, `rowsDep_mul`: unfold `RowsDep`; immediate.
4. `rowsDep_compMap`: if `w, w'` agree on `I` then `SecOn χ I w ↔ SecOn χ I w'` and `I.image w = I.image w'`
   (`Finset.image_congr`); unfold `compMap`, `split_ifs`.
5. `compMap_var_eq_zero`: if `SecOn χ I w` then `(I.image w).card = I.card ≥ 2` (step 2), so
   `I.image w ≠ {i}` (`Finset.card_singleton`); unfold `sqI`, `compMap`; `simp`.
   `compMap_const_eq_zero`: `I.image w ≠ ∅` (`Finset.image_nonempty`).
6. `compI_val_rowsDep`, `compI_run_rowsDep`: `Interp.val_induction` / `run_induction` (CircInterp) with
   `P v := ∀ I, RowsDep I (v I)`: zero (constant), var/const (step 4), add (sum of two), mul: each summand of
   `rconv P Q I w` depends on rows `I₁ ⊆ I` and `I \ I₁ ⊆ I` (step 3 with `Finset.sdiff_subset`), then
   `Finset.sum_congr`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem secOn_injOn {χ : ι → Fin j} {I : Finset (Fin j)} {w : Fin j → ι} (h : SecOn χ I w) :
    Set.InjOn w (↑I : Set (Fin j)) := by
  intro c hc c' hc' hcc'
  have h1 := h c (Finset.mem_coe.mp hc)
  have h2 := h c' (Finset.mem_coe.mp hc')
  rw [hcc'] at h1
  exact h1.symm.trans h2

theorem card_image_of_secOn {χ : ι → Fin j} {I : Finset (Fin j)} {w : Fin j → ι} (h : SecOn χ I w) :
    (I.image w).card = I.card := by
  exact Finset.card_image_of_injOn (secOn_injOn h)

theorem rowsDep_mono {A B : Finset (Fin j)} (hAB : A ⊆ B) {g : (Fin j → ι) → ℝ} (hg : RowsDep A g) :
    RowsDep B g := by
  exact fun w w' hw => hg w w' (fun c hc => hw c (hAB hc))

theorem rowsDep_mul {A : Finset (Fin j)} {f g : (Fin j → ι) → ℝ} (hf : RowsDep A f) (hg : RowsDep A g) :
    RowsDep A (fun w => f w * g w) := by
  intro w w' hw
  show f w * g w = f w' * g w'
  rw [hf w w' hw, hg w w' hw]

theorem rowsDep_compMap (χ : ι → Fin j) (F : Finset ι → ℝ) (I : Finset (Fin j)) :
    RowsDep I (compMap χ F I) := by
  intro w w' hw
  have hS : SecOn χ I w ↔ SecOn χ I w' := by
    constructor
    · intro h c hc
      rw [← hw c hc]
      exact h c hc
    · intro h c hc
      rw [hw c hc]
      exact h c hc
  have himg : I.image w = I.image w' := Finset.image_congr (fun c hc => hw c (Finset.mem_coe.mp hc))
  show compMap χ F I w = compMap χ F I w'
  unfold compMap
  by_cases h : SecOn χ I w
  · rw [if_pos h, if_pos (hS.mp h), himg]
  · rw [if_neg h, if_neg (fun h' => h (hS.mpr h'))]

theorem compMap_var_eq_zero (χ : ι → Fin j) (i : ι) {I : Finset (Fin j)} (hI : 2 ≤ I.card) :
    compMap χ (sqI.var i) I = 0 := by
  funext w
  show compMap χ (sqI.var i) I w = 0
  unfold compMap
  by_cases h : SecOn χ I w
  · rw [if_pos h]
    have hc := card_image_of_secOn h
    show (if I.image w = {i} then (1 : ℝ) else 0) = 0
    rw [if_neg]
    intro heq
    have h1 : (I.image w).card = 1 := by rw [heq]; rfl
    omega
  · rw [if_neg h]

theorem compMap_const_eq_zero (χ : ι → Fin j) (c : ℝ) {I : Finset (Fin j)} (hI : I.Nonempty) :
    compMap χ (sqI.const c) I = 0 := by
  funext w
  show compMap χ (sqI.const c) I w = 0
  unfold compMap
  by_cases h : SecOn χ I w
  · rw [if_pos h]
    show (if I.image w = ∅ then c else 0) = 0
    rw [if_neg]
    exact (hI.image w).ne_empty
  · rw [if_neg h]

/-- The constant-zero component is row-dependent on every row set. -/
private theorem compI_zero_rowsDep (χ : ι → Fin j) :
    ∀ I : Finset (Fin j), RowsDep I ((compI χ).zero I) :=
  fun I w w' _ => rfl

/-- The variable components are row-dependent (`compMap_var`, `rowsDep_compMap`). -/
private theorem compI_var_rowsDep (χ : ι → Fin j) (i : ι) :
    ∀ I : Finset (Fin j), RowsDep I ((compI χ).var i I) :=
  fun I => rowsDep_compMap χ _ I

/-- The constant components are row-dependent (`rowsDep_compMap`). -/
private theorem compI_const_rowsDep (χ : ι → Fin j) (c : ℝ) :
    ∀ I : Finset (Fin j), RowsDep I ((compI χ).const c I) :=
  fun I => rowsDep_compMap χ _ I

/-- Sums of row-dependent components are row-dependent. -/
private theorem compI_add_rowsDep (χ : ι → Fin j) (a b : Finset (Fin j) → (Fin j → ι) → ℝ)
    (ha : ∀ I, RowsDep I (a I)) (hb : ∀ I, RowsDep I (b I)) :
    ∀ I : Finset (Fin j), RowsDep I ((compI χ).add a b I) := by
  intro I w w' hw
  show a I w + b I w = a I w' + b I w'
  rw [ha I w w' hw, hb I w w' hw]

/-- Row convolutions of row-dependent components are row-dependent: each summand splits on `I₁ ⊆ I`. -/
private theorem compI_mul_rowsDep (χ : ι → Fin j) (a b : Finset (Fin j) → (Fin j → ι) → ℝ)
    (ha : ∀ I, RowsDep I (a I)) (hb : ∀ I, RowsDep I (b I)) :
    ∀ I : Finset (Fin j), RowsDep I ((compI χ).mul a b I) := by
  intro I w w' hw
  show ∑ I1 ∈ I.powerset, a I1 w * b (I \ I1) w = ∑ I1 ∈ I.powerset, a I1 w' * b (I \ I1) w'
  apply Finset.sum_congr rfl
  intro I1 hI1
  have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
  have h1 := rowsDep_mono hsub (ha I1) w w' hw
  have h2 := rowsDep_mono (Finset.sdiff_subset) (hb (I \ I1)) w w' hw
  rw [h1, h2]

theorem compI_val_rowsDep (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) (I : Finset (Fin j)) :
    RowsDep I ((compI χ).val gs k I) := by
  exact Interp.val_induction (compI χ) (fun v => ∀ I, RowsDep I (v I)) (compI_zero_rowsDep χ)
    (compI_var_rowsDep χ) (compI_const_rowsDep χ) (compI_add_rowsDep χ) (compI_mul_rowsDep χ) gs k I

theorem compI_run_rowsDep (χ : ι → Fin j) (C : Circuit ι) (I : Finset (Fin j)) :
    RowsDep I ((compI χ).run C I) := by
  exact Interp.run_induction (compI χ) (fun v => ∀ I, RowsDep I (v I)) (compI_zero_rowsDep χ)
    (compI_var_rowsDep χ) (compI_const_rowsDep χ) (compI_add_rowsDep χ) (compI_mul_rowsDep χ) C I

end GwExponent.Algebra
