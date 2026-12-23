-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBSize

/-!
# The prefix computes the copy sums (package `CircBChain`)

In the component semantics `compI χ` (any colouring `χ` of the copy variables), the prefix gate
`D · vIdx l + i` holds `∑_{c ≤ i} var (l, c)`; in particular the input `l` of `subI D (compI χ)` is
`∑_{c : Fin D} (compI χ).var (l, c)` (pointwise in the row set and the word).
Source: CANCEL.md sect. 3, Thm B ("substitute `X_l ← ∑_c X_l^(c)`").

Proof plan.
1. `compI_const_zero`: unfold `compI`, `compMap`, `sqI`: both branches are `0` (`split_ifs <;> simp`).
2. `chain_val`: induction on `i` (with `hi : i < D`). Index `q = D · vIdx l + i < |ι| D` (`vIdx_lt`,
   `Nat.mul_le_mul_left`, `omega`), `Interp.val_eq_step` (`prefixG_length`), `prefixG_getElem`, `Interp.step`.
   Base `i = 0`: `Interp.opd` of `const 0` is `compI_const_zero`; the filter `{c : (c : ℕ) ≤ 0}` is `{⟨0, _⟩}`
   (`Finset.sum_eq_single`, `Fin.ext`, `zero_add`). Step `i + 1`: `Interp.opd_pre_gate` with `q - 1 < q`
   gives `val … (D · vIdx l + i)`, the induction hypothesis, and the filter for `i + 1` is the filter for `i`
   plus `⟨i + 1, _⟩` (`Finset.sum_filter`, split the sum over `Fin D` by `(c : ℕ) ≤ i` / `= i + 1`; `Fin.ext`, `omega`).
   `compI` addition is pointwise (`rfl`), so `funext I w` and `ring`/`Finset.sum_insert`.
3. `circB_chain_sum`: `subI`, `sumIdx`, `chain_val` with `i = D - 1` (`D - 1 < D` from `hD`), and the filter
   `(c : ℕ) ≤ D - 1` is all of `Fin D` (`Finset.filter_true_of_mem`, `omega` with `c.2`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant `0` has the zero component: both branches of `compMap` vanish on `sqI.const 0`. -/
theorem compI_const_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {j : ℕ} (χ : κ → Fin j) :
    (compI χ).const 0 = fun _ _ => 0 := by
  funext I w
  show compMap χ (sqI.const 0) I w = 0
  unfold compMap
  split_ifs <;> simp [sqI]

/-- The index `D · vIdx l + i` of the prefix gate for the copy `i < D` lies in the list `prefixG ι D`. -/
theorem prefix_idx_lt {D : ℕ} (l : ι) {i : ℕ} (hi : i < D) :
    D * vIdx l + i < (prefixG ι D).length := by
  rw [prefixG_length]
  have h1 : vIdx l + 1 ≤ Fintype.card ι := vIdx_lt l
  have h2 : D * (vIdx l + 1) ≤ D * Fintype.card ι := Nat.mul_le_mul_left D h1
  rw [Nat.mul_add, mul_one, mul_comm D (Fintype.card ι)] at h2
  omega

theorem chain_val {D j : ℕ} (χ : ι × Fin D → Fin j) (l : ι) {i : ℕ} (hi : i < D) :
    (compI χ).val (prefixG ι D) (D * vIdx l + i) =
      fun I w => ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) ≤ i), (compI χ).var (l, c) I w := by
  induction i with
  | zero =>
    have hlen0 : D * vIdx l + 0 < (prefixG ι D).length := prefix_idx_lt l hi
    have hf : univ.filter (fun c : Fin D => (c : ℕ) ≤ 0) = {⟨0, hi⟩} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    rw [Interp.val_eq_step _ _ hlen0, prefixG_getElem l hi hlen0, Interp.step, if_pos rfl, hf]
    funext I w
    have hc : compMap χ (sqI.const 0) I w = 0 := congrFun (congrFun (compI_const_zero χ) I) w
    rw [sum_singleton]
    show compMap χ (sqI.const 0) I w + compMap χ (sqI.var (l, ⟨0, hi⟩)) I w =
      (compI χ).var (l, ⟨0, hi⟩) I w
    rw [hc, zero_add]
    rfl
  | succ i ih =>
    have hi' : i < D := by omega
    have hlen : D * vIdx l + (i + 1) < (prefixG ι D).length := prefix_idx_lt l hi
    have hsub : D * vIdx l + (i + 1) - 1 = D * vIdx l + i := by omega
    have hf : univ.filter (fun c : Fin D => (c : ℕ) ≤ i + 1) =
        insert ⟨i + 1, hi⟩ (univ.filter (fun c : Fin D => (c : ℕ) ≤ i)) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnm : (⟨i + 1, hi⟩ : Fin D) ∉ univ.filter (fun c : Fin D => (c : ℕ) ≤ i) := by
      simp only [mem_filter, mem_univ, true_and, not_le]
      omega
    rw [Interp.val_eq_step _ _ hlen, prefixG_getElem l hi hlen, Interp.step,
      if_neg (Nat.add_one_ne_zero i), Interp.opd_pre_gate,
      if_pos (show D * vIdx l + (i + 1) - 1 < D * vIdx l + (i + 1) by omega), hsub, ih hi', hf]
    funext I w
    show (∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) ≤ i), (compI χ).var (l, c) I w)
        + (compI χ).var (l, ⟨i + 1, hi⟩) I w = _
    rw [sum_insert hnm, add_comm]

theorem circB_chain_sum {D j : ℕ} (hD : 1 ≤ D) (χ : ι × Fin D → Fin j) (l : ι) :
    (subI D (compI χ)).var l = fun I w => ∑ c : Fin D, (compI χ).var (l, c) I w := by
  show (compI χ).val (prefixG ι D) (D * vIdx l + (D - 1)) = _
  rw [chain_val χ l (show D - 1 < D by omega)]
  have hf : univ.filter (fun c : Fin D => (c : ℕ) ≤ D - 1) = univ :=
    Finset.filter_true_of_mem (fun c _ => by have := c.isLt; omega)
  rw [hf]

end GwExponent.Algebra
