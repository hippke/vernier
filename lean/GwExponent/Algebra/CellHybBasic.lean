-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Hybrid boards: bookkeeping (package `CellHybBasic`)

Source: CELL.md Thm 6.1 proof (hybrids `E_0 … E_K`). Pure recursion facts about `stage`, `hybStage`, `hybForce`.

* `cell_hybStage_zero`: hybrid `0` is the original run.
* `cell_hybStage_succ_le`: hybrids `j` and `j+1` agree on the first `n ≤ j` rows.
* `cell_hybStage_eq_force`, `cell_hybStage_succ_eq_force`: hybrids `j` and `j+1` are the forced run with row `j` sending
  its message, resp. the coin value at its atom.
* `cell_hybForce_update`, `cell_hybStage_update`: neither reads the coin of row `j`.
* `cell_hybAcc_zero`: the acceptance of hybrid `0` is the original acceptance.

Proof plan. Induction on `n` (unfold the recursions, `dif_pos`/`dif_neg`, `if_pos`/`if_neg` with `omega`).
`eq_force`: prove `∀ n, T.hybStage part j u x n = T.hybForce part j a u x n` with `a = msg j (hybStage j u x j) x`:
for `n < j` both use coins, at `n = j` both send `a` (the boards at stage `j` coincide by the induction hypothesis), for
`n > j` both use messages. `succ_eq_force` likewise. `update`: rows `< j` read `u b` with `b ≠ j`
(`Function.update_noteq`); hybrid `j` and the forced run never read `u j`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [DecidableEq α] {K : ℕ}

namespace TwoLayer

/-- Hybrid `0` has no coin rows: its board is the original board after `n` steps. -/
theorem cell_hybStage_zero (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) (n : ℕ) :
    T.hybStage part 0 u x n = T.stage x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · simp only [hybStage, stage, dif_pos hK, ih, Nat.not_lt_zero, if_false]
    · simp only [hybStage, stage, dif_neg hK, ih]

/-- Hybrids `j + 1` and `j` agree on the first `n ≤ j` rows (only rows `< j + 1` read coins, and those are the same). -/
theorem cell_hybStage_succ_le (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (j : ℕ) (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) (n : ℕ) (hn : n ≤ j) :
    T.hybStage part (j + 1) u x n = T.hybStage part j u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnj : n < j := by omega
    have hind := ih (by omega)
    by_cases hK : n < K
    · simp only [hybStage, dif_pos hK, hind, if_pos hnj, if_pos (show n < j + 1 by omega)]
    · simp only [hybStage, dif_neg hK, hind]

/-- Auxiliary: hybrid `j` (row `j` sends the value `a`) is the forced run, at every step.

The boards coincide at every step: rows `< j` read the same coins, row `j` sends `a = msg j (hybStage j) x`
(the board of hybrid `j` at step `j` is the board of the forced run there), and rows `> j` send messages. -/
private theorem hybStage_eq_hybForce_aux (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α)
    (x : ι → Bool) (a : α) (ha : a = T.msg j (T.hybStage part j u x j) x) (n : ℕ) :
    T.hybStage part j u x n = T.hybForce part j a u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · rcases lt_trichotomy n (j : ℕ) with hlt | heq | hgt
      · simp only [hybStage, hybForce, dif_pos hK, if_pos hlt, ih]
      · subst heq
        have hfin : (⟨(j : ℕ), hK⟩ : Fin K) = j := Fin.ext rfl
        simp only [hybStage, hybForce, dif_pos hK, lt_irrefl, if_false, if_true, hfin, ← ha]
        rw [ih]
      · simp only [hybStage, hybForce, dif_pos hK, not_lt.mpr hgt.le, hgt.ne', if_false, ih]
    · simp only [hybStage, hybForce, dif_neg hK, ih]

/-- Auxiliary: hybrid `j + 1` is the forced run with row `j` sending the coin value at its atom. -/
private theorem hybStage_succ_eq_hybForce_aux (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α)
    (x : ι → Bool) (a : α) (ha : a = u j (T.hybStage part j u x j) (part j (T.hybStage part j u x j) x)) (n : ℕ) :
    T.hybStage part ((j : ℕ) + 1) u x n = T.hybForce part j a u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · rcases lt_trichotomy n (j : ℕ) with hlt | heq | hgt
      · simp only [hybStage, hybForce, dif_pos hK, if_pos hlt, if_pos (show n < (j : ℕ) + 1 by omega), ih]
      · subst heq
        have hfin : (⟨(j : ℕ), hK⟩ : Fin K) = j := Fin.ext rfl
        have hb := cell_hybStage_succ_le T part (j : ℕ) u x (j : ℕ) le_rfl
        have ih2 : T.hybStage part (j : ℕ) u x j = T.hybForce part j a u x j := hb.symm.trans ih
        simp only [hybStage, hybForce, dif_pos hK, lt_irrefl, if_false, if_true, lt_add_one, hb, hfin, ← ha]
        rw [ih2]
      · simp only [hybStage, hybForce, dif_pos hK, not_lt.mpr hgt.le, hgt.ne', if_false,
          show ¬ n < (j : ℕ) + 1 by omega, ih]
    · simp only [hybStage, hybForce, dif_neg hK, ih]

/-- Hybrid `j` after all rows is the forced run with row `j` sending the message of hybrid `j` at its atom. -/
theorem cell_hybStage_eq_force (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) :
    T.hybStage part j u x K = T.hybForce part j (T.msg j (T.hybStage part j u x j) x) u x K := by
  exact hybStage_eq_hybForce_aux T part j u x _ rfl K

/-- Hybrid `j + 1` after all rows is the forced run with row `j` sending the coin value at its atom. -/
theorem cell_hybStage_succ_eq_force (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α)
    (x : ι → Bool) :
    T.hybStage part ((j : ℕ) + 1) u x K =
      T.hybForce part j (u j (T.hybStage part j u x j) (part j (T.hybStage part j u x j) x)) u x K := by
  exact hybStage_succ_eq_hybForce_aux T part j u x _ rfl K

/-- Hybrid forced runs do not read the coin table of row `j`. -/
theorem cell_hybForce_update (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (j : Fin K) (a : α) (u : Fin K → (Fin K → Option α) → Ι → α) (t : (Fin K → Option α) → Ι → α)
    (x : ι → Bool) (n : ℕ) :
    T.hybForce part j a (Function.update u j t) x n = T.hybForce part j a u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · by_cases hlt : n < j
      · have hne : (⟨n, hK⟩ : Fin K) ≠ j := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_mk] at this
          omega
        simp only [hybForce, dif_pos hK, if_pos hlt, ih, Function.update_of_ne hne]
      · simp only [hybForce, dif_pos hK, if_neg hlt, ih]
    · simp only [hybForce, dif_neg hK, ih]

/-- Hybrid stages do not read the coin table of row `j`. -/
theorem cell_hybStage_update (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α) (t : (Fin K → Option α) → Ι → α) (x : ι → Bool) (n : ℕ) :
    T.hybStage part j (Function.update u j t) x n = T.hybStage part j u x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · by_cases hlt : n < j
      · have hne : (⟨n, hK⟩ : Fin K) ≠ j := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_mk] at this
          omega
        simp only [hybStage, dif_pos hK, if_pos hlt, ih, Function.update_of_ne hne]
      · simp only [hybStage, dif_pos hK, if_neg hlt, ih]
    · simp only [hybStage, dif_neg hK, ih]

/-- The acceptance of hybrid `0` is the original acceptance. -/
theorem cell_hybAcc_zero (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (g : (Fin K → Option α) → Lf → ℝ) (u : Fin K → (Fin K → Option α) → Ι → α) (x : ι → Bool) :
    T.hybAcc part g 0 u x = T.acc g x := by
  simp only [hybAcc, acc, board, cell_hybStage_zero]

end TwoLayer

end GwExponent.Algebra
