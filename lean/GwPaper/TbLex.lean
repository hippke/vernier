-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbDefs

/-!
# Tb package `TbLex`: the tie-break key and measurability of the nearest-point cell

Statements:
* `tb_key_lt_iff`: `tbKey y < tbKey z` unfolds to the explicit lexicographic disjunction;
* `tb_key_injective`: `tbKey` is injective;
* `tb_key_lt_of_sqn`: `sqn y < sqn z → tbKey y < tbKey z`; `tb_sqn_le_of_key`: `tbKey y < tbKey z → sqn y ≤ sqn z`;
* `tb_measurableSet_keyLt`: for a fixed `c`, `{y | tbKey y < tbKey (y - c)}` is measurable;
* `tb_measurableSet_cell`: `tbCell` is measurable.

Proof plan.
1. `tb_key_lt_iff`: `unfold tbKey`, then `simp only [Prod.Lex.toLex_lt_toLex]` three times (it is
   `toLex x < toLex y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2`); the inner components are again `toLex` pairs, so
   repeated `simp only [Prod.Lex.toLex_lt_toLex, toLex_inj]` (or `Prod.Lex.lt_iff`) gives the statement. `Iff.rfl`
   after `simp` may close it.
2. `tb_key_injective`: `intro y z h; unfold tbKey at h`; `toLex` is injective (`toLex_inj` / `Prod.ext_iff`), so
   `y 0 = z 0`, `y 1 = z 1`, `y 2 = z 2`; `funext i; fin_cases i <;> assumption`.
3. `tb_key_lt_of_sqn`: `(tb_key_lt_iff y z).2 (Or.inl h)`. `tb_sqn_le_of_key`: `rcases (tb_key_lt_iff y z).1 h` with
   `h | ⟨h, _⟩`; `h.le` / `h.le` from `Eq`.
4. `tb_measurableSet_keyLt`: `simp_rw [tb_key_lt_iff]`; the set is a finite union/intersection of the sets
   `{y | f y < g y}` and `{y | f y = g y}` with continuous `f g` (`sqn`, coordinates, `fun y => sqn (y - c)` --
   `continuous_finset_sum`, `continuous_apply`, `fun_prop`); use `measurableSet_lt`, `measurableSet_eq_fun`,
   `MeasurableSet.union`, `MeasurableSet.inter` (write `{y | P y ∨ Q y} = {y | P y} ∪ {y | Q y}` via `Set.setOf_or`,
   `Set.setOf_and`). Measurability of `sqn`: `Finset.measurable_sum` / `Continuous.measurable`.
5. `tb_measurableSet_cell`: `tbCell = ⋂ k : Fin 3 → ℤ, ({y | k = 0} ∪ {y | tbKey y < tbKey (y - bccHom k)})`
   (`ext y; simp [tbCell, or_iff_not_imp_left]`); `MeasurableSet.iInter` (the index type `Fin 3 → ℤ` is countable:
   `inferInstance`), `MeasurableSet.union (MeasurableSet.const _) (tb_measurableSet_keyLt _)`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_key_lt_iff (y z : Fin 3 → ℝ) :
    tbKey y < tbKey z ↔ sqn y < sqn z ∨ (sqn y = sqn z ∧ (y 0 < z 0 ∨ (y 0 = z 0 ∧
      (y 1 < z 1 ∨ (y 1 = z 1 ∧ y 2 < z 2))))) := by
  unfold tbKey
  simp only [Prod.Lex.toLex_lt_toLex]

theorem tb_key_injective : Function.Injective tbKey := by
  intro y z h
  unfold tbKey at h
  simp only [toLex_inj, Prod.mk.injEq] at h
  obtain ⟨-, h0, h1, h2⟩ := h
  funext i
  fin_cases i <;> simp [h0, h1, h2]

theorem tb_key_lt_of_sqn (y z : Fin 3 → ℝ) (h : sqn y < sqn z) : tbKey y < tbKey z := by
  exact (tb_key_lt_iff y z).2 (Or.inl h)

theorem tb_sqn_le_of_key (y z : Fin 3 → ℝ) (h : tbKey y < tbKey z) : sqn y ≤ sqn z := by
  rw [tb_key_lt_iff] at h
  rcases h with h | ⟨h1, _⟩
  · exact h.le
  · exact h1.le

theorem tb_measurableSet_keyLt (c : Fin 3 → ℝ) : MeasurableSet {y : Fin 3 → ℝ | tbKey y < tbKey (y - c)} := by
  have m1 : Measurable (fun y : Fin 3 → ℝ => sqn y) :=
    Continuous.measurable (by simp only [tb_sqn_eq]; fun_prop)
  have m2 : Measurable (fun y : Fin 3 → ℝ => sqn (y - c)) :=
    Continuous.measurable (by simp only [tb_sqn_eq]; fun_prop)
  have p : ∀ i : Fin 3, Measurable (fun y : Fin 3 → ℝ => y i) := fun i => measurable_pi_apply i
  have q : ∀ i : Fin 3, Measurable (fun y : Fin 3 → ℝ => (y - c) i) := fun i =>
    Continuous.measurable (by fun_prop)
  have hA : MeasurableSet {y : Fin 3 → ℝ | sqn y < sqn (y - c)} := measurableSet_lt m1 m2
  have hE : MeasurableSet {y : Fin 3 → ℝ | sqn y = sqn (y - c)} := measurableSet_eq_fun m1 m2
  have hB : MeasurableSet {y : Fin 3 → ℝ | y 0 < (y - c) 0} := measurableSet_lt (p 0) (q 0)
  have hB' : MeasurableSet {y : Fin 3 → ℝ | y 0 = (y - c) 0} := measurableSet_eq_fun (p 0) (q 0)
  have hC : MeasurableSet {y : Fin 3 → ℝ | y 1 < (y - c) 1} := measurableSet_lt (p 1) (q 1)
  have hC' : MeasurableSet {y : Fin 3 → ℝ | y 1 = (y - c) 1} := measurableSet_eq_fun (p 1) (q 1)
  have hD : MeasurableSet {y : Fin 3 → ℝ | y 2 < (y - c) 2} := measurableSet_lt (p 2) (q 2)
  have key : {y : Fin 3 → ℝ | tbKey y < tbKey (y - c)} =
      {y | sqn y < sqn (y - c)} ∪ ({y | sqn y = sqn (y - c)} ∩
        ({y | y 0 < (y - c) 0} ∪ ({y | y 0 = (y - c) 0} ∩
          ({y | y 1 < (y - c) 1} ∪ ({y | y 1 = (y - c) 1} ∩ {y | y 2 < (y - c) 2}))))) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    exact tb_key_lt_iff y (y - c)
  rw [key]
  exact hA.union (hE.inter (hB.union (hB'.inter (hC.union (hC'.inter (hD))))))

theorem tb_measurableSet_cell : MeasurableSet tbCell := by
  have h : tbCell = ⋂ k : Fin 3 → ℤ,
      ({y : Fin 3 → ℝ | k = 0} ∪ {y | tbKey y < tbKey (y - bccHom k)}) := by
    ext y
    simp only [tbCell, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    constructor
    · intro hy k
      by_cases hk : k = 0
      · exact Or.inl hk
      · exact Or.inr (hy k hk)
    · intro hy k hk
      rcases hy k with h | h
      · exact absurd h hk
      · exact h
  rw [h]
  exact MeasurableSet.iInter fun k =>
    MeasurableSet.union (MeasurableSet.const _) (tb_measurableSet_keyLt _)

end GwPaper.Ct
