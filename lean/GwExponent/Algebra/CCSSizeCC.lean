-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSSizeGen
import GwExponent.Algebra.ValChirpBasics

/-!
# Size of the colour-coded product formula (package `CCSSizeCC`)

* `ccExpr_size_le`: `(ccExpr l wt a addr d e).toCirc.size ≤ l.length · (2^d + 2 · card ι + 1)`.
* `ccsCirc_size_le`: for the chirp, `(ccsCirc m h col d e).size ≤ m⁶ (2^d + 4 m³ + 1)` (equality holds for
  `colAddr` with `2 m³ ≤ 2^e`, but only `≤` is frozen). This is the honest size of the formula: `≈ 4 n³`, not the
  notes' `O(n² polylog)` shared front end (CCSPREAD Prop 5, not formalised).

Proof plan.
* `ccExpr_size_le`: `toCirc_size`, `ccExpr`, `nodes_sumE`; each summand is
  `(mul (const _) (prodE _ d 0)).nodes = 1 + (2^d - 1) + ∑_{c<2^d} 2 · (colourList addr e c).length`
  (`nodes_prodE` with `p = 0`: `Ico 0 (2^d) = range (2^d)`, `Finset.range_eq_Ico`, `zero_mul`, `one_mul`;
  `nodes_linE`). `(colourList addr e c).length = (univ.filter (addr · / 2^e = c)).card` (`Finset.length_toList`),
  and `∑_{c<2^d} card(filter (addr i / 2^e = c)) ≤ card ι` (`Finset.card_eq_sum_card_fiberwise` /
  `Finset.sum_card_fiberwise_eq_card_filter`, then `Finset.card_filter_le`, `Finset.card_univ`). Sum over the list:
  `List.sum_map_le` style (`List.sum_le_card_nsmul` with the uniform bound per label) and `Nat.sub_add_cancel`
  (`Nat.one_le_two_pow`).
* `ccsCirc_size_le`: `ccsCirc`, `ccExpr_size_le`; `Finset.length_toList`, `Finset.card_univ`, `card_label`;
  `Fintype.card (CIdx m) = m³ · 2` (`Fintype.card_prod`, `Fintype.card_fin`); `Nat.mul_le_mul_left`, `ring_nf`/`nlinarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The number of letters of colour `c` is the cardinality of its fibre. -/
private theorem colourList_length {ι : Type*} [Fintype ι] (addr : ι → ℕ) (e c : ℕ) :
    (colourList addr e c).length = (univ.filter (fun i => addr i / 2 ^ e = c)).card := by
  unfold colourList
  exact Finset.length_toList _

/-- The colour classes `c < D` together contain at most `card ι` letters (each letter lies in at most one class). -/
private theorem sum_colour_card_le {ι : Type*} [Fintype ι] (addr : ι → ℕ) (e D : ℕ) :
    ∑ c ∈ range D, (univ.filter (fun i => addr i / 2 ^ e = c)).card ≤ Fintype.card ι := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ i : ι, ∑ c ∈ range D, (if addr i / 2 ^ e = c then 1 else 0)
      ≤ ∑ _i : ι, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
    _ = Fintype.card ι := by simp

/-- Gate count of one summand `const w · ∏_{c<2^d} (linear form on colour c)`: at most `2^d + 2 card ι`. -/
private theorem nodes_summand_le {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : ι → ℝ) (addr : ι → ℕ)
    (d e : ℕ) :
    (SExpr.mul (.const w) (prodE (fun c => linE a (colourList addr e c)) d 0)).nodes ≤
      2 ^ d + 2 * Fintype.card ι := by
  have hP := nodes_prodE (fun c => linE a (colourList addr e c)) d 0
  simp only [zero_mul, zero_add, one_mul, ← Finset.range_eq_Ico, nodes_linE] at hP
  have hS : ∑ c ∈ range (2 ^ d), 2 * (colourList addr e c).length ≤ 2 * Fintype.card ι := by
    rw [← Finset.mul_sum]
    simp only [colourList_length]
    exact Nat.mul_le_mul_left 2 (sum_colour_card_le addr e (2 ^ d))
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  simp only [SExpr.nodes]
  rw [hP]
  omega

theorem ccExpr_size_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} (l : List Θ) (wt : Θ → ℝ)
    (a : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    (ccExpr l wt a addr d e).toCirc.size ≤ l.length * (2 ^ d + 2 * Fintype.card ι + 1) := by
  rw [toCirc_size]
  unfold ccExpr
  rw [nodes_sumE]
  have hle : (l.map (fun θ => (SExpr.mul (.const (wt θ))
      (prodE (fun c => linE (a θ) (colourList addr e c)) d 0)).nodes)).sum ≤
      l.length * (2 ^ d + 2 * Fintype.card ι) := by
    calc _ ≤ (l.map (fun θ => (SExpr.mul (.const (wt θ))
          (prodE (fun c => linE (a θ) (colourList addr e c)) d 0)).nodes)).length •
            (2 ^ d + 2 * Fintype.card ι) := by
          apply List.sum_le_length_nsmul
          intro x hx
          obtain ⟨θ, _, rfl⟩ := List.mem_map.1 hx
          exact nodes_summand_le (wt θ) (a θ) addr d e
      _ = l.length * (2 ^ d + 2 * Fintype.card ι) := by
          rw [List.length_map, smul_eq_mul]
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right hle _

theorem ccsCirc_size_le (m : ℕ) (h : ℝ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) (d e : ℕ) :
    (ccsCirc m h col d e).size ≤ m ^ 6 * (2 ^ d + 4 * m ^ 3 + 1) := by
  unfold ccsCirc
  refine (ccExpr_size_le _ _ _ _ _ _).trans ?_
  have hc : Fintype.card (CIdx m) = 2 * m ^ 3 := by
    simp only [CIdx, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [Finset.length_toList, Finset.card_univ, card_label, hc]
  apply le_of_eq
  ring

end GwExponent.Algebra
