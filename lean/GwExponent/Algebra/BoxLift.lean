-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Box count for `j`-tuples from the box count for 8-tuples (package `BoxLift`)

`BoxCount v M 8 B` ⇒ `BoxCount v M j (|L|^{j-8} B)` for `j ≥ 8`: fix the last `j - 8` times; their contribution
shifts the box by an arbitrary vector (mod 1), and the torus box count for 8-tuples holds for every shift.

Source: LOWER.md Lemma 1.4, proof ("Fix j - 8 times ... at most C n^(j-2) j-tuples per box").
Note: this is where the 8-tuple count must be a **torus** count for arbitrary shifts `z` (the shifted box can
wrap around); `BoxCount` is stated that way.

Proof plan.
1. Write `j = 8 + k` (`Nat.exists_eq_add_of_le`), reindex `Fin (8 + k) → L` as `(Fin 8 → L) × (Fin k → L)`
   (`Fin.appendEquiv` or `finSumFinEquiv` + `Equiv.sumArrowEquivProdArrow`), and the sign pattern likewise.
2. `tupleVec v e (append l₁ l₂) = tupleVec v e₁ l₁ + tupleVec v e₂ l₂` (`Fin.sum_univ_add`).
3. The filtered set is the disjoint union over `l₂` of `{l₁ : fract(tupleVec v e₁ l₁ - (z - tupleVec v e₂ l₂)) < 1/M}`
   (`Finset.card_eq_sum_card_fiberwise` / `Finset.card_filter` + `Fintype.sum_prod_type`); each fibre `≤ B`;
   there are `|L|^k` of them (`Fintype.card_fun`).
-/

open Finset

namespace GwExponent.Algebra

/-- Splitting off the first entry of a tuple: the count of an `(n+1)`-tuple filter is the sum over the first
entry `a` of the counts of the `n`-tuple filters of `cons a l'`. -/
private lemma card_filter_cons_sum {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}
    (P : (Fin (n + 1) → L) → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) =
      ∑ a : L, ((univ.filter (fun l : Fin n → L => P (Fin.cons a l))).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, ← (Fin.consEquiv (fun _ : Fin (n + 1) => L)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : P (Fin.cons a l) <;> simp [Fin.consEquiv_apply, h]

/-- Splitting off the first entry of a tuple in the phase vector: `tupleVec` of `cons a l'` is the
first term `e₀ v(a)` plus the `tupleVec` of the tail. -/
private lemma tupleVec_cons {L : Type*} {n : ℕ} (v : L → Fin 3 → ℝ) (e : Fin (n + 1) → Bool) (a : L)
    (l : Fin n → L) (d : Fin 3) :
    tupleVec v e (Fin.cons a l) d = esgn (e 0) * v a d + tupleVec v (fun t => e t.succ) l d := by
  simp only [tupleVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- One more letter costs a factor `|L|`: a `BoxCount` for `n`-tuples gives one for `(n+1)`-tuples.
Fix the first letter `a`; it shifts the box by `-e₀ v(a)`, and the `n`-tuple bound applies to every shift. -/
private lemma boxCount_succ {L : Type*} [Fintype L] [DecidableEq L] (v : L → Fin 3 → ℝ) (M : Fin 3 → ℕ)
    {n : ℕ} {B : ℝ} (h : BoxCount v M n B) : BoxCount v M (n + 1) (Fintype.card L * B) := by
  intro e z
  rw [card_filter_cons_sum]
  calc ∑ a : L, ((univ.filter (fun l : Fin n → L => ∀ d, Int.fract
            (tupleVec v e (Fin.cons a l) d - z d) < 1 / (M d : ℝ))).card : ℝ)
      ≤ ∑ _a : L, B := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine le_of_eq_of_le ?_ (h (fun t => e t.succ) (fun d => z d - esgn (e 0) * v a d))
        congr 1
        apply congrArg
        apply Finset.filter_congr
        intro l _
        have hX : ∀ d, esgn (e 0) * v a d + tupleVec v (fun t => e t.succ) l d - z d
            = tupleVec v (fun t => e t.succ) l d - (z d - esgn (e 0) * v a d) := fun d => by ring
        simp only [tupleVec_cons, hX]
    _ = Fintype.card L * B := by simp [Finset.sum_const, nsmul_eq_mul]

theorem boxCount_lift {L : Type*} [Fintype L] [DecidableEq L] (v : L → Fin 3 → ℝ) (M : Fin 3 → ℕ)
    {B : ℝ} (h8 : BoxCount v M 8 B) (j : ℕ) (hj : 8 ≤ j) :
    BoxCount v M j ((Fintype.card L : ℝ) ^ (j - 8) * B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have key : ∀ k : ℕ, BoxCount v M (8 + k) ((Fintype.card L : ℝ) ^ k * B) := by
    intro k
    induction k with
    | zero => simpa using h8
    | succ k ih =>
      have hs := boxCount_succ v M ih
      rw [show 8 + (k + 1) = 8 + k + 1 by omega]
      have hB : (Fintype.card L : ℝ) ^ (k + 1) * B = Fintype.card L * ((Fintype.card L : ℝ) ^ k * B) := by
        ring
      rw [hB]
      exact hs
  rw [Nat.add_sub_cancel_left]
  exact key k

end GwExponent.Algebra
