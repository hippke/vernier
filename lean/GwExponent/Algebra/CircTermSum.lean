-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircTermSupp

/-!
# Term semantics: the terms sum to the component (package `CircTermSum`)

hamilton Lemma 3.3: every parse tree of a large row set stops at exactly one gate, so the component at a large
row set `I` is the sum over stopping sets `A` of the terms: `p.1 I = ∑_A p.2 I A`.

Proof plan.
1. `sum_stopPart`: if `P p` (the sum identity for `p`) then `∑_A stopPart p I₁ A w = p.1 I₁ w`:
   if `Large j I₁` this is `P p`; otherwise `∑_A (if A = I₁ then p.1 I₁ w else 0) = p.1 I₁ w`
   (`Finset.sum_ite_eq'`, `Finset.mem_univ`).
2. `termI_sum_val`, `termI_sum_run`: `Interp.val_induction` / `run_induction` with
   `P v := ∀ I, Large j I → ∀ w, v.1 I w = ∑ A, v.2 I A w`. Zero: `0 = 0`. Var: for large `I` and `2 ≤ j`,
   `2j < 3|I|` gives `2 ≤ I.card` (`omega`), so `compMap_var_eq_zero` (CircRows) makes the left side `0`;
   the right side is `0`. Const: large `I` is nonempty (`Finset.card_pos`), `compMap_const_eq_zero`.
   Add: `Finset.sum_add_distrib`. Mul: for large `I`, swap `∑_A ∑_{I₁}` (`Finset.sum_comm`); in each branch pull
   the factor not depending on `A` out (`Finset.sum_mul`, `Finset.mul_sum`) and use step 1; both branches give
   `p.1 I₁ w * q.1 (I \ I₁) w`, which is the summand of `rconv`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- A term value satisfies the sum identity at every large row set (the hypothesis of `sum_stopPart`). -/
def SumOK (v : TVal ι j) : Prop := ∀ I, Large j I → ∀ w, v.1 I w = ∑ A, v.2 I A w

theorem sum_stopPart (p : TVal ι j) (hp : ∀ I, Large j I → ∀ w, p.1 I w = ∑ A, p.2 I A w)
    (I1 : Finset (Fin j)) (w : Fin j → ι) : ∑ A, stopPart p I1 A w = p.1 I1 w := by
  unfold stopPart
  by_cases hL : Large j I1
  · simp only [hL, ↓reduceIte]
    exact (hp I1 hL w).symm
  · simp only [hL, ↓reduceIte]
    simp

/-- Summing the two branches of one `tmul` summand over the stopping sets gives the component summand. -/
private theorem sum_split_term (a b : TVal ι j) (ha : SumOK a) (hb : SumOK b) (I I1 : Finset (Fin j))
    (w : Fin j → ι) :
    ∑ A, (if (I \ I1).card ≤ I1.card then stopPart a I1 A w * b.1 (I \ I1) w
      else a.1 I1 w * stopPart b (I \ I1) A w) = a.1 I1 w * b.1 (I \ I1) w := by
  by_cases hc : (I \ I1).card ≤ I1.card
  · simp only [hc, ↓reduceIte]
    rw [← Finset.sum_mul, sum_stopPart a ha I1 w]
  · simp only [hc, ↓reduceIte]
    rw [← Finset.mul_sum, sum_stopPart b hb (I \ I1) w]

/-- The product of two values satisfying the sum identity satisfies it (`tmul`). -/
private theorem tmul_sumOK (a b : TVal ι j) (ha : SumOK a) (hb : SumOK b) : SumOK (tmul a b) := by
  intro I hI w
  show ∑ I1 ∈ I.powerset, a.1 I1 w * b.1 (I \ I1) w
    = ∑ A, (if Large j I then ∑ I1 ∈ I.powerset,
      (if (I \ I1).card ≤ I1.card then stopPart a I1 A w * b.1 (I \ I1) w
        else a.1 I1 w * stopPart b (I \ I1) A w) else 0)
  simp only [hI, ↓reduceIte]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I1 _
  exact (sum_split_term a b ha hb I I1 w).symm

/-- The sum identity holds for every value of the term semantics (`val`, induction on the gates). -/
private theorem termI_sumOK (χ : ι → Fin j) (hj : 2 ≤ j) (gs : List (Gate ι)) (k : ℕ) :
    SumOK ((termI χ).val gs k) := by
  refine Interp.val_induction (termI χ) SumOK ?_ ?_ ?_ ?_ ?_ gs k
  · intro I _ w
    show (0 : ℝ) = ∑ A : Finset (Fin j), (0 : ℝ)
    simp
  · intro i I hI w
    have hI' : 2 * j < 3 * I.card := hI
    have h0 : compMap χ (sqI.var i) I = 0 := compMap_var_eq_zero χ i (by omega)
    show compMap χ (sqI.var i) I w = ∑ A : Finset (Fin j), (0 : ℝ)
    rw [h0]
    simp
  · intro c I hI w
    have hI' : 2 * j < 3 * I.card := hI
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : compMap χ (sqI.const c) I = 0 := compMap_const_eq_zero χ c hne
    show compMap χ (sqI.const c) I w = ∑ A : Finset (Fin j), (0 : ℝ)
    rw [h0]
    simp
  · intro a b ha hb I hI w
    show a.1 I w + b.1 I w = ∑ A, (a.2 I A w + b.2 I A w)
    rw [ha I hI w, hb I hI w, Finset.sum_add_distrib]
  · intro a b ha hb
    exact tmul_sumOK a b ha hb

theorem termI_sum_val (χ : ι → Fin j) (hj : 2 ≤ j) (gs : List (Gate ι)) (k : ℕ) (I : Finset (Fin j))
    (hI : Large j I) (w : Fin j → ι) :
    ((termI χ).val gs k).1 I w = ∑ A, ((termI χ).val gs k).2 I A w := by
  exact termI_sumOK χ hj gs k I hI w

theorem termI_sum_run (χ : ι → Fin j) (hj : 2 ≤ j) (C : Circuit ι) (I : Finset (Fin j))
    (hI : Large j I) (w : Fin j → ι) :
    ((termI χ).run C).1 I w = ∑ A, ((termI χ).run C).2 I A w := by
  refine Interp.run_induction (termI χ) SumOK ?_ ?_ ?_ ?_ ?_ C I hI w
  · intro I _ w
    show (0 : ℝ) = ∑ A : Finset (Fin j), (0 : ℝ)
    simp
  · intro i I hI w
    have hI' : 2 * j < 3 * I.card := hI
    have h0 : compMap χ (sqI.var i) I = 0 := compMap_var_eq_zero χ i (by omega)
    show compMap χ (sqI.var i) I w = ∑ A : Finset (Fin j), (0 : ℝ)
    rw [h0]
    simp
  · intro c I hI w
    have hI' : 2 * j < 3 * I.card := hI
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : compMap χ (sqI.const c) I = 0 := compMap_const_eq_zero χ c hne
    show compMap χ (sqI.const c) I w = ∑ A : Finset (Fin j), (0 : ℝ)
    rw [h0]
    simp
  · intro a b ha hb I hI w
    show a.1 I w + b.1 I w = ∑ A, (a.2 I A w + b.2 I A w)
    rw [ha I hI w, hb I hI w, Finset.sum_add_distrib]
  · intro a b ha hb
    exact tmul_sumOK a b ha hb

end GwExponent.Algebra
