-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircRows

/-!
# Term semantics: components and support of the terms (package `CircTermSupp`)

hamilton Lemma 3.3: the stopping gate of a parse tree of a large row set `I` has a row set `A ⊆ I` with
`|A| ≥ |I|/2 > j/3` ("a product step decreases the row count by at most half") and `|A| ≤ 2j/3`; so `A` is a
balanced cut. Also: the first component of the term semantics is the component semantics.

Proof plan.
1. `termI_fst_val`, `termI_fst_run`: `Interp.val_map` / `run_map` with `I = termI χ`, `J = compI χ`,
   `φ = Prod.fst`; all five side conditions are `rfl` (`tmul p q).1 = rconv p.1 q.1` by definition).
2. `balanced_of_half`: arithmetic. With `I₁ ⊆ I`: `(I \ I₁).card = I.card - I₁.card` (`Finset.card_sdiff`),
   `I₁ᶜ.card = j - I₁.card` (`Finset.card_compl`, `Fintype.card_fin`), `Balanced` unfolds to
   `j ≤ 3 |I₁| ∧ j ≤ 3 |I₁ᶜ|`; `omega` from `2j < 3|I|`, `|I| ≤ 2|I₁|`, `3|I₁| ≤ 2j`.
3. `termI_supp_val`, `termI_supp_run`: `Interp.val_induction` / `run_induction` with
   `P v := ∀ I A, ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → v.2 I A = 0`. Zero/var/const: the term part is `0`.
   Add: both summands vanish. Mul (`tmul`): if `¬ Large j I` the term is `0` by definition; else every summand
   vanishes: in the left branch (`|I \ I₁| ≤ |I₁|`), `stopPart p I₁ A` is `p.2 I₁ A` (zero by `P p` unless
   `A ⊆ I₁ ⊆ I` and balanced) or `[A = I₁] p.1 I₁` with `I₁` not large: then `A = I₁ ⊆ I` is balanced by
   step 2. Right branch symmetric with `I \ I₁` (`|I₁| < |I \ I₁|`, `Finset.sdiff_subset`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The first component of the term semantics is the component semantics (values). -/
theorem termI_fst_val (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) :
    ((termI χ).val gs k).1 = (compI χ).val gs k := by
  exact (Interp.val_map (termI χ) (compI χ) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl gs k).symm

/-- The first component of the term semantics is the component semantics (run). -/
theorem termI_fst_run (χ : ι → Fin j) (C : Circuit ι) :
    ((termI χ).run C).1 = (compI χ).run C := by
  exact (Interp.run_map (termI χ) (compI χ) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl C).symm

/-- Arithmetic: a row set `I1` with `|I| ≤ 2|I1|` and `|I| > 2j/3` and `|I1| ≤ 2j/3` is a balanced cut. -/
theorem balanced_of_half {I I1 : Finset (Fin j)} (hsub : I1 ⊆ I) (hI : Large j I)
    (hhalf : I.card ≤ 2 * I1.card) (hsmall : ¬ Large j I1) : Balanced I1 := by
  have hc : (I1ᶜ).card = j - I1.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  unfold Large at hI hsmall
  unfold Balanced
  simp only [Fintype.card_fin]
  rw [hc]
  constructor <;> omega

/-- Support predicate of a term value: its terms vanish on cuts `A` that are not balanced cuts of a large set
`I` with `A ⊆ I`. -/
abbrev SuppOK {ι : Type*} {j : ℕ} (v : TVal ι j) : Prop :=
  ∀ I A : Finset (Fin j), ¬ (Large j I ∧ A ⊆ I ∧ Balanced A) → v.2 I A = 0

/-- A stopping part at a half-size row set `I2 ⊆ I` vanishes on `A` when `(I, A)` is not a balanced pair. -/
private theorem stopPart_zero_of_half {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} {p : TVal ι j}
    (hp : SuppOK p) {I I2 A : Finset (Fin j)} (w : Fin j → ι) (hsub : I2 ⊆ I) (hI : Large j I)
    (hhalf : I.card ≤ 2 * I2.card) (h : ¬ (Large j I ∧ A ⊆ I ∧ Balanced A)) :
    stopPart p I2 A w = 0 := by
  unfold stopPart
  split_ifs with hL2 hA
  · exact congrFun (hp I2 A (fun hc => h ⟨hI, hc.2.1.trans hsub, hc.2.2⟩)) w
  · rw [hA] at h
    exact (h ⟨hI, hsub, balanced_of_half hsub hI hhalf hL2⟩).elim
  · rfl

/-- The term semantics of a product has its cuts supported on balanced pairs. -/
private theorem suppOK_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} {p q : TVal ι j}
    (hp : SuppOK p) (hq : SuppOK q) : SuppOK (tmul p q) := by
  intro I A h
  funext w
  by_cases hL : Large j I
  · simp only [tmul, hL, ite_true, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro I1 hI1
    have hsub : I1 ⊆ I := Finset.mem_powerset.mp hI1
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    split_ifs with hc
    · rw [stopPart_zero_of_half hp w hsub hL (by omega) h, zero_mul]
    · rw [stopPart_zero_of_half hq w Finset.sdiff_subset hL (by omega) h, mul_zero]
  · simp [tmul, hL]

/-- The term semantics of a sum has its cuts supported on balanced pairs. -/
private theorem suppOK_termI_add {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} (χ : ι → Fin j)
    {a b : TVal ι j} (ha : SuppOK a) (hb : SuppOK b) : SuppOK ((termI χ).add a b) := by
  intro I A h
  funext w
  show a.2 I A w + b.2 I A w = 0
  rw [congrFun (ha I A h) w, congrFun (hb I A h) w]
  simp

/-- Terms of a value of the term semantics vanish off balanced pairs (values of gates). -/
theorem termI_supp_val (χ : ι → Fin j) (gs : List (Gate ι)) (k : ℕ) (I A : Finset (Fin j))
    (h : ¬ (Large j I ∧ A ⊆ I ∧ Balanced A)) : ((termI χ).val gs k).2 I A = 0 := by
  have key : SuppOK ((termI χ).val gs k) :=
    Interp.val_induction (termI χ) SuppOK (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun a b ha hb => suppOK_termI_add χ ha hb)
      (fun _ _ hp hq => suppOK_tmul hp hq) gs k
  exact key I A h

/-- Terms of a value of the term semantics vanish off balanced pairs (run of a circuit). -/
theorem termI_supp_run (χ : ι → Fin j) (C : Circuit ι) (I A : Finset (Fin j))
    (h : ¬ (Large j I ∧ A ⊆ I ∧ Balanced A)) : ((termI χ).run C).2 I A = 0 := by
  have key : SuppOK ((termI χ).run C) :=
    Interp.run_induction (termI χ) SuppOK (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun a b ha hb => suppOK_termI_add χ ha hb)
      (fun _ _ hp hq => suppOK_tmul hp hq) C
  exact key I A h

end GwExponent.Algebra
