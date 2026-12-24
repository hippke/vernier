-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShDefs

/-!
# ShOrdBasic: reconstruction and read positions of the order-driven lazy design


Statements: for a read order `O : LazyOrd T C` and a program `p` with `OrdPrefix p O`:
`opos_spec`, `ofill_succ_agree`, `take_ofill_succ`, `ord_ofill_eq`, `ofill_congr`,
`opos_eq_of_order`, `opos_injective`, `opos_predictable`.

## Proof plan
Every proof is the Q13 proof with `order p y` replaced by `O.ord (used p y)`, `xfill` by `ofill`,
`lpos` by `opos`, and these replacements of the Q13 facts:
* `order_nodup p y`  ↦ `O.nodup (used p y)`;
* `length_order`      ↦ `O.length _`;
* `order_prefix`      ↦ the hypothesis `hpre : OrdPrefix p O` (same shape).
Helper list lemmas are reused from Q13 directly (`open GWCeiling.Q13.Prog`):
`not_mem_take_of_getElem?`, `getElem?_of_take_eq`, `getElem?_inj_of_nodup`.
* `opos_spec`: `unfold opos; exact List.getElem?_eq_getElem _` (or `simp [opos]`).
* `ofill_succ_agree`: Q13 `xfill_succ_agree` (unfold one step with `show`, `rw [if_neg]`,
  contradiction from `not_mem_take_of_getElem? (O.nodup _) heq ht`).
* `take_ofill_succ`: `hpre _ _ k (ofill_succ_agree …)`.
* `ord_ofill_eq`: `Nat.le_induction` as in Q13 `order_xfill_eq`, using `getElem?_of_take_eq`.
* `ofill_congr`: induction on `k` as in Q13 `xfill_congr` (`zAt` agrees for `k < C`).
* `opos_eq_of_order`: `rw [ord_ofill_eq …, opos_spec]`.
* `opos_injective`: Q13 `lpos_injective` with `opos_eq_of_order … C …` and
  `getElem?_inj_of_nodup (O.nodup _)`.
* `opos_predictable`: Q13 `lpos_predictable` (`ofill_congr`, then `opos_spec` twice).
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {T : Type} [DecidableEq T] {C : ℕ}

theorem opos_spec (p : Prog T) (O : LazyOrd T C) (k : Fin C) (z : Fin C → ℝ) :
    (O.ord (used p (ofill p O k z)))[(k : ℕ)]? = some (opos p O k z) := by
  unfold opos
  exact List.getElem?_eq_getElem _

theorem ofill_succ_agree (p : Prog T) (O : LazyOrd T C) (k : ℕ) (z : Fin C → ℝ) :
    ∀ t ∈ (O.ord (used p (ofill p O k z))).take k, ofill p O (k + 1) z t = ofill p O k z t := by
  intro t ht
  show (if (O.ord (used p (ofill p O k z)))[k]? = some t then zAt z k else ofill p O k z t) =
    ofill p O k z t
  rw [if_neg]
  intro heq
  exact not_mem_take_of_getElem? (O.nodup _) heq ht

theorem take_ofill_succ (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (k : ℕ)
    (z : Fin C → ℝ) :
    (O.ord (used p (ofill p O (k + 1) z))).take (k + 1) =
      (O.ord (used p (ofill p O k z))).take (k + 1) := by
  exact hpre _ _ k (ofill_succ_agree p O k z)

theorem ord_ofill_eq (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (z : Fin C → ℝ)
    (j : ℕ) : ∀ k, j ≤ k →
      (O.ord (used p (ofill p O k z)))[j]? = (O.ord (used p (ofill p O j z)))[j]? := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    rw [getElem?_of_take_eq (take_ofill_succ p O hpre k z) (by omega), ih]

theorem ofill_congr (p : Prog T) (O : LazyOrd T C) {z z' : Fin C → ℝ} :
    ∀ k, (∀ j : Fin C, (j : ℕ) < k → z j = z' j) → ofill p O k z = ofill p O k z' := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have ih' := ih (fun j hj => h j (by omega))
    have hz : zAt z k = zAt z' k := by
      unfold zAt
      split_ifs with hk
      · exact h ⟨k, hk⟩ (Nat.lt_succ_self k)
      · rfl
    funext t
    show (if (O.ord (used p (ofill p O k z)))[k]? = some t then zAt z k else ofill p O k z t) =
      (if (O.ord (used p (ofill p O k z')))[k]? = some t then zAt z' k else ofill p O k z' t)
    rw [ih', hz]

theorem opos_eq_of_order (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (z : Fin C → ℝ)
    (j : Fin C) (k : ℕ) (hjk : (j : ℕ) ≤ k) :
    (O.ord (used p (ofill p O k z)))[(j : ℕ)]? = some (opos p O j z) := by
  rw [ord_ofill_eq p O hpre z (j : ℕ) k hjk, opos_spec]

theorem opos_injective (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (z : Fin C → ℝ) :
    Function.Injective fun k => opos p O k z := by
  intro i j hij
  have hij' : opos p O i z = opos p O j z := hij
  have hi := opos_eq_of_order p O hpre z i C i.isLt.le
  have hj := opos_eq_of_order p O hpre z j C j.isLt.le
  rw [hij'] at hi
  exact Fin.ext (getElem?_inj_of_nodup (O.nodup _) hi hj)

theorem opos_predictable (p : Prog T) (O : LazyOrd T C) (k : Fin C) (z z' : Fin C → ℝ)
    (h : ∀ j, j < k → z j = z' j) : opos p O k z = opos p O k z' := by
  have hx : ofill p O (k : ℕ) z = ofill p O (k : ℕ) z' :=
    ofill_congr p O (k : ℕ) (fun j hj => h j (Fin.lt_def.mpr hj))
  have h1 := opos_spec p O k z
  have h2 := opos_spec p O k z'
  rw [hx, h2] at h1
  exact (Option.some.inj h1).symm

end GwPaper.Sg
