-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShOrdBasic
import GwPaper.ShOrdMeas

/-!
# ShOrdDesign: the order-driven lazy design and its transcript


Definition (no sorry in the definition itself): `ordDesign p hp O hpre : GwQ7.Design T C` with
`pos = opos p O`, fields from `opos_predictable`, `opos_injective`, `measurableSet_opos`.

Statements: `ofill_ozs_agree`, `opos_ozs`, `tr_ord`, `used_ofill_ozs`, `ordDec_tr`, `ordStop_tr`.

## Proof plan (Q13 names in brackets; replace `order p y` by `O.ord (used p y)`)
* `ofill_ozs_agree` [`xfill_zs_agree`]: induction on `k ≤ C`; the step uses
  `getElem?_of_take_eq (hpre x (ofill p O k (ozs p O x)) k ih) (by omega)`, then the `if` splits:
  first branch `zAt` unfolds to `((O.ord (used p x))[k]?).elim 0 x` (`dif_pos`, `k < C`), second
  branch via `mem_take_succ`.
* `opos_ozs` [`lpos_zs`]: `getElem?_of_take_eq (hpre …)` and `opos_spec`.
* `tr_ord` [`tr_lazy`]: `symm; apply GwQ7.Design.fix_unique; intro k`, the goal is
  `((O.ord (used p x))[(k:ℕ)]?).elim 0 x = x (opos p O k (ozs p O x))`; `rw [opos_ozs]; rfl`.
* `used_ofill_ozs` [`used_xfill_zs`]: `out_congr_used`; a used position `t` lies in
  `O.ord (used p x)` (from `O.cover _ t ht` and `List.take_subset`), and
  `(O.ord (used p x)).take C = O.ord (used p x)` (`List.take_of_length_le`, `O.length`), so
  `ofill_ozs_agree p O hpre x C le_rfl` applies.
* `ordDec_tr`, `ordStop_tr` [`lazyDec_tr`, `lazyStop_tr`]: `rw [tr_ord]` and `used_ofill_ozs`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {T : Type} [DecidableEq T] [Fintype T] {C : ℕ}

/-- The lazy algorithm driven by the read order `O`: read `k` is entry `k` of the read order of the
data reconstructed from the first `k` values. -/
def ordDesign (p : Prog T) (hp : MeasProg p) (O : LazyOrd T C) (hpre : OrdPrefix p O) :
    GwQ7.Design T C where
  pos := opos p O
  predictable := opos_predictable p O
  distinct := opos_injective p O hpre
  meas := measurableSet_opos hp O

theorem ofill_ozs_agree (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (x : T → ℝ) :
    ∀ k, k ≤ C → ∀ t ∈ (O.ord (used p x)).take k, ofill p O k (ozs p O x) t = x t := by
  intro k
  induction k with
  | zero => intro _ t ht; simp at ht
  | succ k ih =>
    intro hk t ht
    have ih' := ih (by omega)
    have hord : (O.ord (used p (ofill p O k (ozs p O x))))[k]? = (O.ord (used p x))[k]? :=
      getElem?_of_take_eq (hpre x (ofill p O k (ozs p O x)) k ih') (by omega)
    show (if (O.ord (used p (ofill p O k (ozs p O x))))[k]? = some t then zAt (ozs p O x) k
      else ofill p O k (ozs p O x) t) = x t
    rw [hord]
    split_ifs with h1
    · unfold zAt
      rw [dif_pos (by omega)]
      show ((O.ord (used p x))[k]?).elim 0 x = x t
      rw [h1]; rfl
    · rcases mem_take_succ ht with h2 | h2
      · exact ih' t h2
      · exact absurd h2 h1

theorem opos_ozs (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (x : T → ℝ) (k : Fin C) :
    (O.ord (used p x))[(k : ℕ)]? = some (opos p O k (ozs p O x)) := by
  have hord : (O.ord (used p (ofill p O (k : ℕ) (ozs p O x))))[(k : ℕ)]? =
      (O.ord (used p x))[(k : ℕ)]? :=
    getElem?_of_take_eq (hpre x (ofill p O k (ozs p O x)) k
      (ofill_ozs_agree p O hpre x k k.isLt.le)) (by omega)
  rw [← hord, opos_spec]

theorem tr_ord (p : Prog T) (hp : MeasProg p) (O : LazyOrd T C) (hpre : OrdPrefix p O)
    (x : T → ℝ) : (ordDesign p hp O hpre).tr x = ozs p O x := by
  symm
  apply GwQ7.Design.fix_unique
  intro k
  show ((O.ord (used p x))[(k : ℕ)]?).elim 0 x = x (opos p O k (ozs p O x))
  rw [opos_ozs p O hpre x k]; rfl

theorem used_ofill_ozs (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (x : T → ℝ) :
    used p (ofill p O C (ozs p O x)) = used p x ∧
      out p (ofill p O C (ozs p O x)) [] [] = out p x [] [] := by
  apply out_congr_used
  intro t ht
  apply ofill_ozs_agree p O hpre x C le_rfl
  have hc := O.cover (used p x) t ht
  rw [List.take_of_length_le (le_of_eq (O.length _))]
  exact (List.take_subset _ _ hc)

/-- The order-driven lazy algorithm decides exactly as the program, on every data vector. -/
theorem ordDec_tr (p : Prog T) (hp : MeasProg p) (O : LazyOrd T C) (hpre : OrdPrefix p O)
    (x : T → ℝ) : ordDec p O ((ordDesign p hp O hpre).tr x) = out p x [] [] := by
  rw [tr_ord]; exact (used_ofill_ozs p O hpre x).2

/-- Its stopping time on the transcript of `x` is `O.len (used p x)`. -/
theorem ordStop_tr (p : Prog T) (hp : MeasProg p) (O : LazyOrd T C) (hpre : OrdPrefix p O)
    (x : T → ℝ) : ordStop p O ((ordDesign p hp O hpre).tr x) = O.len (used p x) := by
  rw [tr_ord]; unfold ordStop; rw [(used_ofill_ozs p O hpre x).1]

end GwPaper.Sg
