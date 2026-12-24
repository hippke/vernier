-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShDefs

/-!
# ShOrdMeas: measurability of the order-driven lazy design



Statements: `measSet_ord`, `measurable_ofill`, `measurableSet_opos`.

## Proof plan
* `measSet_ord`: `measSet_used hp (fun l => P (O.ord l))` (Q13, `open GWCeiling.Q13.Prog`).
* `measurable_ofill`: induction on `k` exactly as Q13 `measurable_xfill`: `measurable_pi_iff`;
  the event `{z | (O.ord (used p (ofill k z)))[k]? = some t}` is the preimage under
  `ofill p O k` (measurable by IH) of `measSet_ord hp (fun l => l[k]? = some t)`; `zAt z k` is a
  coordinate or `0` (`by_cases hk : k < C`, `measurable_pi_apply`); conclude with `Measurable.ite`.
* `measurableSet_opos`: as the `meas` field of Q13 `lazyDesign`: the set equals
  `(ofill p O k) ⁻¹' {y | (O.ord (used p y))[(k : ℕ)]? = some t}` (ext; `opos_spec` is NOT available
  here, so prove the set equality directly: `unfold opos`, `List.getElem?_eq_getElem`,
  `Option.some.injEq`), then `measurable_ofill hp k` applied to `measSet_ord`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {T : Type} [DecidableEq T] [Fintype T] {C : ℕ}

theorem measSet_ord {p : Prog T} (hp : MeasProg p) (O : LazyOrd T C) (P : List T → Prop) :
    MeasurableSet {y : T → ℝ | P (O.ord (used p y))} := by
  exact measSet_used hp (fun l => P (O.ord l))

theorem measurable_ofill {p : Prog T} (hp : MeasProg p) (O : LazyOrd T C) :
    ∀ k, Measurable (ofill p O k : (Fin C → ℝ) → T → ℝ) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    rw [measurable_pi_iff]
    intro t
    have hS : MeasurableSet {z : Fin C → ℝ | (O.ord (used p (ofill p O k z)))[k]? = some t} :=
      ih (measSet_ord hp O (fun l => l[k]? = some t))
    have hz : Measurable fun z : Fin C → ℝ => zAt z k := by
      by_cases hk : k < C
      · have e : (fun z : Fin C → ℝ => zAt z k) = fun z => z ⟨k, hk⟩ := by
          funext z; simp [zAt, hk]
        rw [e]; exact measurable_pi_apply _
      · have e : (fun z : Fin C → ℝ => zAt z k) = fun _ => 0 := by
          funext z; simp [zAt, hk]
        rw [e]; exact measurable_const
    show Measurable fun z : Fin C → ℝ =>
      if (O.ord (used p (ofill p O k z)))[k]? = some t then zAt z k else ofill p O k z t
    exact Measurable.ite hS hz ((measurable_pi_apply t).comp ih)

theorem measurableSet_opos {p : Prog T} (hp : MeasProg p) (O : LazyOrd T C) (k : Fin C) (t : T) :
    MeasurableSet {z : Fin C → ℝ | opos p O k z = t} := by
  have key : ∀ z : Fin C → ℝ,
      (O.ord (used p (ofill p O k z)))[(k : ℕ)]? = some (opos p O k z) := by
    intro z
    unfold opos
    simp
  have hset : {z : Fin C → ℝ | opos p O k z = t} =
      (ofill p O k : (Fin C → ℝ) → T → ℝ) ⁻¹'
        {y : T → ℝ | (O.ord (used p y))[(k : ℕ)]? = some t} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h => by rw [← h]; exact key z,
      fun h => Option.some.inj ((key z).symm.trans h)⟩
  rw [hset]
  exact measurable_ofill hp O k (measSet_ord hp O (fun l => l[(k : ℕ)]? = some t))

end GwPaper.Sg
