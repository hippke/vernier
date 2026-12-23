-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: outcome-driven routers are searches (package `XpRouter`)

Source: `COMPOSE.md` Def. 1.4 (routed bank, fail-assumed list `J0`). Purpose: non-vacuity and scope of
the model `XpSearch`: every deterministic router that chooses the next test from the outcomes seen so far (adaptive,
hierarchical: a pass may trigger follow-up tests) is an `XpSearch` with `failSet` = the fail-assumed list, with the
most permissive alarm rule "some evaluated test passed".

* `xp_routerRun_congr`: two outcome functions that agree on the tests of the run of one of them give the same run.
  Plan: induction on the fuel `n` generalising `bs`; unfold `xpRouterRun`; case on `R bs`; in the `some j` case
  `j` is in the run (head), so `o j = o' j` and the histories `bs ++ [o j]` agree; recurse with the tail.
* `xp_exists_search_of_router`: the `XpSearch` built from a router.
  Plan: `run x := (xpRouterRun R (o x) N []).toFinset` with `o x j = decide (x ∈ pass j)`,
  `failSet := (xpRouterRun R (fun _ => false) N []).toFinset`, `alarm x := ∃ j ∈ run list, x ∈ pass j`.
  `run_of_noPass`: if no test of the fail run passes then `o x` agrees with `fun _ => false` on the fail run
  (`decide_eq_false`), so `xp_routerRun_congr` gives equal lists; `alarm_witness`: `List.mem_toFinset`.
-/

namespace GwExponent.Algebra

open GwExponent

theorem xp_routerRun_congr {ι : Type*} (R : List Bool → Option ι) (o o' : ι → Bool) (n : ℕ)
    (bs : List Bool) (h : ∀ j ∈ xpRouterRun R o' n bs, o j = o' j) :
    xpRouterRun R o n bs = xpRouterRun R o' n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases hR : R bs with
    | none => simp [xpRouterRun, hR]
    | some j =>
      have hj : o j = o' j := h j (by simp [xpRouterRun, hR])
      -- the tail of the o'-run is contained in the o'-run, so `h` applies to it
      have htail : ∀ k ∈ xpRouterRun R o' n (bs ++ [o' j]), k ∈ xpRouterRun R o' (n + 1) bs :=
        fun k hk => by simp only [xpRouterRun, hR, List.mem_cons]; exact Or.inr hk
      simp only [xpRouterRun, hR, hj]
      congr 1
      exact ih (bs ++ [o' j]) (fun k hk => h k (htail k hk))

open Classical in
theorem xp_exists_search_of_router {d : ℕ} {ι : Type*} (pass : ι → Set (Sp d))
    (R : List Bool → Option ι) (N : ℕ) :
    ∃ S : XpSearch d ι, S.pass = pass ∧
      S.failSet = (xpRouterRun R (fun _ => false) N []).toFinset ∧
      (∀ x, S.run x = (xpRouterRun R (fun j => decide (x ∈ pass j)) N []).toFinset) ∧
      ∀ x, (S.alarm x ↔ ∃ j ∈ xpRouterRun R (fun j => decide (x ∈ pass j)) N [], x ∈ pass j) := by
  classical
  -- if no test of the fail run passes, the run of `x` is the fail run (outcomes agree on it)
  have key : ∀ x, (∀ j ∈ xpRouterRun R (fun _ => false) N [], x ∉ pass j) →
      xpRouterRun R (fun j => decide (x ∈ pass j)) N [] = xpRouterRun R (fun _ => false) N [] := by
    intro x hx
    apply xp_routerRun_congr
    intro j hj
    exact decide_eq_false (hx j hj)
  refine ⟨{ pass := pass
            failSet := (xpRouterRun R (fun _ => false) N []).toFinset
            run := fun x => (xpRouterRun R (fun j => decide (x ∈ pass j)) N []).toFinset
            alarm := fun x => ∃ j ∈ xpRouterRun R (fun j => decide (x ∈ pass j)) N [], x ∈ pass j
            run_of_noPass := ?_
            alarm_witness := ?_ }, rfl, rfl, fun x => rfl, fun x => Iff.rfl⟩
  · intro x hx
    show (xpRouterRun R (fun j => decide (x ∈ pass j)) N []).toFinset
        = (xpRouterRun R (fun _ => false) N []).toFinset
    rw [key x (fun j hj => hx j (List.mem_toFinset.mpr hj))]
  · intro x hx
    rcases hx with ⟨j, hj, hxj⟩
    exact ⟨j, List.mem_toFinset.mpr hj, hxj⟩

end GwExponent.Algebra
