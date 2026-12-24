-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs
import GwPaper.LcSortedIdx

/-!
# Part Lc: every staged search is a positive-activation search (package `LcStaged`)

Statement (`lc_staged_search`): for a `StagedSearch S` (evaluated set `E x`, witness clauses of strictly smaller
stage, alarm witness, exhaustive outside the alarm event) there is a `GwExponent.Search T` with the same bank,
activation events, alarm event and alarm, and with cost `T.cost x = #(S.E x)`: evaluate the gates stage by stage.

Proof plan. Put `le a b := decide (S.stage a ≤ S.stage b)` and `run x := (S.E x).toList.mergeSort le`.
* `run_nodup`: `(List.mergeSort_perm _ le).nodup_iff.2 (Finset.nodup_toList _)`.
* membership: `j ∈ run x ↔ j ∈ S.E x` (`(List.mergeSort_perm _ _).mem_iff`, `Finset.mem_toList`).
* `witness`: for `k < (run x).length` let `i := (run x).get ⟨k, hk⟩` (`List.get_mem` gives `i ∈ S.E x`);
  `S.witness x i` gives a clause `c` of `S.act i` whose members `j` pass, lie in `S.E x` and satisfy
  `S.stage j < S.stage i`; `lc_sorted_index S.stage (run x) hsorted hk (mem) hlt` gives `k' < k` with
  `(run x)[k']? = some j`. Sortedness: `List.pairwise_mergeSort` with transitivity (`decide_eq_true`, `le_trans`) and
  totality (`le_total`, `Bool.or_eq_true`), then `List.Pairwise.imp` with `decide_eq_true_eq`.
* `alarm_witness`: from `S.alarm_witness` and membership. `exhaustive`: from `S.exhaustive` and membership.
* cost: `List.Perm.length_eq (List.mergeSort_perm _ _)`, `Finset.length_toList`.
-/

open GwExponent

namespace GwPaper.Lc

theorem lc_staged_search {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : StagedSearch d ι) :
    ∃ T : Search d ι, T.bank = S.bank ∧ T.act = S.act ∧ T.alarmEv = S.alarmEv ∧
      (∀ x, T.alarm x ↔ S.alarm x) ∧ ∀ x, T.cost x = (S.E x).card := by
  classical
  let le : ι → ι → Bool := fun a b => decide (S.stage a ≤ S.stage b)
  let run : Sp d → List ι := fun x => (S.E x).toList.mergeSort le
  have hperm : ∀ x, (run x).Perm (S.E x).toList := fun x => List.mergeSort_perm _ le
  have hmem : ∀ x j, j ∈ run x ↔ j ∈ S.E x := fun x j => by
    rw [(hperm x).mem_iff, Finset.mem_toList]
  have hsorted : ∀ x, (run x).Pairwise (fun a b => S.stage a ≤ S.stage b) := by
    intro x
    have h := List.pairwise_mergeSort (le := le) (l := (S.E x).toList)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at *
        exact Nat.le_trans hab hbc)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total _ _)
    exact h.imp (fun {a b} hab => by simpa [le] using hab)
  refine ⟨{ bank := S.bank, act := S.act, alarmEv := S.alarmEv, run := run, alarm := S.alarm,
            run_nodup := ?_, witness := ?_, alarm_witness := ?_, exhaustive := ?_ },
    rfl, rfl, rfl, fun x => Iff.rfl, ?_⟩
  · intro x
    exact (hperm x).nodup_iff.2 (Finset.nodup_toList _)
  · intro x k hk
    have hi : (run x).get ⟨k, hk⟩ ∈ S.E x := (hmem x _).1 (List.get_mem _ _)
    obtain ⟨c, hc, hcj⟩ := S.witness x _ hi
    refine ⟨c, hc, fun j hj => ?_⟩
    obtain ⟨hp, hjE, hlt⟩ := hcj j hj
    exact ⟨hp, lc_sorted_index S.stage (run x) (hsorted x) hk ((hmem x j).2 hjE) hlt⟩
  · intro x hx
    obtain ⟨c, hc, hcj⟩ := S.alarm_witness x hx
    exact ⟨c, hc, fun j hj => ⟨(hcj j hj).1, (hmem x j).2 (hcj j hj).2⟩⟩
  · intro x hx i hi
    exact (hmem x i).2 (S.exhaustive x hx i hi)
  · intro x
    show (run x).length = _
    rw [(hperm x).length_eq, Finset.length_toList]

end GwPaper.Lc
