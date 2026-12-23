-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadSimEval
import GwExponent.Algebra.RereadRunPath
import GwExponent.Algebra.RereadFirstOcc

/-!
# The cache simulation never probes a bit twice (package `RereadSimFresh`)

Source: REREAD.md Thm 3 proof: "So M' probes every bit at most once."

Statements (`σ_t = (M.unroll 0 t M.init).eval x`, `P_t = (M.unroll 0 t M.init).path x`, `R_t = P_t.map Prod.fst`).
* `simTree_reads_fresh`: if `M.GapBounded T w`, `t ≤ T` and `σ_t` is not halted, then the simulation from
  `(t, σ_t.1, Cache.ofList P_t)` with `T - t` steps and any budget reads, on `x`, a duplicate-free list none of whose
  elements is in `R_t`.
* `simTree_reads_nodup`: the whole simulation from `(0, M.init, empty)` reads a duplicate-free list on every input.

Proof plan.
* `simTree_reads_fresh`: induction on `T - t` (downward in `t`), generalising `t` and the budget.
  `T - t = 0`: a leaf, reads `[]`. Otherwise unfold `simTree` once. `query t σ_t.1 = none`: leaf. `some j`:
  by `unroll_eval_succ`, `σ_{t+1} = (step t σ_t.1 (x j), false)` (not halted); by `unroll_path_succ`,
  `P_{t+1} = P_t ++ [(j, x j)]`, so `(Cache.ofList P_t).push (j, x j) = Cache.ofList P_{t+1}`
  (`Cache.push_ofList`).
  - Hit `find j = some v`: `v = x j` (`Cache.find_some`, the entry is an element of `P_t`, `QTree.path_snd`), the
    child is the simulation from `(t+1, σ_{t+1}.1, ofList P_{t+1})`: IH; elements not in `R_{t+1} ⊇ R_t`.
  - Miss, budget `0`: leaf. Miss, budget `b+1`: `QTree.reads_node`; the child for `x j` is as above (IH): its reads
    avoid `R_{t+1} ∋ j`, so `j ∉` child reads and the list `j :: _` is `Nodup` (`List.nodup_cons`). Remains `j ∉ R_t`:
    otherwise, with `R_T = (M.unroll 0 T M.init).reads x` (`R_{t+1}` is a prefix of `R_T`: `unroll_path_prefix`,
    `List.IsPrefix.map`, `R_T[t] = j`), `gap_window` gives `i ∈ [t - w, t)` with `R_T[i] = j`; then slot `t - 1 - i < w`
    of `ofList P_t` is `some (j, x j)` (`Cache.ofList_mem`, `unroll_path_length`, prefix), so `find j ≠ none`
    (`Cache.find_of_mem`): contradiction with the miss.
* `simTree_reads_nodup`: `simTree_reads_fresh` at `t = 0` (`σ_0 = (M.init, false)`, `P_0 = []`,
  `Cache.empty_eq_ofList`, `Nat.sub_zero`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace AMachine

variable {ι St : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- An entry of the cache of a history `P` is an entry of `P` (the cache reads `P` backwards). -/
private theorem ofList_entry_mem {w : ℕ} (P : List (ι × Bool)) (i : Fin w) {e : ι × Bool}
    (h : (Cache.ofList P : Cache ι w) i = some e) : e ∈ P := by
  have h' : P.reverse[(i : ℕ)]? = some e := h
  exact List.mem_reverse.mp (List.mem_of_getElem? h')

/-- Induction for `simTree_reads_fresh`, with the number of steps `n` as the induction variable and the time
`t = T - n` in the hypothesis `t + n = T` (so the induction runs downward in `t`). -/
private theorem fresh_aux (M : AMachine ι St) {T w : ℕ} (hG : M.GapBounded T w) (x : ι → Bool) (n : ℕ) :
    ∀ t B : ℕ, t + n = T → ((M.unroll 0 t M.init).eval x).2 = false →
    ((M.simTree T n B t ((M.unroll 0 t M.init).eval x).1
        (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w)).reads x).Nodup ∧
    ∀ j ∈ (M.simTree T n B t ((M.unroll 0 t M.init).eval x).1
        (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w)).reads x,
      j ∉ (M.unroll 0 t M.init).reads x := by
  induction n with
  | zero =>
    intro t B _ _
    simp [AMachine.simTree, QTree.reads, QTree.path]
  | succ n ih =>
    intro t B ht hnh
    have hlen : ((M.unroll 0 t M.init).path x).length = t := M.unroll_path_length x t hnh
    have hsnd := QTree.path_snd x (M.unroll 0 t M.init)
    cases hq : M.query t ((M.unroll 0 t M.init).eval x).1 with
    | none =>
      simp [AMachine.simTree, hq, QTree.reads, QTree.path]
    | some j =>
      -- the run one step later
      have hev : (M.unroll 0 (t + 1) M.init).eval x =
          (M.step t ((M.unroll 0 t M.init).eval x).1 (x j), false) := by
        rw [M.unroll_eval_succ, hnh, hq]; simp
      have hpa : (M.unroll 0 (t + 1) M.init).path x =
          (M.unroll 0 t M.init).path x ++ [(j, x j)] := by
        rw [M.unroll_path_succ, hnh, hq]; simp
      have hnh' : ((M.unroll 0 (t + 1) M.init).eval x).2 = false := by rw [hev]
      have hlen' : ((M.unroll 0 (t + 1) M.init).path x).length = t + 1 :=
        M.unroll_path_length x (t + 1) hnh'
      have hRpre : (M.unroll 0 t M.init).reads x <+: (M.unroll 0 (t + 1) M.init).reads x := by
        simp only [QTree.reads, hpa, List.map_append]
        exact List.prefix_append _ _
      have hR1 : (M.unroll 0 (t + 1) M.init).reads x = (M.unroll 0 t M.init).reads x ++ [j] := by
        simp only [QTree.reads, hpa, List.map_append, List.map_cons, List.map_nil]
      have hRj : j ∈ (M.unroll 0 (t + 1) M.init).reads x := by
        rw [hR1]
        exact List.mem_append_right _ (List.mem_singleton_self j)
      cases hf : (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w).find j with
      | some v =>
        -- hit: the stored value is the input bit
        have hv : v = x j := by
          obtain ⟨i, hi⟩ := Cache.find_some _ hf
          exact hsnd _ (ofList_entry_mem _ i hi)
        subst hv
        have hgoal : M.simTree T (n + 1) B t ((M.unroll 0 t M.init).eval x).1
              (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w) =
            M.simTree T n B (t + 1) ((M.unroll 0 (t + 1) M.init).eval x).1
              (Cache.ofList ((M.unroll 0 (t + 1) M.init).path x) : Cache ι w) := by
          rw [hev, hpa, ← Cache.push_ofList]
          simp only [AMachine.simTree, hq, hf]
        rw [hgoal]
        obtain ⟨h1, h2⟩ := ih (t + 1) B (by omega) hnh'
        exact ⟨h1, fun j' hj' hcon => h2 j' hj' (hRpre.subset hcon)⟩
      | none =>
        cases B with
        | zero =>
          simp [AMachine.simTree, hq, hf, QTree.reads, QTree.path]
        | succ b =>
          -- miss with a probe: the tree reads `j`, then the child for the bit `x j`
          have hgoal : (M.simTree T (n + 1) (b + 1) t ((M.unroll 0 t M.init).eval x).1
                (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w)).reads x =
              j :: (M.simTree T n b (t + 1) ((M.unroll 0 (t + 1) M.init).eval x).1
                (Cache.ofList ((M.unroll 0 (t + 1) M.init).path x) : Cache ι w)).reads x := by
            simp only [AMachine.simTree, hq, hf]
            rw [hev, hpa, ← Cache.push_ofList]
            cases hxj : x j <;> simp [QTree.reads_node, hxj]
          obtain ⟨h1, h2⟩ := ih (t + 1) b (by omega) hnh'
          -- `j` is not read before time `t`: a re-read would be found in the cache
          have hjR : j ∉ (M.unroll 0 t M.init).reads x := by
            intro h
            have hpreT : (M.unroll 0 (t + 1) M.init).reads x <+: (M.unroll 0 T M.init).reads x := by
              unfold QTree.reads
              exact List.IsPrefix.map Prod.fst (M.unroll_path_prefix x (by omega))
            have hlen_R1 : ((M.unroll 0 (t + 1) M.init).reads x).length = t + 1 := by
              unfold QTree.reads
              rw [List.length_map, hlen']
            have hlen_Rt : ((M.unroll 0 t M.init).reads x).length = t := by
              unfold QTree.reads
              rw [List.length_map, hlen]
            have hTake : (M.unroll 0 t M.init).reads x = ((M.unroll 0 T M.init).reads x).take t := by
              have hp := List.prefix_iff_eq_take.mp (hRpre.trans hpreT)
              rwa [hlen_Rt] at hp
            have htlen : t < ((M.unroll 0 T M.init).reads x).length := by
              have := hpreT.length_le
              omega
            -- the read at time `t` is `j`, and it is the same entry of the full read list
            have hget : ((M.unroll 0 T M.init).reads x)[t]'htlen = j := by
              have hlt1 : t < ((M.unroll 0 (t + 1) M.init).reads x).length := by omega
              rw [← hpreT.getElem hlt1]
              have h2 : ((M.unroll 0 (t + 1) M.init).reads x)[t]? = some j := by
                rw [hR1, List.getElem?_append_right (by omega)]
                simp [hlen_Rt]
              rw [List.getElem?_eq_getElem hlt1] at h2
              exact Option.some.inj h2
            -- gap window: an earlier read of `j` within `w` steps
            have hmem : ((M.unroll 0 T M.init).reads x)[t]'htlen ∈ ((M.unroll 0 T M.init).reads x).take t := by
              rw [hget, ← hTake]
              exact h
            obtain ⟨i, hi1, hi2, hi3⟩ := M.gap_window hG x t htlen hmem
            rw [hget] at hi3
            unfold QTree.reads at hi3
            rw [List.getElem?_map] at hi3
            obtain ⟨e, he, hej⟩ := Option.map_eq_some_iff.mp hi3
            -- the earlier read sits in the path of `x` at position `i < t`
            have hPpre : (M.unroll 0 t M.init).path x <+: (M.unroll 0 T M.init).path x :=
              M.unroll_path_prefix x (by omega)
            have hiT : i < ((M.unroll 0 T M.init).path x).length := by
              have := hPpre.length_le
              omega
            have hiP : i < ((M.unroll 0 t M.init).path x).length := by omega
            have hPe : ((M.unroll 0 t M.init).path x)[i]'hiP = e := by
              have h3 : ((M.unroll 0 T M.init).path x)[i]'hiT = e := by
                rw [List.getElem?_eq_getElem hiT] at he
                exact Option.some.inj he
              rw [← h3]
              exact hPpre.getElem hiP
            have hmem_e : e ∈ (M.unroll 0 t M.init).path x := by
              rw [← hPe]
              exact List.getElem_mem hiP
            have hval : e.2 = x e.1 := hsnd e hmem_e
            have he2 : e = (j, x j) := Prod.ext hej (hval.trans (congrArg x hej))
            have hPi : ((M.unroll 0 t M.init).path x)[i]? = some (j, x j) := by
              rw [List.getElem?_eq_getElem hiP, hPe, he2]
            -- the slot `t - 1 - i < w` of the cache holds `(j, x j)`, so `j` is found: contradiction
            have hk : t - 1 - i < w := by omega
            have hslot : (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w) ⟨t - 1 - i, hk⟩ =
                some (j, x j) := by
              show ((M.unroll 0 t M.init).path x).reverse[t - 1 - i]? = some (j, x j)
              rw [List.getElem?_reverse (by omega)]
              have hidx : ((M.unroll 0 t M.init).path x).length - 1 - (t - 1 - i) = i := by omega
              rw [hidx, hPi]
            obtain ⟨v', hv'⟩ :=
              Cache.find_of_mem (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w) hslot
            rw [hf] at hv'
            simp at hv'
          rw [hgoal]
          have hjc : j ∉ (M.simTree T n b (t + 1) ((M.unroll 0 (t + 1) M.init).eval x).1
              (Cache.ofList ((M.unroll 0 (t + 1) M.init).path x) : Cache ι w)).reads x :=
            fun hm => h2 j hm hRj
          refine ⟨List.nodup_cons.mpr ⟨hjc, h1⟩, ?_⟩
          intro j' hj' hcon
          rcases List.mem_cons.mp hj' with rfl | hj''
          · exact hjR hcon
          · exact h2 j' hj'' (hRpre.subset hcon)

end AMachine

namespace AMachine

variable {ι St : Type*} [DecidableEq ι]

theorem simTree_reads_fresh (M : AMachine ι St) {T w : ℕ} (hG : M.GapBounded T w) (x : ι → Bool) (t B : ℕ)
    (ht : t ≤ T) (hnh : ((M.unroll 0 t M.init).eval x).2 = false) :
    ((M.simTree T (T - t) B t ((M.unroll 0 t M.init).eval x).1
        (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w)).reads x).Nodup ∧
    ∀ j ∈ (M.simTree T (T - t) B t ((M.unroll 0 t M.init).eval x).1
        (Cache.ofList ((M.unroll 0 t M.init).path x) : Cache ι w)).reads x,
      j ∉ (M.unroll 0 t M.init).reads x := by
  exact fresh_aux M hG x (T - t) t B (by omega) hnh

theorem simTree_reads_nodup (M : AMachine ι St) {T w : ℕ} (hG : M.GapBounded T w) (B : ℕ) (x : ι → Bool) :
    ((M.simTree T T B 0 M.init (Cache.empty : Cache ι w)).reads x).Nodup := by
  have hnh0 : ((M.unroll 0 0 M.init).eval x).2 = false := by simp [AMachine.unroll, QTree.eval]
  have e1 : ((M.unroll 0 0 M.init).eval x).1 = M.init := by simp [AMachine.unroll, QTree.eval]
  have hp0 : (M.unroll 0 0 M.init).path x = [] := by simp [AMachine.unroll, QTree.path]
  have key := (fresh_aux M hG x T 0 B (by omega) hnh0).1
  rw [e1, hp0, ← Cache.empty_eq_ofList] at key
  exact key

end AMachine

end GwExponent.Algebra
