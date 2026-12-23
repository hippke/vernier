-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadDefs

/-!
# An oblivious program is a rectangle transcript (package `RereadOTrace`)

Source: PIPE2.md Thm 2.1 proof ("simulate the run as a protocol over P: the owner of the block containing the current
coordinate runs the machine; at each change of block the owner writes the full state on the board"), REREAD.md Thm 2
(epochs of an oblivious machine). Time-indexed version of `Streaming.stream_transcript`.

Statement (`omachine_transcript`): for every oblivious program `O` and block map `blk`, there is a transcript
`H : (ι → Bool) → (Fin (switches blk O.reads + 2) → St)` with `RectTranscript blk H` and a map `g` with
`O.accept (O.run x) = g (H x)` for all `x`.

Proof plan. Define (locally) the segment trace
`tr x : St → Option κ → List (Option ι × (St → Bool → St)) → List St` by
  `tr x s cur [] = [s]`,
  `tr x s cur ((none, f) :: P) = tr x (f s false) cur P`,
  `tr x s cur ((some j, f) :: P) = if cur = some (blk j) then tr x (f s (x j)) cur P
                                    else s :: tr x (f s (x j)) (some (blk j)) P`
(the state is recorded at the start of every block segment, and the final state at the end).
1. Length: `(tr x s cur P).length ≤ switches blk (P.filterMap Prod.fst) + 2` for `cur = none`; prove the
   general form `≤ (if cur = some (blk first read) then 0 else 1) + switches + 1` by induction on `P`, using the
   recursion of `switches` on `a :: b :: t` (as in `Streaming/Simulation.lean`, private `switches_cons_cons`).
2. Last element: `(tr x s cur P).getLast? = some (runFrom x P s)` (induction on `P`).
3. Rectangle property. Invariant (induction on `P`, generalising `sx sy sm cur`): if `tr x sx cur P = tr y sy cur P`,
   and `(cur = some b → sm = sy)` and `(cur ≠ some b → sm = sx)`, then `tr z sm cur P = tr x sx cur P` where
   `z = fun j => if blk j = b then y j else x j`. Cases: `none` instruction: all three advance with `f · false`,
   invariant preserved. `some j` with `cur = some (blk j)`: if `blk j = b` then `z j = y j` and `sm = sy` advance
   together; else `z j = x j`, `sm = sx`. `some j` with a new block: the heads of the two traces are `sx` and `sy`,
   so `sx = sy` (from `List.cons.inj`), hence `sm = sx = sy` whatever `cur` is; then continue with
   `cur := some (blk j)`. Base `[]`: `[sx] = [sy]` gives `sm = sx`.
   Start with `sx = sy = sm = O.init`, `cur = none`.
4. `H x i := (tr x O.init none O.prog).getD i O.init`; `RectTranscript`: from `H x = H y` get equality of the
   traces (same length bound + `List.ext_getElem`; pad entries agree), apply 3, conclude by `funext`.
   `g t := O.accept (t ⟨len x - 1, _⟩)` does not work because the length may depend on `x`. Instead record the
   final state in a fixed slot: use `H x i := if i = last then runFrom x O.prog O.init else (tr ...).getD i O.init`
   with `last = switches + 1`; the rectangle property of the last slot follows from 2 and 3 (the final state of
   `z` equals the final state of `x`). Then `g t := O.accept (t last)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Cost of the first read of `R` when the current block is `cur`: `1` if `R` is nonempty and its first
address lies outside `cur`, `0` otherwise. -/
private def otStart {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (cur : Option κ) : List ι → ℕ
  | [] => 0
  | b :: _ => if cur = some (blk b) then 0 else 1

/-- The segment trace of a program on input `x`: the state at the start of every block segment, then the
final state. `cur` is the block of the last read (`none` before the first read). -/
private def otTrace {ι κ St : Type*} [DecidableEq κ] (blk : ι → κ) (x : ι → Bool) :
    St → Option κ → List (Option ι × (St → Bool → St)) → List St
  | s, _, [] => [s]
  | s, cur, (none, f) :: P => otTrace blk x (f s false) cur P
  | s, cur, (some j, f) :: P =>
      if cur = some (blk j) then otTrace blk x (f s (x j)) cur P
      else s :: otTrace blk x (f s (x j)) (some (blk j)) P

/-- Two-element recursion of `switches` (as `switches_cons_cons` in `Streaming/Simulation.lean`). -/
private lemma ot_switches_cons_cons {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (a b : ι) (t : List ι) :
    switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t) := by
  unfold switches
  by_cases h : blk a = blk b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- Switches of a list with the block-start cost of its first read in front. -/
private lemma ot_switches_cons {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (j : ι) (R : List ι) :
    switches blk (j :: R) = otStart blk (some (blk j)) R + switches blk R := by
  cases R with
  | nil => simp [switches, otStart]
  | cons b R' =>
    rw [ot_switches_cons_cons]
    simp [otStart]

/-- `otStart` is at most one. -/
private lemma ot_start_le_one {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (cur : Option κ) (R : List ι) :
    otStart blk cur R ≤ 1 := by
  cases R with
  | nil => simp [otStart]
  | cons b R' =>
    by_cases h : cur = some (blk b)
    · simp [otStart, h]
    · simp [otStart, h]

/-- `otStart` of a read in the current block costs nothing. -/
private lemma ot_start_cons_eq {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (cur : Option κ) (j : ι)
    (R : List ι) (hc : cur = some (blk j)) : otStart blk cur (j :: R) = 0 := by
  simp [otStart, hc]

/-- `otStart` of a read outside the current block costs one. -/
private lemma ot_start_cons_ne {ι κ : Type*} [DecidableEq κ] (blk : ι → κ) (cur : Option κ) (j : ι)
    (R : List ι) (hc : cur ≠ some (blk j)) : otStart blk cur (j :: R) = 1 := by
  simp [otStart, hc]

/-- The trace length does not depend on the state or on the input. -/
private lemma ot_length_indep {ι κ St : Type*} [DecidableEq κ] (blk : ι → κ) (x y : ι → Bool) :
    ∀ (P : List (Option ι × (St → Bool → St))) (s s' : St) (cur : Option κ),
      (otTrace blk x s cur P).length = (otTrace blk y s' cur P).length := by
  intro P
  induction P with
  | nil => intro s s' cur; simp [otTrace]
  | cons a P ih =>
    intro s s' cur
    obtain ⟨j, f⟩ := a
    cases j with
    | none => simp only [otTrace]; exact ih _ _ _
    | some j =>
      by_cases hc : cur = some (blk j)
      · simp only [otTrace, ite_eq_left hc]; exact ih _ _ _
      · simp only [otTrace, ite_eq_right hc, List.length_cons]; rw [ih _ _ _]

/-- Length bound: one entry per block start among the reads, plus the final state. -/
private lemma ot_length_le {ι κ St : Type*} [DecidableEq κ] (blk : ι → κ) (x : ι → Bool) :
    ∀ (P : List (Option ι × (St → Bool → St))) (s : St) (cur : Option κ),
      (otTrace blk x s cur P).length ≤
        otStart blk cur (P.filterMap Prod.fst) + switches blk (P.filterMap Prod.fst) + 1 := by
  intro P
  induction P with
  | nil => intro s cur; simp [otTrace, otStart, switches]
  | cons a P ih =>
    intro s cur
    obtain ⟨j, f⟩ := a
    cases j with
    | none =>
      simp only [otTrace, List.filterMap_cons]
      exact ih _ _
    | some j =>
      simp only [List.filterMap_cons]
      rw [ot_switches_cons]
      by_cases hc : cur = some (blk j)
      · simp only [otTrace, ite_eq_left hc]
        rw [ot_start_cons_eq blk cur j _ hc]
        have := ih (f s (x j)) cur
        have e : otStart blk cur (P.filterMap Prod.fst) = otStart blk (some (blk j)) (P.filterMap Prod.fst) := by
          rw [hc]
        omega
      · simp only [otTrace, ite_eq_right hc, List.length_cons]
        rw [ot_start_cons_ne blk cur j _ hc]
        have := ih (f s (x j)) (some (blk j))
        omega

/-- The last entry of the trace is the final state. -/
private lemma ot_getLast {ι κ St : Type*} [DecidableEq κ] (blk : ι → κ) (x : ι → Bool) :
    ∀ (P : List (Option ι × (St → Bool → St))) (s : St) (cur : Option κ),
      (otTrace blk x s cur P).getLast? = some (OMachine.runFrom x P s) := by
  intro P
  induction P with
  | nil => intro s cur; simp [otTrace, OMachine.runFrom]
  | cons a P ih =>
    intro s cur
    obtain ⟨j, f⟩ := a
    cases j with
    | none => simp only [otTrace, OMachine.runFrom]; exact ih _ _
    | some j =>
      by_cases hc : cur = some (blk j)
      · simp only [otTrace, ite_eq_left hc, OMachine.runFrom]; exact ih _ _
      · simp only [otTrace, ite_eq_right hc, OMachine.runFrom]
        rw [List.getLast?_cons, ih]
        simp [OMachine.bitAt]

/-- Invariant of the rectangle property: equal traces of `x` and `y` from `sx`, `sy` stay equal, and the
trace of the mixed input `z` (`y` on block `b`, `x` elsewhere) from `sm` is the trace of `x`. -/
private lemma ot_rect {ι κ St : Type*} [DecidableEq κ] (blk : ι → κ) (b : κ) (x y : ι → Bool) :
    ∀ (P : List (Option ι × (St → Bool → St))) (sx sy sm : St) (cur : Option κ),
      otTrace blk x sx cur P = otTrace blk y sy cur P →
      (cur = some b → sm = sy) → (cur ≠ some b → sm = sx) →
      otTrace blk (fun j => if blk j = b then y j else x j) sm cur P = otTrace blk x sx cur P := by
  intro P
  induction P with
  | nil =>
    intro sx sy sm cur h h1 h2
    have hxy : sx = sy := by simpa [otTrace] using h
    by_cases hc : cur = some b
    · have hm := h1 hc
      simp [otTrace, hm, hxy]
    · have hm := h2 hc
      simp [otTrace, hm]
  | cons a P ih =>
    intro sx sy sm cur h h1 h2
    obtain ⟨j, f⟩ := a
    cases j with
    | none =>
      simp only [otTrace] at h ⊢
      exact ih _ _ _ _ h (fun hc => by rw [h1 hc]) (fun hc => by rw [h2 hc])
    | some j =>
      by_cases hc : cur = some (blk j)
      · simp only [otTrace, ite_eq_left hc] at h ⊢
        by_cases hbj : blk j = b
        · have hcb : cur = some b := by rw [hc, hbj]
          simp only [ite_eq_left hbj]
          exact ih _ _ _ _ h (fun _ => by rw [h1 hcb]) (fun hne => absurd hcb hne)
        · have hne : cur ≠ some b := fun h' => hbj (Option.some.inj (hc.symm.trans h'))
          have hsm : sm = sx := h2 hne
          simp only [ite_eq_right hbj]
          exact ih _ _ _ _ h (fun h' => absurd h' hne) (fun _ => by rw [hsm])
      · simp only [otTrace, ite_eq_right hc, List.cons.injEq] at h ⊢
        obtain ⟨hxy, ht⟩ := h
        have hsm : sm = sx := by
          by_cases hcb : cur = some b
          · rw [h1 hcb, hxy]
          · exact h2 hcb
        rw [hsm]
        refine ⟨rfl, ?_⟩
        by_cases hbj : blk j = b
        · simp only [ite_eq_left hbj]
          exact ih _ _ _ _ ht (fun _ => by rw [hxy]) (fun hne => absurd (congrArg some hbj) hne)
        · simp only [ite_eq_right hbj]
          exact ih _ _ _ _ ht (fun h' => absurd (Option.some.inj h') hbj) (fun _ => rfl)

theorem omachine_transcript {ι κ St : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq St]
    (O : OMachine ι St) (blk : ι → κ) :
    ∃ H : (ι → Bool) → (Fin (switches blk O.reads + 2) → St), RectTranscript blk H ∧
      ∃ g : (Fin (switches blk O.reads + 2) → St) → Bool, ∀ x, O.accept (O.run x) = g (H x) := by
  have hR : O.reads = O.prog.filterMap Prod.fst := rfl
  refine ⟨fun x i => if (i : ℕ) = switches blk O.reads + 1 then OMachine.runFrom x O.prog O.init
      else (otTrace blk x O.init none O.prog).getD i O.init, ?_,
    fun t => O.accept (t ⟨switches blk O.reads + 1, by omega⟩), ?_⟩
  · intro x y b hxy
    -- equal transcripts give equal final states and equal entries before the last slot
    have hrun : OMachine.runFrom x O.prog O.init = OMachine.runFrom y O.prog O.init := by
      have h := congrFun hxy ⟨switches blk O.reads + 1, by omega⟩
      simpa using h
    have hlen := ot_length_indep blk x y O.prog O.init O.init none
    have hLb := ot_length_le blk x O.prog O.init none
    have hle1 := ot_start_le_one blk (none : Option κ) (O.prog.filterMap Prod.fst)
    have hL2 : (otTrace blk x O.init none O.prog).length ≤ switches blk O.reads + 2 := by
      rw [hR]; omega
    have hlist : otTrace blk x O.init none O.prog = otTrace blk y O.init none O.prog := by
      apply List.ext_getElem hlen
      intro i h1 h2
      by_cases hi : i + 1 = (otTrace blk x O.init none O.prog).length
      · have hx : (otTrace blk x O.init none O.prog)[i]? = some (OMachine.runFrom x O.prog O.init) := by
          rw [← ot_getLast blk x O.prog O.init none, List.getLast?_eq_getElem?]
          congr 1; omega
        have hy : (otTrace blk y O.init none O.prog)[i]? = some (OMachine.runFrom y O.prog O.init) := by
          rw [← ot_getLast blk y O.prog O.init none, List.getLast?_eq_getElem?]
          congr 1; omega
        have e : (otTrace blk x O.init none O.prog)[i]? = (otTrace blk y O.init none O.prog)[i]? := by
          rw [hx, hy, hrun]
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
        exact Option.some.inj e
      · have hne : i ≠ switches blk O.reads + 1 := by omega
        have hg := congrFun hxy ⟨i, by omega⟩
        simp only [hne, ite_false] at hg
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hg
        exact hg
    have hz := ot_rect blk b x y O.prog O.init O.init O.init none hlist
      (fun h => by simp at h) (fun _ => rfl)
    funext i
    dsimp only
    by_cases hi : (i : ℕ) = switches blk O.reads + 1
    · simp only [hi, ite_true]
      have hzl := ot_getLast blk (fun j => if blk j = b then y j else x j) O.prog O.init none
      rw [hz, ot_getLast] at hzl
      exact (Option.some.inj hzl).symm
    · simp only [hi, ite_false]
      rw [hz]
  · intro x
    simp [OMachine.run]

end GwExponent.Algebra
