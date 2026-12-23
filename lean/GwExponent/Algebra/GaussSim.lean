-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Streaming machines over arbitrary data: the final state is a function of a rectangle transcript (package `GaussSim`)

Source: GE.md Thm 3.3 proof (simulation of the machine as a protocol); the Boolean version is
`GwExponent.Streaming.stream_transcript` (`Streaming/Simulation.lean`) and its state version
`GwExponent.Algebra.stream_transcript_state` (`PipeStreamState.lean`). Here the data type is an arbitrary `α`
(`GMachine`), the transcript is rectangular relative to every revealed set, and every transcript entry is the state
after a pass over some list (used for measurability in `GaussMeas`).

Proof plan. Copy the `Aux` section of `Streaming/Simulation.lean` (`pass_congr`, `pass_append`, `pass_rep`, `segTrace`,
`GoodSegs`, `segTrace_length`, `segTrace_getLast?`, `segTrace_rect`, `switches_cons_cons`, `exists_segs`, `flat_rep`,
`length_rep`) with `Machine`/`Bool` replaced by `GMachine`/`α` (the proofs never use `Bool`), then the proof of
`stream_transcript` with the final map `g t = if h : p * D.length = 0 then M.init else t ⟨p * D.length - 1, _⟩`
(as in `PipeStreamState`). Additional facts:
* `RectRel R blk H` for every `R`: `RectRel` only adds the premise `∀ j ∈ R, x j = y j`, which is not used.
* Entries: `(segTrace M x s D).getD i s₀` is `M.pass ((D.take (i+1)).map Prod.snd).flatten x s` for
  `i < D.length` (induction on `D`, `pass_append`) and `M.init = M.pass [] x M.init` otherwise; take
  `L = ((Dp.take (i+1)).map Prod.snd).flatten` or `[]`.
-/

open Finset GwExponent.Streaming

namespace GwExponent.Algebra

section Aux

variable {ι κ St α : Type*}

/-- Inputs that agree on the indices of a segment give the same state after a pass over it. -/
private lemma gsim_pass_congr (M : GMachine ι α St) (x y : ι → α) :
    ∀ (L : List ι) (s : St), (∀ j ∈ L, x j = y j) → M.pass L x s = M.pass L y s
  | [], _, _ => rfl
  | a :: L, s, h => by
    have ha : x a = y a := h a (by simp)
    have hL : ∀ j ∈ L, x j = y j := fun j hj => h j (by simp [hj])
    show M.pass L x (M.step s a (x a)) = M.pass L y (M.step s a (y a))
    rw [ha]
    exact gsim_pass_congr M x y L _ hL

/-- A pass over a concatenation is the composition of the two passes. -/
private lemma gsim_pass_append (M : GMachine ι α St) (x : ι → α) (L₁ L₂ : List ι) (s : St) :
    M.pass (L₁ ++ L₂) x s = M.pass L₂ x (M.pass L₁ x s) := by
  simp [GMachine.pass, List.foldl_append]

/-- `p` passes over the segment list `L` (replicated) are `p` iterates of one pass. -/
private lemma gsim_pass_rep (M : GMachine ι α St) (x : ι → α) (L : List ι) (p : ℕ) (s : St) :
    M.pass (List.replicate p L).flatten x s = (M.pass L x)^[p] s := by
  induction p generalizing s with
  | zero => simp [GMachine.pass]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, gsim_pass_append, ih, Function.iterate_succ_apply]

/-- States recorded at the end of each tagged segment `(block, indices)` of `D`, from state `s`. -/
def gSegTrace (M : GMachine ι α St) (x : ι → α) : St → List (κ × List ι) → List St
  | _, [] => []
  | s, (_, L) :: D => M.pass L x s :: gSegTrace M x (M.pass L x s) D

/-- Every index of a tagged segment carries the block of its tag. -/
def gGoodSegs (blk : ι → κ) (D : List (κ × List ι)) : Prop :=
  ∀ seg ∈ D, ∀ j ∈ seg.2, blk j = seg.1

/-- The segment trace has one state per segment. -/
private lemma gSegTrace_length (M : GMachine ι α St) (x : ι → α) :
    ∀ (D : List (κ × List ι)) (s : St), (gSegTrace M x s D).length = D.length
  | [], _ => rfl
  | (_, L) :: D, s => by
    simp [gSegTrace, gSegTrace_length M x D]

/-- The last recorded state is the state after the whole segment list. -/
private lemma gSegTrace_getLast? (M : GMachine ι α St) (x : ι → α) :
    ∀ (D : List (κ × List ι)) (s : St), D ≠ [] →
      (gSegTrace M x s D).getLast? = some (M.pass (D.map Prod.snd).flatten x s)
  | [], _, h => absurd rfl h
  | [(c, L)], s, _ => by simp [gSegTrace]
  | (c, L) :: (c', L') :: D, s, _ => by
    have ih := gSegTrace_getLast? M x ((c', L') :: D) (M.pass L x s) (by simp)
    show (M.pass L x s :: gSegTrace M x (M.pass L x s) ((c', L') :: D)).getLast? = _
    rw [List.getLast?_cons, ih]
    simp [gsim_pass_append]

/-- Entries of the segment trace: for `i < D.length`, the `i`-th state is the state after a pass over
the first `i + 1` segments. -/
private lemma gSegTrace_getD (M : GMachine ι α St) (x : ι → α) (d : St) :
    ∀ (D : List (κ × List ι)) (s : St) (i : ℕ), i < D.length →
      (gSegTrace M x s D).getD i d = M.pass ((D.take (i + 1)).map Prod.snd).flatten x s
  | [], _, _, h => by simp at h
  | (c, L) :: D, s, 0, _ => by simp [gSegTrace]
  | (c, L) :: D, s, i + 1, h => by
    have ih := gSegTrace_getD M x d D (M.pass L x s) i
      (by simp only [List.length_cons] at h; omega)
    show (M.pass L x s :: gSegTrace M x (M.pass L x s) D).getD (i + 1) d = _
    rw [List.getD_cons_succ, ih]
    simp only [List.take_succ_cons, List.map_cons, List.flatten_cons]
    rw [gsim_pass_append]

/-- Rectangle property of segment traces: replacing the block-`b` bits of `x` by those of `y`
leaves the trace unchanged when the traces of `x` and `y` agree. -/
private lemma gSegTrace_rect [DecidableEq κ] (M : GMachine ι α St) (blk : ι → κ) (b : κ)
    (x y : ι → α) :
    ∀ (D : List (κ × List ι)) (s : St), gGoodSegs blk D →
      gSegTrace M x s D = gSegTrace M y s D →
      gSegTrace M (fun j => if blk j = b then y j else x j) s D = gSegTrace M x s D
  | [], _, _, _ => rfl
  | (c, L) :: D, s, hD, h => by
    have hG : ∀ j ∈ L, blk j = c := fun j hj => hD (c, L) (by simp) j hj
    have hD' : gGoodSegs blk D := fun seg hs => hD seg (by simp [hs])
    simp only [gSegTrace, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hmix : M.pass L (fun j => if blk j = b then y j else x j) s = M.pass L x s := by
      by_cases hcb : c = b
      · rw [gsim_pass_congr M (fun j => if blk j = b then y j else x j) y L s
          (fun j hj => by simp [hG j hj, hcb]), h1]
      · exact gsim_pass_congr M (fun j => if blk j = b then y j else x j) x L s
          (fun j hj => by simp [hG j hj, hcb])
    rw [← h1] at h2
    rw [hmix]
    exact ⟨rfl, gSegTrace_rect M blk b x y D _ hD' h2⟩

/-- Switching blocks at the head of a word counts one switch exactly when the blocks differ. -/
private lemma gSwitches_cons_cons [DecidableEq κ] (blk : ι → κ) (a b : ι) (t : List ι) :
    switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t) := by
  unfold switches
  by_cases h : blk a = blk b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- Every word is a concatenation of at most `switches + 1` constant-block segments. -/
private lemma gExistsSegs [DecidableEq κ] (blk : ι → κ) :
    ∀ order : List ι, ∃ D : List (κ × List ι), (D.map Prod.snd).flatten = order ∧
      gGoodSegs blk D ∧ (∀ seg ∈ D, seg.2 ≠ []) ∧ D.length ≤ switches blk order + 1
  | [] => ⟨[], rfl, fun _ h => by simp at h, fun _ h => by simp at h, by simp [switches]⟩
  | [a] => ⟨[(blk a, [a])], by simp,
      fun seg hs j hj => by
        simp only [List.mem_singleton] at hs
        subst hs
        simp only [List.mem_singleton] at hj
        simp [hj],
      fun seg hs => by simp only [List.mem_singleton] at hs; subst hs; simp,
      by simp [switches]⟩
  | a :: b :: t => by
    obtain ⟨D, hflat, hgood, hne, hlen⟩ := gExistsSegs blk (b :: t)
    cases D with
    | nil => simp at hflat
    | cons seg D' =>
      obtain ⟨c, L⟩ := seg
      obtain ⟨e, L', rfl⟩ := List.exists_cons_of_ne_nil (hne (c, L) (by simp))
      have hgL : ∀ j ∈ e :: L', blk j = c := hgood (c, e :: L') (by simp)
      have hec : blk e = c := hgL e (by simp)
      have hD'g : gGoodSegs blk D' := fun seg hs => hgood seg (List.mem_cons_of_mem _ hs)
      have hD'ne : ∀ seg ∈ D', seg.2 ≠ [] := fun seg hs => hne seg (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons, List.flatten_cons, List.cons_append] at hflat
      have hbe : e = b := (List.cons.inj hflat).1
      simp only [List.length_cons] at hlen
      rw [← hbe] at hlen
      by_cases hac : blk a = c
      · refine ⟨(c, a :: e :: L') :: D', ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.cons_append]
          rw [hflat]
        · intro seg hs j hj
          rcases List.mem_cons.mp hs with rfl | hs
          · simp only [List.mem_cons] at hj
            rcases hj with rfl | rfl | hj
            · exact hac
            · exact hec
            · exact hgL j (List.mem_cons_of_mem _ hj)
          · exact hD'g seg hs j hj
        · intro seg hs
          rcases List.mem_cons.mp hs with rfl | hs
          · simp
          · exact hD'ne seg hs
        · rw [← hbe, gSwitches_cons_cons, if_pos (show blk a = blk e from hac.trans hec.symm)]
          simp only [List.length_cons] at hlen ⊢
          omega
      · refine ⟨(blk a, [a]) :: (c, e :: L') :: D', ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
          rw [hflat]
        · intro seg hs j hj
          rcases List.mem_cons.mp hs with rfl | hs
          · simp only [List.mem_singleton] at hj
            simp [hj]
          · rcases List.mem_cons.mp hs with rfl | hs
            · exact hgL j hj
            · exact hD'g seg hs j hj
        · intro seg hs
          rcases List.mem_cons.mp hs with rfl | hs
          · simp
          · rcases List.mem_cons.mp hs with rfl | hs
            · simp
            · exact hD'ne seg hs
        · rw [← hbe, gSwitches_cons_cons, if_neg (by rw [hec]; exact hac)]
          simp only [List.length_cons] at hlen ⊢
          omega

/-- Flattening `p` copies of a segment list gives `p` copies of the word. -/
private lemma gFlat_rep (D : List (κ × List ι)) (order : List ι)
    (h : (D.map Prod.snd).flatten = order) (p : ℕ) :
    ((List.replicate p D).flatten.map Prod.snd).flatten = (List.replicate p order).flatten := by
  induction p with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.flatten_append,
      ih, h]

/-- The segment list of `p` passes has length `p` times the number of segments. -/
private lemma gLength_rep (D : List (κ × List ι)) (p : ℕ) :
    ((List.replicate p D).flatten).length = p * D.length := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    ring

end Aux

/-- **Streaming machines over arbitrary data: the final state is a function of a rectangle transcript.**
Source: GE.md Thm 3.3 proof; see the header. -/
theorem gstream_transcript {ι κ St α : Type*} [DecidableEq κ] (M : GMachine ι α St) (order : List ι)
    (blk : ι → κ) (p : ℕ) :
    ∃ H : (ι → α) → (Fin (p * (switches blk order + 1)) → St),
      (∀ R : Finset ι, RectRel R blk H) ∧
      (∀ i, ∃ L : List ι, ∀ x, H x i = M.pass L x M.init) ∧
      ∃ g : (Fin (p * (switches blk order + 1)) → St) → St, ∀ x, M.run order p x = g (H x) := by
  obtain ⟨D, hflat, hgood, -, hlen⟩ := gExistsSegs blk order
  have hle : p * D.length ≤ p * (switches blk order + 1) := Nat.mul_le_mul_left p hlen
  obtain ⟨Dp, hDp⟩ : ∃ Dp : List (κ × List ι), Dp = (List.replicate p D).flatten := ⟨_, rfl⟩
  have hGood : gGoodSegs blk Dp := by
    intro seg hs j hj
    rw [hDp] at hs
    obtain ⟨L, hL, hseg⟩ := List.mem_flatten.mp hs
    rw [List.eq_of_mem_replicate hL] at hseg
    exact hgood seg hseg j hj
  have hlenP : ∀ x : ι → α, (gSegTrace M x M.init Dp).length = p * D.length := by
    intro x
    rw [gSegTrace_length, hDp, gLength_rep]
  have hflatP : (Dp.map Prod.snd).flatten = (List.replicate p order).flatten := by
    rw [hDp]
    exact gFlat_rep D order hflat p
  refine ⟨fun x i => (gSegTrace M x M.init Dp).getD i M.init, ?_, ?_, ?_⟩
  · intro R x y b _ hxy
    have hlist : gSegTrace M x M.init Dp = gSegTrace M y M.init Dp := by
      refine List.ext_getElem ?_ ?_
      · rw [hlenP, hlenP]
      · intro i h1 h2
        have hi : i < p * (switches blk order + 1) := by
          rw [hlenP] at h1
          exact lt_of_lt_of_le h1 hle
        have h3 := congrFun hxy ⟨i, hi⟩
        simpa [List.getD_eq_getElem?_getD, h1, h2] using h3
    funext i
    show (gSegTrace M _ M.init Dp).getD i M.init = (gSegTrace M x M.init Dp).getD i M.init
    rw [gSegTrace_rect M blk b x y Dp M.init hGood hlist]
  · intro i
    by_cases hi : i.val < Dp.length
    · refine ⟨((Dp.take (i.val + 1)).map Prod.snd).flatten, fun x => ?_⟩
      exact gSegTrace_getD M x M.init Dp M.init i.val hi
    · refine ⟨[], fun x => ?_⟩
      have hlen' : (gSegTrace M x M.init Dp).length ≤ i.val := by
        rw [gSegTrace_length]
        omega
      exact (List.getD_eq_default _ _ hlen').trans rfl
  · refine ⟨fun t => if h : p * D.length = 0 then M.init else
        t ⟨p * D.length - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h) one_pos)
          hle⟩, fun x => ?_⟩
    dsimp only
    by_cases h0 : p * D.length = 0
    · rw [dif_pos h0]
      rcases Nat.mul_eq_zero.mp h0 with hp | hD
      · subst hp
        simp [GMachine.run]
      · have hDnil : D = [] := List.eq_nil_of_length_eq_zero hD
        subst hDnil
        have hord : order = [] := by
          rw [← hflat]
          rfl
        subst hord
        have hrun : M.run [] p x = M.init := by
          unfold GMachine.run
          exact Function.iterate_fixed (by simp [GMachine.pass]) p
        rw [hrun]
    · rw [dif_neg h0]
      show M.run order p x = (gSegTrace M x M.init Dp).getD (p * D.length - 1) M.init
      have hne : Dp ≠ [] := by
        intro h
        have h' := congrArg List.length h
        rw [hDp, gLength_rep] at h'
        exact h0 (by simpa using h')
      have hget := gSegTrace_getLast? M x Dp M.init hne
      rw [List.getLast?_eq_getElem?, hlenP x] at hget
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some, hflatP, gsim_pass_rep]
      rfl

end GwExponent.Algebra
