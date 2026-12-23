-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchDefs
import GwExponent.Streaming.Simulation

/-!
# One streaming pass from a given start state is a rectangle transcript with its end state (package `NuSketchPass`)

Source: TL.md Cor 2.3 proof step 3 ("for an (A) pass, the owner of the current chunk runs the machine and writes the
state at each change of chunk"); the same segment argument as `Streaming.stream_transcript`, but for one pass with an
arbitrary start state and with the end *state* (not only a decision) as a function of the transcript.

Statements.
* `nus_pass_transcript`: `∃ H : (ι → Bool) → (Fin (switches blk L + 1) → St)`, rectangular, and `g` with
  `L.foldl (step · · (x ·)) σ = g (H x)`.
* `nus_switches_reverse`: `switches blk L.reverse = switches blk L`.

Proof plan.
* `nus_pass_transcript`: copy the segment machinery of `Streaming/Simulation.lean` (its helper lemmas are private):
  cut `L` into maximal constant-block segments (`exists_segs`-type lemma: a list `D` of tagged segments with
  `(D.map snd).flatten = L`, `GoodSegs blk D`, `D.length ≤ switches blk L + 1`; induction on `L` with
  `switches_cons_cons`-type recursion), record `segTrace` (public definition in Simulation) from `σ` for the machine
  `⟨σ, step, fun _ => true⟩`, padded with `σ` (`List.getD`). Rectangularity: `segTrace_rect`-type argument (each
  segment's state transition reads only its block). End state: the last entry (or `σ` if `L = []`), by
  `pass_append`/`segTrace_getLast?`-type lemmas. About 150-200 lines, mostly copied.
* `nus_switches_reverse`: unfold `switches`; `List.zip` of the reverse pairs the same neighbours in reverse order;
  induction on `L` (`List.reverse_cons`, a helper `switches_append_singleton`), or via
  `List.length_filter` and a bijection of adjacent pairs `(a, b) ↦ (b, a)` (`ne_comm`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ St : Type*} [DecidableEq κ]

/-! ### Segment machinery (copied from `GwExponent.Streaming.Simulation`, whose helper lemmas are private) -/

/-- Inputs that agree on the indices of a segment give the same state after one pass over it. -/
private lemma nusPass_congr (M : Machine ι St) (x y : ι → Bool) :
    ∀ (L : List ι) (s : St), (∀ j ∈ L, x j = y j) → M.pass L x s = M.pass L y s
  | [], _, _ => rfl
  | a :: L, s, h => by
    have ha : x a = y a := h a (by simp)
    have hL : ∀ j ∈ L, x j = y j := fun j hj => h j (by simp [hj])
    show M.pass L x (M.step s a (x a)) = M.pass L y (M.step s a (y a))
    rw [ha]
    exact nusPass_congr M x y L _ hL

/-- A pass over a concatenation is the composition of the two passes. -/
private lemma nusPass_append (M : Machine ι St) (x : ι → Bool) (L₁ L₂ : List ι) (s : St) :
    M.pass (L₁ ++ L₂) x s = M.pass L₂ x (M.pass L₁ x s) := by
  simp [Machine.pass, List.foldl_append]

/-- The segment trace has one state per segment. -/
private lemma nusTrace_length (M : Machine ι St) (x : ι → Bool) :
    ∀ (D : List (κ × List ι)) (s : St), (segTrace M x s D).length = D.length
  | [], _ => rfl
  | (_, L) :: D, s => by
    simp [segTrace, nusTrace_length M x D]

/-- The last recorded state is the state after the whole segment list. -/
private lemma nusTrace_getLast? (M : Machine ι St) (x : ι → Bool) :
    ∀ (D : List (κ × List ι)) (s : St), D ≠ [] →
      (segTrace M x s D).getLast? = some (M.pass (D.map Prod.snd).flatten x s)
  | [], _, h => absurd rfl h
  | [(c, L)], s, _ => by simp [segTrace]
  | (c, L) :: (c', L') :: D, s, _ => by
    have ih := nusTrace_getLast? M x ((c', L') :: D) (M.pass L x s) (by simp)
    show (M.pass L x s :: segTrace M x (M.pass L x s) ((c', L') :: D)).getLast? = _
    rw [List.getLast?_cons, ih]
    simp [nusPass_append]

/-- Rectangle property of segment traces: replacing the block-`b` bits of `x` by those of `y`
leaves the trace unchanged when the traces of `x` and `y` agree. -/
private lemma nusTrace_rect (M : Machine ι St) (blk : ι → κ) (b : κ)
    (x y : ι → Bool) :
    ∀ (D : List (κ × List ι)) (s : St), GoodSegs blk D →
      segTrace M x s D = segTrace M y s D →
      segTrace M (fun j => if blk j = b then y j else x j) s D = segTrace M x s D
  | [], _, _, _ => rfl
  | (c, L) :: D, s, hD, h => by
    have hG : ∀ j ∈ L, blk j = c := fun j hj => hD (c, L) (by simp) j hj
    have hD' : GoodSegs blk D := fun seg hs => hD seg (by simp [hs])
    simp only [segTrace, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have hmix : M.pass L (fun j => if blk j = b then y j else x j) s = M.pass L x s := by
      by_cases hcb : c = b
      · rw [nusPass_congr M (fun j => if blk j = b then y j else x j) y L s
          (fun j hj => by simp [hG j hj, hcb]), h1]
      · exact nusPass_congr M (fun j => if blk j = b then y j else x j) x L s
          (fun j hj => by simp [hG j hj, hcb])
    rw [← h1] at h2
    rw [hmix]
    exact ⟨rfl, nusTrace_rect M blk b x y D _ hD' h2⟩

/-- Switching blocks at the head of a word counts one switch exactly when the blocks differ. -/
private lemma nusSwitches_cons_cons (blk : ι → κ) (a b : ι) (t : List ι) :
    switches blk (a :: b :: t) = (if blk a = blk b then 0 else 1) + switches blk (b :: t) := by
  unfold switches
  by_cases h : blk a = blk b
  · simp [h]
  · simp [h, Nat.add_comm]

/-- Every word is a concatenation of at most `switches + 1` constant-block segments. -/
private lemma nusExists_segs (blk : ι → κ) :
    ∀ order : List ι, ∃ D : List (κ × List ι), (D.map Prod.snd).flatten = order ∧
      GoodSegs blk D ∧ (∀ seg ∈ D, seg.2 ≠ []) ∧ D.length ≤ switches blk order + 1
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
    obtain ⟨D, hflat, hgood, hne, hlen⟩ := nusExists_segs blk (b :: t)
    cases D with
    | nil => simp at hflat
    | cons seg D' =>
      obtain ⟨c, L⟩ := seg
      obtain ⟨e, L', rfl⟩ := List.exists_cons_of_ne_nil (hne (c, L) (by simp))
      have hgL : ∀ j ∈ e :: L', blk j = c := hgood (c, e :: L') (by simp)
      have hec : blk e = c := hgL e (by simp)
      have hD'g : GoodSegs blk D' := fun seg hs => hgood seg (List.mem_cons_of_mem _ hs)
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
        · rw [← hbe, nusSwitches_cons_cons, if_pos (show blk a = blk e from hac.trans hec.symm)]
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
        · rw [← hbe, nusSwitches_cons_cons, if_neg (by rw [hec]; exact hac)]
          simp only [List.length_cons] at hlen ⊢
          omega

/-! ### Switch count under snoc and reversal -/

/-- Appending `a` to a word adds one switch exactly when its last block differs from the block of `a`. -/
private lemma nusSwitches_snoc (blk : ι → κ) (a : ι) :
    ∀ M : List ι, switches blk (M ++ [a]) =
      switches blk M + ((M.getLast?.map fun b => if blk b = blk a then 0 else 1).getD 0)
  | [] => by simp [switches]
  | [m] => by
    rw [List.singleton_append, nusSwitches_cons_cons]
    simp [switches]
  | m :: m' :: M => by
    have ih := nusSwitches_snoc blk a (m' :: M)
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, nusSwitches_cons_cons, ih, nusSwitches_cons_cons,
      List.getLast?_cons_cons]
    omega

/-- Reversing a word preserves its number of switches. -/
theorem nus_switches_reverse (blk : ι → κ) (L : List ι) : switches blk L.reverse = switches blk L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, nusSwitches_snoc, ih, List.getLast?_reverse]
    cases t with
    | nil => simp [switches]
    | cons b s =>
      rw [nusSwitches_cons_cons]
      rcases eq_or_ne (blk a) (blk b) with h | h
      · simp [h]
      · simp [h, Ne.symm h, Nat.add_comm]

/-- One streaming pass from state `σ`, cut at block changes, is a rectangle transcript, and the end state
is a function of it. -/
theorem nus_pass_transcript (step : St → ι → Bool → St) (L : List ι) (blk : ι → κ) (σ : St) :
    ∃ H : (ι → Bool) → (Fin (switches blk L + 1) → St), RectTranscript blk H ∧
      ∃ g : (Fin (switches blk L + 1) → St) → St,
        ∀ x, L.foldl (fun s j => step s j (x j)) σ = g (H x) := by
  obtain ⟨D, hflat, hgood, -, hlen⟩ := nusExists_segs blk L
  let M : Machine ι St := ⟨σ, step, fun _ => true⟩
  have hlenT : ∀ x : ι → Bool, (segTrace M x σ D).length = D.length :=
    fun x => nusTrace_length M x D σ
  refine ⟨fun x i => (segTrace M x σ D).getD i σ, ?_, ?_⟩
  · intro x y b hxy
    have hlist : segTrace M x σ D = segTrace M y σ D := by
      refine List.ext_getElem ?_ ?_
      · rw [hlenT, hlenT]
      · intro i h1 h2
        have hi : i < switches blk L + 1 := lt_of_lt_of_le (by rw [hlenT] at h1; exact h1) hlen
        have h3 := congrFun hxy ⟨i, hi⟩
        simpa [List.getD_eq_getElem?_getD, h1, h2] using h3
    funext i
    show (segTrace M (fun j => if blk j = b then y j else x j) σ D).getD i σ
      = (segTrace M x σ D).getD i σ
    rw [nusTrace_rect M blk b x y D σ hgood hlist]
  · refine ⟨fun t => if h : D.length = 0 then σ else t ⟨D.length - 1, by omega⟩, fun x => ?_⟩
    dsimp only
    have hfold : L.foldl (fun s j => step s j (x j)) σ = M.pass L x σ := rfl
    rw [hfold, ← hflat]
    by_cases h0 : D.length = 0
    · rw [dif_pos h0]
      have hD : D = [] := List.eq_nil_of_length_eq_zero h0
      subst hD
      rfl
    · rw [dif_neg h0]
      have hne : D ≠ [] := fun h => h0 (by simp [h])
      have hget := nusTrace_getLast? M x D σ hne
      rw [List.getLast?_eq_getElem?, hlenT x] at hget
      rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]

end GwExponent.Algebra
