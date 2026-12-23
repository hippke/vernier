-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchDefs

/-!
# Interactive block protocols have rectangle transcripts (package `NuSketchProt`)

Source: the protocol model of STREAMING (1) (`STREAMING.md`), used by TL.md Thm 2.1 / Cor 2.2: every
message is a function of the public data, the earlier messages and the speaker's block.

Statements.
* `nus_board_length`: the board after `k ≤ R` rounds has length `k`.
* `nus_bprot_rect`: for a local protocol and each public value `a`, `x ↦ P.trans a x` is a rectangle transcript.
* `nus_bprot_card`: `|(i : Fin R) → Fin (K i)| = ∏ K i`, so `log |T| = ∑ log K i`.

Proof plan.
* `nus_board_length`: induction on `k` (`BProt.board`, `dif_pos`, `List.length_append`).
* `nus_bprot_rect`: let `z` be the mix (block `b` from `y`, the rest from `x`) and assume `trans a x = trans a y`.
  Show by induction on `k ≤ R` that `board a z k = board a x k = board a y k`: in round `k` the board is common;
  if `spk k ≠ b`, `z` agrees with `x` on the speaker's block, so `msg k a bd z = msg k a bd x` (`hP`); if `spk k = b`,
  `z` agrees with `y` there, so `msg k a bd z = msg k a bd y = trans a y k = trans a x k = msg k a bd x` (using
  `board a y k = board a x k`, which follows from the transcript equality and the induction). Then
  `trans a z i = trans a x i` for every `i` (`funext`). Use `Fin.val` bookkeeping (`⟨k, h⟩`), `List.append` injectivity
  not needed (boards are built by `++` from equal pieces).
* `nus_bprot_card`: `Fintype.card_pi`, `Fintype.card_fin`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ A : Type*} [DecidableEq κ]

/-- The board after `k ≤ R` rounds has exactly `k` entries (one per round). -/
theorem nus_board_length (P : BProt ι κ A) (a : A) (x : ι → Bool) {k : ℕ} (hk : k ≤ P.R) :
    (P.board a x k).length = k := by
  induction k with
  | zero => simp [BProt.board]
  | succ k ih =>
    have hk' : k < P.R := by omega
    simp only [BProt.board, dif_pos hk', List.length_append, ih (by omega : k ≤ P.R), List.length_singleton]

/-- If two inputs have the same transcript, their boards agree after every round `k ≤ R`. -/
private lemma nus_board_eq_of_trans (P : BProt ι κ A) (a : A) (x y : ι → Bool)
    (h : P.trans a x = P.trans a y) : ∀ k, k ≤ P.R → P.board a x k = P.board a y k := by
  intro k
  induction k with
  | zero => intro _; simp [BProt.board]
  | succ k ih =>
    intro hk
    have hk' : k < P.R := by omega
    have hb : P.board a x k = P.board a y k := ih (by omega)
    have hmsg : P.msg ⟨k, hk'⟩ a (P.board a x k) x = P.msg ⟨k, hk'⟩ a (P.board a y k) y :=
      congrFun h ⟨k, hk'⟩
    simp only [BProt.board, dif_pos hk']
    rw [hmsg, hb]

/-- Message of the mixed input `z` (block `b` from `y`, the rest from `x`): it equals the message on `y` when
the speaker's block is `b`, and on `x` otherwise (by `Local`). -/
private lemma nus_msg_mix (P : BProt ι κ A) (blk : ι → κ) (hP : P.Local blk) (a : A) (x y : ι → Bool) (b : κ)
    (i : Fin P.R) (bd : List ℕ) :
    P.msg i a bd (fun j => if blk j = b then y j else x j) =
      if P.spk i = b then P.msg i a bd y else P.msg i a bd x := by
  split_ifs with hs
  · apply hP i a bd
    intro j hj
    rw [if_pos (hj.trans hs)]
  · apply hP i a bd
    intro j hj
    rw [if_neg (fun hb => hs (hj.symm.trans hb))]

/-- Under equal transcripts, the board of the mixed input `z` equals the board of `x` after every round `k ≤ R`. -/
private lemma nus_board_mix (P : BProt ι κ A) (blk : ι → κ) (hP : P.Local blk) (a : A) (x y : ι → Bool) (b : κ)
    (h : P.trans a x = P.trans a y) :
    ∀ k, k ≤ P.R → P.board a (fun j => if blk j = b then y j else x j) k = P.board a x k := by
  intro k
  induction k with
  | zero => intro _; simp [BProt.board]
  | succ k ih =>
    intro hk
    have hk' : k < P.R := by omega
    have hb : P.board a (fun j => if blk j = b then y j else x j) k = P.board a x k := ih (by omega)
    have hxy : P.board a x k = P.board a y k := nus_board_eq_of_trans P a x y h k (by omega)
    have e : P.msg ⟨k, hk'⟩ a (P.board a x k) x = P.msg ⟨k, hk'⟩ a (P.board a y k) y :=
      congrFun h ⟨k, hk'⟩
    have hmsg : P.msg ⟨k, hk'⟩ a (P.board a (fun j => if blk j = b then y j else x j) k)
        (fun j => if blk j = b then y j else x j) = P.msg ⟨k, hk'⟩ a (P.board a x k) x := by
      rw [hb, nus_msg_mix P blk hP a x y b ⟨k, hk'⟩ (P.board a x k)]
      split_ifs with hs
      · rw [e, hxy]
      · rfl
    simp only [BProt.board, dif_pos hk']
    rw [hmsg, hb]

/-- Rectangle property: the transcript of a local protocol is constant on rectangles. -/
theorem nus_bprot_rect (P : BProt ι κ A) (blk : ι → κ) (hP : P.Local blk) (a : A) :
    RectTranscript blk (P.trans a) := by
  intro x y b h
  funext i
  have hz := nus_board_mix P blk hP a x y b h i.val i.isLt.le
  have hm := nus_msg_mix P blk hP a x y b i (P.board a x i)
  have e : P.msg i a (P.board a x i) x = P.msg i a (P.board a y i) y := congrFun h i
  have hxy := nus_board_eq_of_trans P a x y h i.val i.isLt.le
  show P.msg i a (P.board a (fun j => if blk j = b then y j else x j) i)
      (fun j => if blk j = b then y j else x j) = P.msg i a (P.board a x i) x
  rw [hz, hm]
  split_ifs with hs
  · rw [e, hxy]
  · rfl

/-- The number of transcripts is the product of the alphabet sizes. -/
theorem nus_bprot_card (P : BProt ι κ A) :
    Fintype.card ((i : Fin P.R) → Fin (P.K i)) = ∏ i, P.K i := by
  simp [Fintype.card_pi, Fintype.card_fin]

end GwExponent.Algebra
