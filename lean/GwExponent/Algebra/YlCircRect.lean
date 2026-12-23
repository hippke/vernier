-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# The cut-wire transcript of a fixed layout is a rectangle transcript (package `YlCircRect`)

Source: LOCALITY.md sect. 1: "Give each cube ... to one party and send the bits of crossing wires in topological
order."

Statements (any side `s`, offset `o`; block of input `j` = cube of its terminal).
* `yl_gval_unfold`: `gval x k = fn_k (slot values wval x (k, ·))` for a gate `k`.
* `yl_gval_mix`: if the cut wires carry the same bits on `x` and `y`, then on the mixed input
  `z = ylMix blk b x y` every gate in cube `b` has its value on `y` and every other gate its value on `x`.
* `yl_circ_rect`: `cutTrans s o` is a rectangle transcript for `j ↦ ylCube s o (ipos j)`.
* `yl_circ_acc`: `acc x = 1[(cutTrans s o x).2]` (the output is announced).
* `yl_circ_card`: `|T| = 2^(|cutW| + 1)`.

Proof plan.
* `yl_gval_unfold`: `rw [YlLayout.gval]` (equation lemma of the well-founded definition), `dif_pos hk`,
  `List.get_eq_getElem`, `YlLayout.wval`; `congr`/`funext i`; `split` on the source, `dite_eq_ite`.
* `yl_gval_mix`: strong induction on `k` (`Nat.strong_induction_on`). Rewrite both sides with `yl_gval_unfold`; it
  suffices that every slot value agrees (`congrArg`, `funext i`). Slot `i` of gate `k` in cube `c`:
  - source an input `j`: `z j = y j` if `blk j = b`, else `x j`. If `c ≠ b` and `blk j = b` the wire is cut
    (`yl` cube of the terminal `≠` cube of the gate), so `y j = x j` by `hcut`; the other cases are immediate.
    Symmetric for `c = b`.
  - source a gate `k' < k` (else the slot is the constant `false` on all inputs): by IH `gval z k'` is the value on
    `y` or `x` according to the cube of `k'`; if that cube differs from `c` the wire is cut and `hcut` identifies
    the two values.
  (`YlLayout.srcPos`, `YlLayout.dstPos`, `YlLayout.cutW`, `Finset.mem_filter`, `split_ifs`.)
* `yl_circ_rect`: unfold `RectTranscript`, `cutTrans`; from `H x = H y` get the cut-wire bits and outputs equal
  (`Prod.mk.injEq`, `congrFun`); the cut-wire bits of `z`: `wval z w` for a cut wire is, by the same slot argument
  (or `yl_gval_mix` at the source gate), `wval x w`; the output of `z` is the value of the last gate, i.e. the output
  of `y` or of `x`, both equal (`YlLayout.output`; the case of no gates is `gval _ 0 = false`).
* `yl_circ_acc`: `rfl`. `yl_circ_card`: `Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_bool`,
  `Fintype.card_coe`, `pow_succ`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem yl_gval_unfold (C : YlLayout ι d) (x : ι → Bool) (k : ℕ) (hk : k < C.gates.length) :
    C.gval x k = (C.gates.get ⟨k, hk⟩).fn (fun i => C.wval x ⟨⟨k, hk⟩, i⟩) := by
  rw [YlLayout.gval]
  simp only [hk, ↓reduceDIte, List.get_eq_getElem]
  congr 1

/-- Source site of an input wire. -/
private theorem srcPos_inl (C : YlLayout ι d) (w : C.Wire) (j : ι)
    (hs : (C.gates.get w.1).src w.2 = Sum.inl j) : C.srcPos w = C.ipos j := by
  unfold YlLayout.srcPos
  rw [hs]

/-- Source site of a gate wire. -/
private theorem srcPos_inr (C : YlLayout ι d) (w : C.Wire) (k' : ℕ)
    (hs : (C.gates.get w.1).src w.2 = Sum.inr k') (h : k' < (w.1 : ℕ)) :
    C.srcPos w = (C.gates.get ⟨k', lt_trans h w.1.isLt⟩).pos := by
  unfold YlLayout.srcPos
  rw [hs]
  simp only [h, ↓reduceDIte]

/-- Wire values on the mixed input: if all earlier gates satisfy the mixing identity, so does every wire into
the gate `w.1`. -/
private theorem wval_mix (C : YlLayout ι d) (s : ℕ) (o : Fin d → ℤ) (x y : ι → Bool) (b : Fin d → ℤ)
    (hcut : ∀ w ∈ C.cutW s o, C.wval x w = C.wval y w) (w : C.Wire)
    (IH : ∀ k' (hk' : k' < C.gates.length), k' < (w.1 : ℕ) →
      C.gval (ylMix (fun j => ylCube s o (C.ipos j)) b x y) k' =
        if ylCube s o (C.gates.get ⟨k', hk'⟩).pos = b then C.gval y k' else C.gval x k') :
    C.wval (ylMix (fun j => ylCube s o (C.ipos j)) b x y) w =
      if ylCube s o (C.dstPos w) = b then C.wval y w else C.wval x w := by
  by_cases hc : ylCube s o (C.srcPos w) = ylCube s o (C.dstPos w)
  · -- not cut: the source lies in the cube of the gate
    unfold YlLayout.wval
    rcases hs : (C.gates.get w.1).src w.2 with j | k'
    · rw [srcPos_inl C w j hs] at hc
      simp only [ylMix, hc]
    · by_cases hk'k : k' < (w.1 : ℕ)
      · rw [srcPos_inr C w k' hs hk'k] at hc
        simp only [hk'k, ↓reduceIte]
        rw [IH k' (lt_trans hk'k w.1.isLt) hk'k]
        have : ylCube s o (C.gates.get ⟨k', lt_trans hk'k w.1.isLt⟩).pos = ylCube s o (C.dstPos w) := hc
        rw [this]
      · simp only [hk'k, ↓reduceIte]
        split_ifs <;> rfl
  · -- cut: both inputs agree on this wire
    have hmem : w ∈ C.cutW s o := by
      simp only [YlLayout.cutW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    have hxy := hcut w hmem
    rw [← hxy]
    simp only [ite_self]
    unfold YlLayout.wval at hxy ⊢
    rcases hs : (C.gates.get w.1).src w.2 with j | k'
    · rw [hs] at hxy
      simp only [ylMix]
      split_ifs <;> simp_all
    · rw [hs] at hxy
      by_cases hk'k : k' < (w.1 : ℕ)
      · simp only [hk'k, ↓reduceIte] at hxy ⊢
        rw [IH k' (lt_trans hk'k w.1.isLt) hk'k]
        split_ifs <;> simp_all
      · simp only [hk'k, ↓reduceIte]

theorem yl_gval_mix (C : YlLayout ι d) (s : ℕ) (o : Fin d → ℤ) (x y : ι → Bool) (b : Fin d → ℤ)
    (hcut : ∀ w ∈ C.cutW s o, C.wval x w = C.wval y w) (k : ℕ) (hk : k < C.gates.length) :
    C.gval (ylMix (fun j => ylCube s o (C.ipos j)) b x y) k =
      if ylCube s o (C.gates.get ⟨k, hk⟩).pos = b then C.gval y k else C.gval x k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [yl_gval_unfold C _ k hk, yl_gval_unfold C x k hk, yl_gval_unfold C y k hk]
    have h := fun i => wval_mix C s o x y b hcut ⟨⟨k, hk⟩, i⟩ (fun k' hk' hlt => ih k' hlt hk')
    have hd : ∀ i : Fin (C.gates.get ⟨k, hk⟩).arity,
        C.dstPos ⟨⟨k, hk⟩, i⟩ = (C.gates.get ⟨k, hk⟩).pos := fun _ => rfl
    simp only [h, hd]
    split_ifs <;> rfl

theorem yl_circ_rect (C : YlLayout ι d) (s : ℕ) (o : Fin d → ℤ) :
    RectTranscript (fun j => ylCube s o (C.ipos j)) (C.cutTrans s o) := by
  intro x y b hxy
  have hw : ∀ w : C.cutW s o, C.wval x w.1 = C.wval y w.1 := fun w =>
    congrFun (congrArg Prod.fst hxy) w
  have ho : C.output x = C.output y := congrArg Prod.snd hxy
  have hcut : ∀ w ∈ C.cutW s o, C.wval x w = C.wval y w := fun w hw' => hw ⟨w, hw'⟩
  have hz : (fun j => if ylCube s o (C.ipos j) = b then y j else x j) =
      ylMix (fun j => ylCube s o (C.ipos j)) b x y := rfl
  rw [hz]
  refine Prod.ext ?_ ?_
  · funext w
    show C.wval _ w.1 = C.wval x w.1
    have := wval_mix C s o x y b hcut w.1 (fun k' hk' _ => yl_gval_mix C s o x y b hcut k' hk')
    rw [this]
    split_ifs
    · exact (hcut w.1 w.2).symm
    · rfl
  · show C.output _ = C.output x
    unfold YlLayout.output
    by_cases hl : C.gates.length = 0
    · simp only [YlLayout.gval, hl, Nat.lt_irrefl, ↓reduceDIte]
    · have hk : C.gates.length - 1 < C.gates.length := Nat.sub_lt (Nat.pos_of_ne_zero hl) one_pos
      rw [yl_gval_mix C s o x y b hcut _ hk]
      split_ifs
      · exact ho.symm
      · rfl

theorem yl_circ_acc (C : YlLayout ι d) (s : ℕ) (o : Fin d → ℤ) (x : ι → Bool) :
    C.acc x = if (C.cutTrans s o x).2 then 1 else 0 := by
  rfl

theorem yl_circ_card (C : YlLayout ι d) (s : ℕ) (o : Fin d → ℤ) :
    Fintype.card ((C.cutW s o → Bool) × Bool) = 2 ^ ((C.cutW s o).card + 1) := by
  simp [Fintype.card_prod, pow_succ]

end GwExponent.Algebra
