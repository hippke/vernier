-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdDefs
import GwExponent.Algebra.CircInterp
import GwExponent.Algebra.CircBAppend

/-!
# Xd: straight-line programs on `Circuit`, basic rules (package `XdSlpBase`)

Source: the circuit model of `CircDefs` (LOWER.md sect. 1.1): gates `add`/`mul` of operands `var`, `const`, `gate k`
(earlier gates), unrestricted fan-out. No mathematics beyond bookkeeping. A gate list is built by appending; an
operand that refers only to existing gates keeps its value when gates are appended.

Statements (`xdVal gs o y = (realI y).opd ((realI y).pre gs gs.length) o`).
* `xd_val_append`: `XdOk gs.length o → xdVal (gs ++ hs) o y = xdVal gs o y`.
* `xd_comp_mono`, `xd_reach_mono`: computations survive appending gates.
* `xd_comp_var`, `xd_comp_const`: inputs and constants are computed by every gate list.
* `xd_comp_add`, `xd_comp_mul`: appending `add a b` (resp. `mul a b`) computes `F + G` (resp. `F * G`) at the new gate
  `gate gs.length`.
* `xd_evalR_of_comp`: `XdComp gs o F → evalR ⟨gs, o⟩ y = F y`; the circuit `⟨gs, o⟩` has size `gs.length` (`rfl`).

Proof plan (about 120 lines).
* `xd_val_append`: `unfold xdVal`; `cases o`. `var`, `const`: `rfl` (`Interp.opd` does not read the list).
  `gate k` (`k < gs.length`): both sides by `Interp.opd_pre_gate` are `val`s; on the left
  `(realI y).pre (gs ++ hs) (gs ++ hs).length` has entry `k` equal to that of `pre (gs ++ hs) (k+1)`
  (`Interp.pre_getD_of_lt` twice) and `pre_append_left (realI y) gs hs (by omega : k + 1 ≤ gs.length)` (CircBAppend)
  turns it into `pre gs (k+1)`; same on the right. (Equivalently: `Interp.val (gs ++ hs) k = Interp.val gs k` for
  `k < gs.length`, since `val gs k = (pre gs (k+1)).getD k`.)
* `xd_comp_mono`: `XdOk` is monotone in the length (`List.length_append`, `omega` in the `gate` case) and
  `xd_val_append`.
* `xd_comp_add`: `XdOk (gs.length + 1) (gate gs.length)`. Value: `xdVal (gs ++ [g]) (gate gs.length) y =
  (realI y).val (gs ++ [g]) gs.length` (`Interp.opd_pre_gate`, `List.length_append`) `= step (pre (gs ++ [g]) gs.length) g`
  (`Interp.val_eq_step`, `List.getElem_append_right`) and `pre (gs ++ [g]) gs.length = pre gs gs.length`
  (`pre_append_left`, `le_rfl`); `Interp.step`, `realI` (`add = (· + ·)`), the operand values are `xdVal gs a y`,
  `xdVal gs b y`.
* `xd_comp_mul`: identical with `mul`.
* `xd_evalR_of_comp`: `evalR C y = (realI y).run C = (realI y).opd (pre C.gates C.gates.length) C.out` (`rfl`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An operand valid after `t` gates stays valid after any larger number of gates. -/
private theorem xdOk_mono {t t' : ℕ} {o : Opd ι} (h : XdOk t o) (ht : t ≤ t') : XdOk t' o := by
  cases o with
  | var i => trivial
  | const c => trivial
  | gate k =>
    have hk : k < t := h
    show k < t'
    omega

/-- Gate `k < gs.length` has the same value in `gs ++ hs` as in `gs`. -/
private theorem val_append_left_gate (gs hs : List (Gate ι)) {k : ℕ} (hk : k < gs.length) (y : ι → ℝ) :
    (realI y).val (gs ++ hs) k = (realI y).val gs k := by
  unfold Interp.val
  rw [pre_append_left (realI y) gs hs (by omega : k + 1 ≤ gs.length)]

/-- Value of the operand `gate gs.length` after appending one gate `g`: the gate `g` evaluated on the old prefix. -/
private theorem xdVal_append_gate (gs : List (Gate ι)) (g : Gate ι) (y : ι → ℝ) :
    xdVal (gs ++ [g]) (.gate gs.length) y = (realI y).step ((realI y).pre gs gs.length) g := by
  have hn : gs.length < (gs ++ [g]).length := by simp
  have hg : (gs ++ [g])[gs.length] = g := by simp
  unfold xdVal
  rw [Interp.opd_pre_gate, if_pos hn, Interp.val_eq_step _ _ hn, hg,
    pre_append_left (realI y) gs [g] (le_refl _)]

theorem xd_val_append (gs hs : List (Gate ι)) {o : Opd ι} (ho : XdOk gs.length o) (y : ι → ℝ) :
    xdVal (gs ++ hs) o y = xdVal gs o y := by
  unfold xdVal
  cases o with
  | var i => rfl
  | const c => rfl
  | gate k =>
    have hk : k < gs.length := ho
    have hlen : k < (gs ++ hs).length := by simp; omega
    rw [Interp.opd_pre_gate, Interp.opd_pre_gate, if_pos hlen, if_pos hk]
    exact val_append_left_gate gs hs hk y

theorem xd_comp_mono {gs : List (Gate ι)} {o : Opd ι} {F : (ι → ℝ) → ℝ} (h : XdComp gs o F)
    (hs : List (Gate ι)) : XdComp (gs ++ hs) o F := by
  obtain ⟨ho, hF⟩ := h
  refine ⟨xdOk_mono ho ?_, fun y => (xd_val_append gs hs ho y).trans (hF y)⟩
  simp

theorem xd_reach_mono {gs : List (Gate ι)} {F : (ι → ℝ) → ℝ} (h : XdReach gs F)
    (hs : List (Gate ι)) : XdReach (gs ++ hs) F := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, xd_comp_mono ho hs⟩

theorem xd_comp_var (gs : List (Gate ι)) (i : ι) : XdComp gs (.var i) (fun y => y i) := by
  exact ⟨trivial, fun _ => rfl⟩

theorem xd_comp_const (gs : List (Gate ι)) (c : ℝ) : XdComp gs (.const c) (fun _ => c) := by
  exact ⟨trivial, fun _ => rfl⟩

theorem xd_comp_add {gs : List (Gate ι)} {a b : Opd ι} {F G : (ι → ℝ) → ℝ}
    (ha : XdComp gs a F) (hb : XdComp gs b G) :
    XdComp (gs ++ [.add a b]) (.gate gs.length) (fun y => F y + G y) := by
  refine ⟨by show gs.length < (gs ++ [Gate.add a b]).length; simp, fun y => ?_⟩
  have ha' := ha.2 y
  have hb' := hb.2 y
  unfold xdVal at ha' hb'
  rw [xdVal_append_gate]
  show (realI y).add ((realI y).opd ((realI y).pre gs gs.length) a)
    ((realI y).opd ((realI y).pre gs gs.length) b) = F y + G y
  rw [ha', hb']
  rfl

theorem xd_comp_mul {gs : List (Gate ι)} {a b : Opd ι} {F G : (ι → ℝ) → ℝ}
    (ha : XdComp gs a F) (hb : XdComp gs b G) :
    XdComp (gs ++ [.mul a b]) (.gate gs.length) (fun y => F y * G y) := by
  refine ⟨by show gs.length < (gs ++ [Gate.mul a b]).length; simp, fun y => ?_⟩
  have ha' := ha.2 y
  have hb' := hb.2 y
  unfold xdVal at ha' hb'
  rw [xdVal_append_gate]
  show (realI y).mul ((realI y).opd ((realI y).pre gs gs.length) a)
    ((realI y).opd ((realI y).pre gs gs.length) b) = F y * G y
  rw [ha', hb']
  rfl

theorem xd_evalR_of_comp {gs : List (Gate ι)} {o : Opd ι} {F : (ι → ℝ) → ℝ} (h : XdComp gs o F)
    (y : ι → ℝ) : evalR ⟨gs, o⟩ y = F y := by
  show xdVal gs o y = F y
  exact h.2 y

end GwExponent.Algebra
