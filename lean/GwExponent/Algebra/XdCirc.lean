-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpFL
import GwExponent.Algebra.XdFL

/-!
# Xd: a circuit of size `≤ 3 (J+1)^4` computes the determinant (package `XdCirc`; headline half 2)

Source: MSR.md Cor D.1 and CONJD.md sect. 0 item 3 ("det_j has division-free circuits of size O(j^4) (Berkowitz
1984)"). Here: Faddeev-LeVerrier, which uses the real constants `-1/(k+1)` (allowed in `Circuit`, CircDefs: operands
`const c`, `c : ℝ`), with `2J⁴ + 2J² + J + 1 ≤ 3 (J+1)^4` gates.

Statement (`xd_det_circuit`, `1 ≤ J`, any letters `ι`, `e : DLet J ↪ ι`): there is `C : Circuit ι` with
`C.size ≤ 3 (J+1)^4`, `evalR C y = det (xdY e y)` for every real point `y`, and `cubeFn C = xdDetFn e`.

Proof plan (about 60 lines).
* `xd_slp_FLc e hJ` gives `gs`, `o` with `XdComp gs o (fun y => xdFLc (xdY e y) (J-1))`.
* Append `mul (const ((-1)^J)) o` (`xd_comp_mul`, `xd_comp_const`): `C := ⟨gs ++ [mul _ o], gate gs.length⟩`.
* Value: `xd_evalR_of_comp`, then `xd_det_FL (xdY e y) hJ` (`det = (-1)^J · xdFLc (…) (J-1)`).
* Size: `Circuit.size`, `List.length_append`: `≤ J (2J³ + 2J + 1) + 1 ≤ 3 (J+1)^4` (`nlinarith`/`ring_nf` + `omega`,
  or `Nat.le_of_lt_succ` after expanding; numerically checked for `J < 500`, `xd_numerics` item 8).
* `cubeFn C = xdDetFn e`: `funext x`; `cubeFn C x = evalR C (fun i => sgn (x i))` (`rfl`), `xdDetFn` (`rfl`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_det_circuit (e : DLet J ↪ ι) (hJ : 1 ≤ J) :
    ∃ C : Circuit ι, C.size ≤ 3 * (J + 1) ^ 4 ∧ (∀ y, evalR C y = (xdY e y).det) ∧
      cubeFn C = xdDetFn e := by
  obtain ⟨gs, hlen, o, ho⟩ := xd_slp_FLc e hJ
  have hc : XdComp gs (.const ((-1 : ℝ) ^ J)) (fun _ => (-1 : ℝ) ^ J) := xd_comp_const gs _
  have hmul := xd_comp_mul hc ho
  have hval : ∀ y, evalR ⟨gs ++ [Gate.mul (Opd.const ((-1 : ℝ) ^ J)) o], Opd.gate gs.length⟩ y
      = (xdY e y).det := fun y => by
    rw [xd_evalR_of_comp hmul y, xd_det_FL (xdY e y) hJ]
  have hsize : (⟨gs ++ [Gate.mul (Opd.const ((-1 : ℝ) ^ J)) o], Opd.gate gs.length⟩ : Circuit ι).size
      ≤ 3 * (J + 1) ^ 4 := by
    show (gs ++ [Gate.mul (Opd.const ((-1 : ℝ) ^ J)) o]).length ≤ 3 * (J + 1) ^ 4
    rw [List.length_append, List.length_singleton]
    have h3 : 3 * (J + 1) ^ 4
        = J * (2 * J ^ 3 + 2 * J + 1) + 1 + (J ^ 4 + 12 * J ^ 3 + 16 * J ^ 2 + 11 * J + 2) := by
      ring
    rw [h3]
    exact le_trans (Nat.add_le_add_right hlen 1) (Nat.le_add_right _ _)
  exact ⟨_, hsize, hval, funext fun x => hval _⟩

end GwExponent.Algebra
