-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdSlpStep

/-!
# Xd: the whole Faddeev-LeVerrier recursion as a straight-line program (package `XdSlpFL`)

Source: iteration of `xd_slp_step` (XdSlpStep).

Statements (`e : DLet n ↪ ι`, `A y := xdY e y`).
* `xd_slp_FLB`: for every `k` there is a gate list of length `≤ k (2n³ + 2n + 1)` after which all entries of
  `xdFLB (A y) k` are reachable.
* `xd_slp_FLc` (`1 ≤ n`): a gate list of length `≤ n (2n³ + 2n + 1)` after which `xdFLc (A y) (n-1)` is reachable.

Proof plan (about 60 lines).
* `xd_slp_FLB`: induction on `k`. `0`: `gs = []`; `xdFLB _ 0 = 1`, entry `if a = c then 1 else 0` is a constant
  (`xd_comp_const`, `Matrix.one_apply`; `by_cases a = c`). Step: `xd_slp_step e gs k` gives `hs`, take `gs ++ hs`,
  `|gs ++ hs| ≤ k(…) + (…) = (k+1)(…)` (`List.length_append`, `Nat.succ_mul`, `omega`).
* `xd_slp_FLc`: `xd_slp_FLB e (n-1)`, then `xd_slp_step` once more and keep the scalar; length
  `(n-1)(…) + (…) = n(…)` (`Nat.sub_add_cancel hn`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Base case: the entries of `B_0 = 1` are constants. -/
private theorem xd_slp_FLB_zero (e : DLet n ↪ ι) (a c : Fin n) :
    XdReach ([] : List (Gate ι)) (fun y => xdFLB (xdY e y) 0 a c) := by
  have h : (fun y : ι → ℝ => xdFLB (xdY e y) 0 a c) = fun _ => (if a = c then (1 : ℝ) else 0) := by
    funext y
    simp [xdFLB, Matrix.one_apply]
  rw [h]
  exact ⟨_, xd_comp_const [] _⟩

theorem xd_slp_FLB (e : DLet n ↪ ι) (k : ℕ) :
    ∃ gs : List (Gate ι), gs.length ≤ k * (2 * n ^ 3 + 2 * n + 1) ∧
      ∀ a c, XdReach gs (fun y => xdFLB (xdY e y) k a c) := by
  induction k with
  | zero =>
    exact ⟨[], by simp, fun a c => xd_slp_FLB_zero e a c⟩
  | succ k ih =>
    obtain ⟨gs, hlen, hB⟩ := ih
    obtain ⟨hs, hhs, hstep, _⟩ := xd_slp_step e gs k hB
    refine ⟨gs ++ hs, ?_, hstep⟩
    rw [List.length_append, Nat.succ_mul]
    omega

theorem xd_slp_FLc (e : DLet n ↪ ι) (hn : 1 ≤ n) :
    ∃ gs : List (Gate ι), gs.length ≤ n * (2 * n ^ 3 + 2 * n + 1) ∧
      XdReach gs (fun y => xdFLc (xdY e y) (n - 1)) := by
  obtain ⟨gs, hlen, hB⟩ := xd_slp_FLB e (n - 1)
  obtain ⟨hs, hhs, _, hc⟩ := xd_slp_step e gs (n - 1) hB
  refine ⟨gs ++ hs, ?_, hc⟩
  rw [List.length_append]
  have key : n * (2 * n ^ 3 + 2 * n + 1) =
      (n - 1) * (2 * n ^ 3 + 2 * n + 1) + (2 * n ^ 3 + 2 * n + 1) := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  rw [key]
  omega

end GwExponent.Algebra
