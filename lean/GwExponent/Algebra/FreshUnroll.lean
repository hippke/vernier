-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# Cutting an adaptive machine into epochs of `q` reads (package `FreshUnroll`)

Source: FRESH.md, claim: "simply cut a read-once run after every q reads. When cutting by read counts, the epoch
number is public." The boundary state is `(state, halted)` (one extra bit: the `S + 1`).

Statements (`M : AMachine ι St`).
* `unroll_add`: `M.unroll r (k₁ + k₂) s = (M.unroll r k₁ s).bind (fun sh => if sh.2 then leaf sh else
  M.unroll (r + k₁) k₂ sh.1)`.
* `depth_unroll`: `(M.unroll r k s).depth ≤ k`.
* `toEpoch_tree`: `(M.toEpoch q).tree p = M.unroll 0 (p * q) M.init`.
* `toEpoch_depth`: `(M.toEpoch q).EpochDepth q`.
* `toEpoch_fresh`: `(M.toEpoch q).Fresh p ↔ M.ReadOnce (p * q)`.
* `toEpoch_acc`: `(M.toEpoch q).acc p = M.acc (p * q)`.

Proof plan.
* `unroll_add`: induction on `k₁` generalising `r, s`. `k₁ = 0`: `unroll r 0 s = leaf (s, false)`,
  `bind (leaf a) f = f a`, `if false …` and `r + 0 = r`. Step: unfold `unroll r (k₁ + 1 + k₂)` (rewrite
  `k₁ + 1 + k₂ = (k₁ + k₂) + 1`, `Nat.add_right_comm`), case on `M.query r s`: `none` gives `leaf (s, true)` on both
  sides (`if true`); `some i` gives `node i _ _` on both sides, apply the IH at `r + 1` (`r + 1 + k₁ = r + (k₁ + 1)`).
* `depth_unroll`: induction on `k` generalising `r, s`; `max_le`, `Nat.succ_le_succ`.
* `toEpoch_tree`: induction on `p`: `tree 0 = leaf (M.init, false) = unroll 0 0 M.init`; step: `tree (e+1) =
  (tree e).bind (epoch e)`, IH, `unroll_add` with `r = 0`, `k₁ = e * q`, `k₂ = q`, `Nat.succ_mul`
  (the `epoch` field of `toEpoch` is exactly the continuation of `unroll_add` after `0 + e * q = e * q`; `funext`).
* `toEpoch_depth`: `if sh.2` cases: `depth (leaf _) = 0`, `depth_unroll`.
* `toEpoch_fresh`, `toEpoch_acc`: unfold `Fresh`, `reads`, `ReadOnce`, `acc`, `run`, `state`, `toEpoch`
  and rewrite with `toEpoch_tree`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace AMachine

variable {ι St : Type*}

theorem unroll_add (M : AMachine ι St) (r k₁ k₂ : ℕ) (s : St) :
    M.unroll r (k₁ + k₂) s = (M.unroll r k₁ s).bind
      (fun sh => if sh.2 then QTree.leaf sh else M.unroll (r + k₁) k₂ sh.1) := by
  induction k₁ generalizing r s with
  | zero => simp [unroll, QTree.bind]
  | succ k ih =>
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega]
    cases hq : M.query r s with
    | none => simp [unroll, hq, QTree.bind]
    | some i =>
      have h0 := ih (r + 1) (M.step r s false)
      have h1 := ih (r + 1) (M.step r s true)
      rw [show r + 1 + k = r + (k + 1) by omega] at h0 h1
      simp only [unroll, hq, QTree.bind]
      rw [h0, h1]

theorem depth_unroll (M : AMachine ι St) (r k : ℕ) (s : St) : (M.unroll r k s).depth ≤ k := by
  induction k generalizing r s with
  | zero => simp [unroll, QTree.depth]
  | succ k ih =>
    have h0 := ih (r + 1) (M.step r s false)
    have h1 := ih (r + 1) (M.step r s true)
    cases hq : M.query r s with
    | none => simp [unroll, hq, QTree.depth]
    | some i =>
      simp only [unroll, hq, QTree.depth]
      omega

theorem toEpoch_tree (M : AMachine ι St) (q p : ℕ) :
    (M.toEpoch q).tree p = M.unroll 0 (p * q) M.init := by
  induction p with
  | zero => simp [EpochMachine.tree, toEpoch, unroll]
  | succ e ih =>
    rw [EpochMachine.tree, ih, Nat.succ_mul, unroll_add]
    simp [toEpoch]

theorem toEpoch_depth (M : AMachine ι St) (q : ℕ) : (M.toEpoch q).EpochDepth q := by
  intro e s
  by_cases h : s.2 = true
  · simp [toEpoch, h, QTree.depth]
  · simp only [Bool.not_eq_true] at h
    simp only [toEpoch, h]
    simp only [Bool.false_eq_true, ite_false]
    exact depth_unroll _ _ _ _

theorem toEpoch_fresh (M : AMachine ι St) (q p : ℕ) :
    (M.toEpoch q).Fresh p ↔ M.ReadOnce (p * q) := by
  simp only [EpochMachine.Fresh, EpochMachine.reads, AMachine.ReadOnce, toEpoch_tree]

theorem toEpoch_acc (M : AMachine ι St) (q p : ℕ) : (M.toEpoch q).acc p = M.acc (p * q) := by
  unfold EpochMachine.acc AMachine.acc EpochMachine.run AMachine.state
  rw [toEpoch_tree]
  rfl

end AMachine

end GwExponent.Algebra
