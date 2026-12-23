-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadSimEval

/-!
# The probe-cut simulation finishes within `⌊2n/q⌋ + 1` epochs (package `RereadSimStop`)

Source: REREAD.md Thm 3 proof ("Cut M' after every q probes: p ≤ ⌈2n/q⌉ + 1 epochs").

Statements.
* `simTree_stop`: if `t + k = T`, the leaf `σ` reached on `x` is either *finished* (for every budget `b'`, the
  simulation from `σ` with the remaining `T - σ.1` steps reads nothing on `x` and ends in `σ`), or the simulation used
  its whole budget: its read list on `x` has length `b`.
* `epochs_finished`: if `|ι| < p q` and the `p`-epoch run is fresh (`Fresh p`), then after `p` epochs the simulation
  is finished on every input: the continuation from `σ = run p x` ends in `σ`.

Proof plan.
* `simTree_stop`: induction on `k` generalising `b t s c`. `k = 0`: `t = T`, the continuation is
  `simTree T 0 …` = a leaf equal to `σ` (`clampT`), reads `[]`. `query = none`: `σ = (clampT T t, s, c)`, the
  continuation is `simTree T (T - t) b' t s c` with `T - t = k + 1`, which unfolds to the same leaf. Hit: IH (the read
  list is that of the child). Miss, `b = 0`: right disjunct (`[]`, length `0`). Miss, `b = b'' + 1`: `reads_node`
  (FreshTreeBasic), IH on the child for `x j`: left disjunct stays, right disjunct gives length `b'' + 1`.
* `epochs_finished`: prove by induction on `e ≤ p`: `Fin(e)` (the continuation from `run e x` is finished in the sense
  of `simTree_stop`) or `((tree e).reads x).length = e q`. Step: `tree (e+1) = (tree e).bind (epoch e)`,
  `QTree.reads_bind`, `QTree.eval_bind` (FreshTreeBasic). If finished at `e`, the epoch-`e` tree from `run e x` (budget
  `q`, steps `T - σ.1`) reads nothing and returns `σ` (left disjunct of finished with `b' = q`), so `run (e+1) x =
  run e x` and still finished. Otherwise `simTree_stop` on epoch `e` (`σ.1 + (T - σ.1) = T`) gives finished, or `q`
  more reads: length `(e+1) q`. At `e = p`: if not finished, `p q` reads, but `Fresh p` makes them distinct, so
  `p q ≤ |ι|` (`List.Nodup.length_le_card`), contradiction with `|ι| < p q`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace AMachine

variable {ι St : Type*} [DecidableEq ι] {w : ℕ}

theorem simTree_stop (M : AMachine ι St) (T : ℕ) (x : ι → Bool) (k b t : ℕ) (s : St) (c : Cache ι w)
    (ht : t + k = T) :
    (∀ b' : ℕ,
      (M.simTree T (T - ((M.simTree T k b t s c).eval x).1) b' ((M.simTree T k b t s c).eval x).1
        ((M.simTree T k b t s c).eval x).2.1 ((M.simTree T k b t s c).eval x).2.2).reads x = [] ∧
      (M.simTree T (T - ((M.simTree T k b t s c).eval x).1) b' ((M.simTree T k b t s c).eval x).1
        ((M.simTree T k b t s c).eval x).2.1 ((M.simTree T k b t s c).eval x).2.2).eval x =
        (M.simTree T k b t s c).eval x) ∨
    ((M.simTree T k b t s c).reads x).length = b := by
  induction k generalizing b t s c with
  | zero =>
    -- `t = T`: the simulation is the leaf `(clampT T T, s, c)`, and so is every continuation.
    left
    intro b'
    have htT : t = T := by omega
    subst htT
    simp [simTree, clampT, QTree.eval, QTree.reads, QTree.path]
  | succ k ih =>
    rcases hq : M.query t s with _ | j
    · -- `M` halts: the simulation is a leaf, and the continuation (`T - t = k + 1` steps) is the same leaf.
      left
      intro b'
      have hc : ((clampT T t : Fin (T + 1)) : ℕ) = t := by
        simp only [clampT]
        omega
      have hk : T - t = k + 1 := by omega
      simp [simTree, hq, QTree.eval, QTree.reads, QTree.path, hc, hk]
    · rcases hf : c.find j with _ | v
      · -- cache miss: the simulation probes `j`, or stops if no probe is left.
        cases b with
        | zero =>
          simp only [simTree, hq, hf]
          right
          simp [QTree.reads, QTree.path]
        | succ b =>
          have hchild := ih b (t + 1) (M.step t s (x j)) (c.push (j, x j)) (by omega)
          simp only [simTree, hq, hf]
          have hE : ((QTree.node j
              (simTree M T k b (t + 1) (M.step t s false) (c.push (j, false)))
              (simTree M T k b (t + 1) (M.step t s true) (c.push (j, true)))).eval x) =
              (simTree M T k b (t + 1) (M.step t s (x j)) (c.push (j, x j))).eval x := by
            cases hxj : x j <;> simp [QTree.eval, hxj]
          have hR : ((QTree.node j
              (simTree M T k b (t + 1) (M.step t s false) (c.push (j, false)))
              (simTree M T k b (t + 1) (M.step t s true) (c.push (j, true)))).reads x).length =
              ((simTree M T k b (t + 1) (M.step t s (x j)) (c.push (j, x j))).reads x).length + 1 := by
            cases hxj : x j <;> simp [QTree.reads_node, hxj]
          rw [hE, hR]
          rcases hchild with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [h])
      · -- cache hit: the simulation continues with the cached value.
        have := ih b (t + 1) (M.step t s v) (c.push (j, v)) (by omega)
        simp only [simTree, hq, hf]
        exact this

/-- The boundary state after `e + 1` epochs is the end of the epoch-`e` simulation (budget `q`) started
from the boundary state `run e x`. -/
private theorem run_succ_eq (M : AMachine ι St) (T w q e : ℕ) (x : ι → Bool) :
    (M.cacheEpoch T w q).run (e + 1) x =
      (M.simTree T (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) q
        (((M.cacheEpoch T w q).run e x).1 : ℕ) ((M.cacheEpoch T w q).run e x).2.1
        ((M.cacheEpoch T w q).run e x).2.2).eval x := by
  show ((M.cacheEpoch T w q).tree (e + 1)).eval x = _
  rw [show (M.cacheEpoch T w q).tree (e + 1) =
      ((M.cacheEpoch T w q).tree e).bind ((M.cacheEpoch T w q).epoch e) from rfl, QTree.eval_bind]
  rfl

/-- The bits read by the first `e + 1` epochs: those of the first `e` epochs, then those of epoch `e`. -/
private theorem tree_succ_reads (M : AMachine ι St) (T w q e : ℕ) (x : ι → Bool) :
    ((M.cacheEpoch T w q).tree (e + 1)).reads x =
      ((M.cacheEpoch T w q).tree e).reads x ++
      (M.simTree T (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) q
        (((M.cacheEpoch T w q).run e x).1 : ℕ) ((M.cacheEpoch T w q).run e x).2.1
        ((M.cacheEpoch T w q).run e x).2.2).reads x := by
  show (((M.cacheEpoch T w q).tree e).bind ((M.cacheEpoch T w q).epoch e)).reads x = _
  rw [QTree.reads_bind]
  rfl

theorem epochs_finished [Fintype ι] (M : AMachine ι St) (T w q p : ℕ) (hp : Fintype.card ι < p * q)
    (hF : (M.cacheEpoch T w q).Fresh p) (x : ι → Bool) (B : ℕ) :
    (M.simTree T (T - ((M.cacheEpoch T w q).run p x).1) B ((M.cacheEpoch T w q).run p x).1
      ((M.cacheEpoch T w q).run p x).2.1 ((M.cacheEpoch T w q).run p x).2.2).eval x =
      (M.cacheEpoch T w q).run p x := by
  -- Invariant after `e ≤ p` epochs: the continuation from `run e x` is finished, or `e q` reads were made.
  have key : ∀ e, e ≤ p →
      (∀ b' : ℕ,
        (M.simTree T (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) b' (((M.cacheEpoch T w q).run e x).1 : ℕ)
          ((M.cacheEpoch T w q).run e x).2.1 ((M.cacheEpoch T w q).run e x).2.2).reads x = [] ∧
        (M.simTree T (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) b' (((M.cacheEpoch T w q).run e x).1 : ℕ)
          ((M.cacheEpoch T w q).run e x).2.1 ((M.cacheEpoch T w q).run e x).2.2).eval x =
          (M.cacheEpoch T w q).run e x) ∨
      (((M.cacheEpoch T w q).tree e).reads x).length = e * q := by
    intro e
    induction e with
    | zero =>
      intro _
      right
      simp [EpochMachine.tree, QTree.reads, QTree.path]
    | succ e ih =>
      intro he
      rcases ih (by omega) with hfin | hlen
      · -- finished at `e`: the epoch `e` tree reads nothing and returns `run e x`, so `run (e+1) x = run e x`.
        have heq : (M.cacheEpoch T w q).run (e + 1) x = (M.cacheEpoch T w q).run e x := by
          rw [run_succ_eq]
          exact (hfin q).2
        left
        intro b'
        rw [heq]
        exact hfin b'
      · -- one more epoch: simulation stop on the epoch tree, which has `T - time` steps from time `time`.
        have hT : ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ) +
            (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) = T := by
          have := ((M.cacheEpoch T w q).run e x).1.isLt
          omega
        rcases M.simTree_stop T x (T - ((((M.cacheEpoch T w q).run e x).1 : Fin (T + 1)) : ℕ)) q
          (((M.cacheEpoch T w q).run e x).1 : ℕ) ((M.cacheEpoch T w q).run e x).2.1
          ((M.cacheEpoch T w q).run e x).2.2 hT with hS | hS
        · left
          rw [run_succ_eq]
          exact hS
        · right
          rw [tree_succ_reads, List.length_append, hlen, hS]
          ring
  rcases key p le_rfl with hfin | hlen
  · exact (hfin B).2
  · -- `p q` distinct bits would be read, but there are fewer than `p q` of them.
    have hle : (((M.cacheEpoch T w q).tree p).reads x).length ≤ Fintype.card ι :=
      (hF x).length_le_card
    rw [hlen] at hle
    exact absurd hle (not_le.mpr hp)

end AMachine

end GwExponent.Algebra
