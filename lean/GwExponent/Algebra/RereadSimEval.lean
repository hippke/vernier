-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadCache
import GwExponent.Algebra.FreshTreeBasic

/-!
# The cache simulation computes what the machine computes (package `RereadSimEval`)

Source: REREAD.md Thm 3 proof ("So M' ... computes exactly what M computes. Cut M' after every q probes").

Statements (`simTree M T k b t s c`: at most `k` steps of `M` from time `t`, state `s`, cache `c`, at most `b` probes).
* `QTree.bind_assoc`: `(T.bind f).bind g = T.bind (fun a => (f a).bind g)`.
* `simTree_depth`: depth `≤ b`.
* `simTree_eval_full`: if every cache entry `(j, v)` has `v = x j` and `k ≤ b`, the state of the leaf reached on `x`
  is `((M.unroll t k s).eval x).1`.
* `simTree_bind`: if `t + k = T`, the simulation with budget `b₁ + b₂` is the simulation with budget `b₁` followed by
  the simulation with budget `b₂` from the leaf reached (with the remaining `T - time` steps).
* `cacheEpoch_tree_bind`: the `p` epochs of `cacheEpoch M T w q` followed by a simulation with budget `B` are the
  simulation of all `T` steps with budget `p q + B` from `(0, M.init, empty)`.

Proof plan.
* `QTree.bind_assoc`: induction on the tree (`QTree.bind`).
* `simTree_depth`: induction on `k` generalising `b t s c`; cases of `M.query`, `c.find`, `b` (`QTree.depth`,
  `max_le`, `Nat.succ_le_succ`).
* `simTree_eval_full`: induction on `k` generalising `b t s c`. `k = 0`: both sides `s`. `query = none`: both `s`
  (`AMachine.unroll`). Hit `c.find j = some v`: `v = x j` (`Cache.find_some` + hypothesis), push keeps validity
  (`Cache.push`, `split`), IH with the same `b`. Miss: `b = b' + 1` (since `k + 1 ≤ b`), `QTree.eval` of the node
  selects the child for `x j`; IH with `k ≤ b'`; `M.unroll t (k+1) s` evaluates to the same child
  (`AMachine.unroll`, `QTree.eval`, `cases x j`).
* `simTree_bind`: induction on `k` generalising `t s c b₁`; the five cases as in the docstring of `RereadDefs`:
  `k = 0` (`t = T`; `clampT T T`, `Fin.val`, `Nat.sub_self`), `query = none` (`T - t = k + 1`, unfold once), hit (IH),
  miss with `b₁ = 0` (`zero_add`; the right side is the simulation from `(t, s, c)` itself), miss with `b₁ = b + 1`
  (`Nat.add_right_comm`, `QTree.bind` of a node, IH on both children). Leaves have times `≤ T`, so
  `((clampT T t' : Fin _) : ℕ) = t'` for `t' ≤ T` (`clampT`, `min_eq_left`).
* `cacheEpoch_tree_bind`: induction on `p` generalising `B`. `p = 0`: `EpochMachine.tree`, `QTree.bind` of a leaf,
  `clampT T 0 = 0`. Step: `(p+1) q + B = p q + (q + B)`; IH with `q + B`; inside, `simTree_bind` at each leaf `σ`
  (`σ.1 + (T - σ.1) = T` since `σ.1 ≤ T`, `Fin.is_le`); `QTree.bind_assoc`; `EpochMachine.tree`, `cacheEpoch`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Grafting is associative: `(T ≫ f) ≫ g = T ≫ (fun a => f a ≫ g)`. -/
theorem QTree.bind_assoc {ι α β γ : Type*} (T : QTree ι α) (f : α → QTree ι β) (g : β → QTree ι γ) :
    (T.bind f).bind g = T.bind (fun a => (f a).bind g) := by
  induction T with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp only [QTree.bind, ih₀, ih₁]

/-- `clampT` does not change a time `t ≤ T`. -/
private theorem clampT_val_of_le {T t : ℕ} (h : t ≤ T) : ((clampT T t : Fin (T + 1)) : ℕ) = t := by
  simp [clampT, Nat.min_eq_left h]

/-- Pushing the valid entry `(j, x j)` onto a valid cache gives a valid cache. -/
private theorem push_valid {ι : Type*} {w : ℕ} (x : ι → Bool) (c : Cache ι w) (j : ι) (v : Bool)
    (hc : ∀ i j' v', c i = some (j', v') → v' = x j') (hv : v = x j) :
    ∀ i j' v', (c.push (j, v)) i = some (j', v') → v' = x j' := by
  intro i j' v' h
  simp only [Cache.push] at h
  split_ifs at h with h0
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hv
  · exact hc _ _ _ h

namespace AMachine

variable {ι St : Type*} [DecidableEq ι] {w : ℕ}

/-- No steps left: the simulation is a leaf. -/
private theorem simTree_zero_eq (M : AMachine ι St) (T b t : ℕ) (s : St) (c : Cache ι w) :
    M.simTree T 0 b t s c = QTree.leaf (clampT T t, s, c) := by
  simp [simTree]

/-- `M` halts at time `t`: the simulation stops there. -/
private theorem simTree_succ_none {M : AMachine ι St} {T k b t : ℕ} {s : St} {c : Cache ι w}
    (hq : M.query t s = none) : M.simTree T (k + 1) b t s c = QTree.leaf (clampT T t, s, c) := by
  simp [simTree, hq]

/-- A cache hit: one step, no probe. -/
private theorem simTree_succ_hit {M : AMachine ι St} {T k b t : ℕ} {s : St} {c : Cache ι w} {j : ι}
    {v : Bool} (hq : M.query t s = some j) (hf : c.find j = some v) :
    M.simTree T (k + 1) b t s c = M.simTree T k b (t + 1) (M.step t s v) (c.push (j, v)) := by
  simp [simTree, hq, hf]

/-- A cache miss with no probe left: the simulation stops. -/
private theorem simTree_succ_miss_zero {M : AMachine ι St} {T k t : ℕ} {s : St} {c : Cache ι w} {j : ι}
    (hq : M.query t s = some j) (hf : c.find j = none) :
    M.simTree T (k + 1) 0 t s c = QTree.leaf (clampT T t, s, c) := by
  simp [simTree, hq, hf]

/-- A cache miss with a probe: the node probing `j`, with the two answers. -/
private theorem simTree_succ_miss_succ {M : AMachine ι St} {T k b t : ℕ} {s : St} {c : Cache ι w} {j : ι}
    (hq : M.query t s = some j) (hf : c.find j = none) :
    M.simTree T (k + 1) (b + 1) t s c =
      QTree.node j (M.simTree T k b (t + 1) (M.step t s false) (c.push (j, false)))
        (M.simTree T k b (t + 1) (M.step t s true) (c.push (j, true))) := by
  simp [simTree, hq, hf]

omit [DecidableEq ι] in
/-- Unrolling with no query at read `t`: a halted leaf. -/
private theorem unroll_succ_none {M : AMachine ι St} {t k : ℕ} {s : St} (hq : M.query t s = none) :
    M.unroll t (k + 1) s = QTree.leaf (s, true) := by
  simp [unroll, hq]

omit [DecidableEq ι] in
/-- Unrolling with a query `j` at read `t`: a node. -/
private theorem unroll_succ_some {M : AMachine ι St} {t k : ℕ} {s : St} {j : ι} (hq : M.query t s = some j) :
    M.unroll t (k + 1) s =
      QTree.node j (M.unroll (t + 1) k (M.step t s false)) (M.unroll (t + 1) k (M.step t s true)) := by
  simp [unroll, hq]

theorem simTree_depth (M : AMachine ι St) (T k b t : ℕ) (s : St) (c : Cache ι w) :
    (M.simTree T k b t s c).depth ≤ b := by
  induction k generalizing b t s c with
  | zero => rw [simTree_zero_eq]; simp [QTree.depth]
  | succ k ih =>
    cases hq : M.query t s with
    | none => rw [simTree_succ_none hq]; simp [QTree.depth]
    | some j =>
      cases hf : c.find j with
      | some v => rw [simTree_succ_hit hq hf]; exact ih _ _ _ _
      | none =>
        cases b with
        | zero => rw [simTree_succ_miss_zero hq hf]; simp [QTree.depth]
        | succ b =>
          rw [simTree_succ_miss_succ hq hf]
          have h0 := ih b (t + 1) (M.step t s false) (c.push (j, false))
          have h1 := ih b (t + 1) (M.step t s true) (c.push (j, true))
          simp only [QTree.depth]
          exact Nat.succ_le_succ (max_le h0 h1)

theorem simTree_eval_full (M : AMachine ι St) (T : ℕ) (x : ι → Bool) (k b t : ℕ) (s : St) (c : Cache ι w)
    (hc : ∀ i j v, c i = some (j, v) → v = x j) (hkb : k ≤ b) :
    ((M.simTree T k b t s c).eval x).2.1 = ((M.unroll t k s).eval x).1 := by
  induction k generalizing b t s c with
  | zero => simp [simTree_zero_eq, unroll, QTree.eval]
  | succ k ih =>
    cases hq : M.query t s with
    | none =>
      rw [simTree_succ_none hq, unroll_succ_none hq]
      simp [QTree.eval]
    | some j =>
      cases hf : c.find j with
      | some v =>
        obtain ⟨i, hi⟩ := Cache.find_some c hf
        have hv : v = x j := hc i j v hi
        rw [simTree_succ_hit hq hf, unroll_succ_some hq,
          ih b (t + 1) (M.step t s v) (c.push (j, v)) (push_valid x c j v hc hv) (by omega)]
        subst hv
        cases hxj : x j <;> simp [QTree.eval, hxj]
      | none =>
        cases b with
        | zero => omega
        | succ b =>
          rw [simTree_succ_miss_succ hq hf, unroll_succ_some hq]
          have hk : k ≤ b := by omega
          cases hxj : x j with
          | false =>
            simp only [QTree.eval, hxj, Bool.false_eq_true, ite_false]
            exact ih b (t + 1) (M.step t s false) (c.push (j, false)) (push_valid x c j false hc hxj.symm) hk
          | true =>
            simp only [QTree.eval, hxj, ite_true]
            exact ih b (t + 1) (M.step t s true) (c.push (j, true)) (push_valid x c j true hc hxj.symm) hk

theorem simTree_bind (M : AMachine ι St) (T k b₁ b₂ t : ℕ) (s : St) (c : Cache ι w) (ht : t + k = T) :
    M.simTree T k (b₁ + b₂) t s c =
      (M.simTree T k b₁ t s c).bind (fun σ => M.simTree T (T - σ.1) b₂ σ.1 σ.2.1 σ.2.2) := by
  revert ht
  induction k generalizing b₁ t s c with
  | zero =>
    intro ht
    have h1 : ((clampT T t : Fin (T + 1)) : ℕ) = t := clampT_val_of_le (by omega)
    have h2 : T - t = 0 := by omega
    simp only [simTree_zero_eq, QTree.bind, h1, h2]
  | succ k ih =>
    intro ht
    cases hq : M.query t s with
    | none =>
      have h1 : ((clampT T t : Fin (T + 1)) : ℕ) = t := clampT_val_of_le (by omega)
      have h2 : T - t = k + 1 := by omega
      rw [simTree_succ_none hq, simTree_succ_none hq]
      simp only [QTree.bind, h1, h2]
      rw [simTree_succ_none hq]
    | some j =>
      cases hf : c.find j with
      | some v =>
        rw [simTree_succ_hit hq hf, simTree_succ_hit hq hf]
        exact ih b₁ (t + 1) (M.step t s v) (c.push (j, v)) (by omega)
      | none =>
        cases b₁ with
        | zero =>
          have h1 : ((clampT T t : Fin (T + 1)) : ℕ) = t := clampT_val_of_le (by omega)
          have h2 : T - t = k + 1 := by omega
          rw [Nat.zero_add, simTree_succ_miss_zero hq hf]
          simp only [QTree.bind, h1, h2]
        | succ b =>
          rw [show b + 1 + b₂ = (b + b₂) + 1 by omega, simTree_succ_miss_succ hq hf,
            simTree_succ_miss_succ hq hf]
          simp only [QTree.bind]
          rw [ih b (t + 1) (M.step t s false) (c.push (j, false)) (by omega),
            ih b (t + 1) (M.step t s true) (c.push (j, true)) (by omega)]

theorem cacheEpoch_tree_bind (M : AMachine ι St) (T w q p B : ℕ) :
    ((M.cacheEpoch T w q).tree p).bind (fun σ => M.simTree T (T - σ.1) B σ.1 σ.2.1 σ.2.2) =
      M.simTree T T (p * q + B) 0 M.init Cache.empty := by
  induction p generalizing B with
  | zero =>
    have h0 : ((clampT T 0 : Fin (T + 1)) : ℕ) = 0 := clampT_val_of_le (Nat.zero_le T)
    simp only [EpochMachine.tree, AMachine.cacheEpoch, QTree.bind, h0, Nat.sub_zero, Nat.zero_mul,
      Nat.zero_add]
  | succ p ih =>
    have key : ∀ σ : Fin (T + 1) × St × Cache ι w,
        ((M.cacheEpoch T w q).epoch p σ).bind (fun σ' => M.simTree T (T - σ'.1) B σ'.1 σ'.2.1 σ'.2.2) =
          M.simTree T (T - σ.1) (q + B) σ.1 σ.2.1 σ.2.2 := by
      intro σ
      have := σ.1.isLt
      exact (M.simTree_bind T (T - σ.1) q B σ.1 σ.2.1 σ.2.2 (by omega)).symm
    calc ((M.cacheEpoch T w q).tree (p + 1)).bind (fun σ => M.simTree T (T - σ.1) B σ.1 σ.2.1 σ.2.2)
        = ((M.cacheEpoch T w q).tree p).bind
            (fun a => ((M.cacheEpoch T w q).epoch p a).bind
              (fun σ' => M.simTree T (T - σ'.1) B σ'.1 σ'.2.1 σ'.2.2)) :=
          QTree.bind_assoc _ _ _
      _ = ((M.cacheEpoch T w q).tree p).bind
            (fun σ => M.simTree T (T - σ.1) (q + B) σ.1 σ.2.1 σ.2.2) := by
          congr 1
          funext a
          exact key a
      _ = M.simTree T T (p * q + (q + B)) 0 M.init Cache.empty := ih (q + B)
      _ = M.simTree T T ((p + 1) * q + B) 0 M.init Cache.empty := by
          rw [show (p + 1) * q + B = p * q + (q + B) by ring]

end AMachine

end GwExponent.Algebra
