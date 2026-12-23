-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshUnroll

/-!
# Horizons of read-once runs (package `FreshHorizon`)

Source: FRESH.md, last paragraph: "for a read-once run use `p ≤ ⌈2n/q⌉ + 1`". A read-once machine reads at most
`|ι| = 2n` bits, so any horizon `T` can be replaced by `T₀ = min T |ι|` and the machine stopped there (`cut`), after
which the run has `⌈T₀/q⌉` epochs of `q` reads. This package supplies the bookkeeping.

Statements (`M : AMachine ι St`).
* `unroll_reads_prefix`: `k ≤ k' → (M.unroll r k s).reads x <+: (M.unroll r k' s).reads x`.
* `readOnce_mono`: `M.ReadOnce T → k ≤ T → M.ReadOnce k`.
* `unroll_reads_length_of_not_halted`: if the run did not halt (`.2 = false`) it read exactly `k` bits.
* `unroll_eval_of_reads_nil`: a run that reads nothing keeps its state.
* `state_stable`: `M.ReadOnce T → |ι| ≤ k → k ≤ T → M.state k x = M.state T x`.
* `cut_reads`, `cut_eval`: for `r ≤ T₀`, the cut machine from read number `r` behaves like `M` for
  `min k (T₀ - r)` steps (reads and final state).
* `cut_readOnce`: `M.ReadOnce T → T₀ ≤ T → (M.cut T₀).ReadOnce K` for every `K`.
* `cut_acc`: `M.ReadOnce T → min T |ι| ≤ K → (M.cut (min T |ι|)).acc K = M.acc T`.

Proof plan.
* `unroll_reads_prefix`: induction on `k` generalising `r, s, k'`; `k' = k'' + 1` for `k ≥ 1`; case on `query`;
  `QTree.reads_node`, `List.cons_prefix_cons` (`List.prefix_cons_inj`), `List.nil_prefix`.
* `readOnce_mono`: `List.Nodup.sublist` with `List.IsPrefix.sublist`.
* `unroll_reads_length_of_not_halted`, `unroll_eval_of_reads_nil`: induction on `k`, case on `query`
  (`QTree.eval`, `QTree.reads_node`, `split_ifs`).
* `state_stable`: `AMachine.unroll_add` with `k₁ = k`, `k₂ = T - k` (`Nat.add_sub_cancel'`); `QTree.reads_bind`,
  `QTree.eval_bind`. If the `k`-run halted the continuation is a leaf. Otherwise its reads have length `k ≥ |ι|`;
  the whole list is nodup so has length `≤ |ι|` (`List.Nodup.length_le_card`), hence the continuation reads `[]`,
  and `unroll_eval_of_reads_nil`.
* `cut_reads`, `cut_eval`: induction on `k` generalising `r, s`; `AMachine.cut`'s query is `M.query r s` for
  `r < T₀` and `none` at `r = T₀` (then both sides are leaves: `min k 0 = 0`); `min (k+1) (T₀ - r) =
  min k (T₀ - (r+1)) + 1` for `r < T₀` (`omega`).
* `cut_readOnce`: `cut_reads` at `r = 0` and `readOnce_mono` (`min K T₀ ≤ T`).
* `cut_acc`: `cut_eval` at `r = 0`, `min K T₀ = T₀`; if `T₀ = T` done, otherwise `T₀ = |ι| ≤ T` and
  `state_stable`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace AMachine

variable {ι St : Type*}

theorem unroll_reads_prefix (M : AMachine ι St) (x : ι → Bool) (r : ℕ) {k k' : ℕ} (h : k ≤ k')
    (s : St) : (M.unroll r k s).reads x <+: (M.unroll r k' s).reads x := by
  induction k generalizing r s k' with
  | zero => simp [unroll, QTree.reads, QTree.path]
  | succ k ih =>
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    have hk : k ≤ k'' := by omega
    cases hq : M.query r s with
    | none => simp [unroll, hq, QTree.reads, QTree.path]
    | some i =>
      simp only [unroll, hq, QTree.reads_node]
      split_ifs
      · simp only [List.cons_prefix_cons, true_and]
        exact ih (r + 1) hk (M.step r s true)
      · simp only [List.cons_prefix_cons, true_and]
        exact ih (r + 1) hk (M.step r s false)

theorem readOnce_mono (M : AMachine ι St) {T k : ℕ} (hM : M.ReadOnce T) (hk : k ≤ T) :
    M.ReadOnce k := by
  intro x
  exact List.Nodup.sublist (unroll_reads_prefix M x 0 hk M.init).sublist (hM x)

theorem unroll_reads_length_of_not_halted (M : AMachine ι St) (x : ι → Bool) (r k : ℕ) (s : St)
    (h : ((M.unroll r k s).eval x).2 = false) : ((M.unroll r k s).reads x).length = k := by
  induction k generalizing r s with
  | zero => simp [unroll, QTree.reads, QTree.path]
  | succ k ih =>
    cases hq : M.query r s with
    | none => simp [unroll, hq, QTree.eval] at h
    | some i =>
      simp only [unroll, hq, QTree.reads_node, QTree.eval] at h ⊢
      split_ifs at h ⊢
      · rw [List.length_cons, ih (r + 1) (M.step r s true) h]
      · rw [List.length_cons, ih (r + 1) (M.step r s false) h]

theorem unroll_eval_of_reads_nil (M : AMachine ι St) (x : ι → Bool) (r k : ℕ) (s : St)
    (h : (M.unroll r k s).reads x = []) : ((M.unroll r k s).eval x).1 = s := by
  induction k generalizing r s with
  | zero => simp [unroll, QTree.eval]
  | succ k ih =>
    cases hq : M.query r s with
    | none => simp [unroll, hq, QTree.eval]
    | some i => simp [unroll, hq, QTree.reads_node] at h

theorem state_stable [Fintype ι] (M : AMachine ι St) {T k : ℕ} (hM : M.ReadOnce T)
    (hk : Fintype.card ι ≤ k) (hkT : k ≤ T) (x : ι → Bool) : M.state k x = M.state T x := by
  have hU := M.unroll_add 0 k (T - k) M.init
  rw [show k + (T - k) = T by omega, zero_add] at hU
  have hN := hM x
  unfold AMachine.state
  rw [hU, QTree.eval_bind]
  cases hb : ((M.unroll 0 k M.init).eval x).2
  · have hlen := M.unroll_reads_length_of_not_halted x 0 k M.init hb
    have hN' := hN
    rw [hU, QTree.reads_bind] at hN'
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hN'
    have hle := hN'.length_le_card
    rw [List.length_append, hlen] at hle
    have hB : ((M.unroll k (T - k) ((M.unroll 0 k M.init).eval x).1).reads x).length = 0 := by
      omega
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (unroll_eval_of_reads_nil M x k (T - k) _ (List.length_eq_zero_iff.1 hB)).symm
  · simp [QTree.eval]

theorem cut_reads (M : AMachine ι St) (T₀ : ℕ) (x : ι → Bool) (k r : ℕ) (hr : r ≤ T₀) (s : St) :
    ((M.cut T₀).unroll r k s).reads x = (M.unroll r (min k (T₀ - r)) s).reads x := by
  induction k generalizing r s with
  | zero => simp [unroll, QTree.reads, QTree.path]
  | succ k ih =>
    by_cases hlt : r < T₀
    · have hm : min (k + 1) (T₀ - r) = min k (T₀ - (r + 1)) + 1 := by omega
      rw [hm]
      cases hq : M.query r s with
      | none => simp [unroll, cut, hq, hlt, QTree.reads, QTree.path]
      | some i =>
        simp only [unroll, cut, hq, hlt, ite_true, QTree.reads_node]
        split_ifs
        · exact congrArg (i :: ·) (ih (r + 1) (by omega) (M.step r s true))
        · exact congrArg (i :: ·) (ih (r + 1) (by omega) (M.step r s false))
    · have hreq : r = T₀ := by omega
      subst hreq
      have hm : min (k + 1) (r - r) = 0 := by simp
      rw [hm]
      simp [unroll, cut, QTree.reads, QTree.path]

theorem cut_eval (M : AMachine ι St) (T₀ : ℕ) (x : ι → Bool) (k r : ℕ) (hr : r ≤ T₀) (s : St) :
    (((M.cut T₀).unroll r k s).eval x).1 = ((M.unroll r (min k (T₀ - r)) s).eval x).1 := by
  induction k generalizing r s with
  | zero => simp [unroll, QTree.eval]
  | succ k ih =>
    by_cases hlt : r < T₀
    · have hm : min (k + 1) (T₀ - r) = min k (T₀ - (r + 1)) + 1 := by omega
      rw [hm]
      cases hq : M.query r s with
      | none => simp [unroll, cut, hq, hlt, QTree.eval]
      | some i =>
        simp only [unroll, cut, hq, hlt, ite_true, QTree.eval]
        split_ifs
        · exact ih (r + 1) (by omega) (M.step r s true)
        · exact ih (r + 1) (by omega) (M.step r s false)
    · have hreq : r = T₀ := by omega
      subst hreq
      have hm : min (k + 1) (r - r) = 0 := by simp
      rw [hm]
      simp [unroll, cut, QTree.eval]

theorem cut_readOnce (M : AMachine ι St) {T T₀ : ℕ} (hM : M.ReadOnce T) (hT₀ : T₀ ≤ T) (K : ℕ) :
    (M.cut T₀).ReadOnce K := by
  intro x
  have h := readOnce_mono M hM (k := min K (T₀ - 0)) (by omega) x
  change (((M.cut T₀).unroll 0 K M.init).reads x).Nodup
  rw [cut_reads M T₀ x K 0 (Nat.zero_le _) M.init]
  exact h

theorem cut_acc [Fintype ι] (M : AMachine ι St) {T K : ℕ} (hM : M.ReadOnce T)
    (hK : min T (Fintype.card ι) ≤ K) : (M.cut (min T (Fintype.card ι))).acc K = M.acc T := by
  funext x
  have hcut := cut_eval M (min T (Fintype.card ι)) x K 0 (Nat.zero_le _) M.init
  rw [Nat.sub_zero, min_eq_right hK] at hcut
  have hkey : M.state (min T (Fintype.card ι)) x = M.state T x := by
    rcases le_total (Fintype.card ι) T with h | h
    · exact state_stable M hM (k := min T (Fintype.card ι)) (by omega) (by omega) x
    · rw [min_eq_left h]
  have hs : (M.cut (min T (Fintype.card ι))).state K x = M.state T x := by
    unfold AMachine.state
    exact hcut.trans hkey
  unfold AMachine.acc
  rw [hs]
  rfl

end AMachine

end GwExponent.Algebra
