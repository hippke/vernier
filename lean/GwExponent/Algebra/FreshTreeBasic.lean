-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshDefs

/-!
# Decision trees: paths, reads, grafting (package `FreshTreeBasic`)

Source: FRESH.md, proof, first paragraph ("every future adaptive probe ... sees a fresh independent sign
... even conditional on the whole past: no earlier read used that index"). This package contains the
combinatorics of paths that makes this precise.

Statements.
* `reads_node`, `path_snd`: unfolding; the answers recorded on the path of `x` are `x j`.
* `reads_length_le_depth`: at most `depth` reads on any input.
* `path_congr`, `eval_congr`: the path (and the output) only depend on the bits read.
* `eval_update_of_not_mem`, `path_update_of_not_mem`, `mem_reads_update_iff`: flipping an unread bit changes
  nothing; whether `j` is read does not depend on `x j`.
* `nodup_children`: if no index is read twice below `node i t₀ t₁` (on any input), the same holds for
  `t₀` and `t₁`, and `i` is never read in `t₀`, `t₁` (on any input, not only on inputs that reach them).
* `eval_bind`, `path_bind`, `reads_bind`: grafting concatenates paths.
* `nodup_bind_left`, `nodup_bind_right`: if `T.bind f` never re-reads, neither does `T`, and neither does
  `f a` for every *reachable* leaf value `a = T.eval x₀` (on every input `y`, reachable or not).
* `nR_nonneg`.

Proof plan.
* `reads_node`, `path_snd`, `reads_length_le_depth`, `eval_bind`, `path_bind`, `reads_bind`, `nR_nonneg`:
  induction on `T` (`simp [QTree.path, QTree.reads, QTree.eval, QTree.bind]`, `split_ifs`,
  `List.map_append`; for the depth use `le_max_left/right`, `Nat.succ_le_succ`; for `nR` `positivity`).
* `path_congr` (hypothesis `∀ j ∈ T.reads x, x j = y j`, conclusion `T.path y = T.path x`): induction on `T`;
  at `node i t₀ t₁` first `x i = y i` (head of the reads list), then rewrite the `if` and apply the IH to the
  chosen child (its reads are the tail). `eval_congr` the same way (or from `path_congr` and an induction).
* `eval_update_of_not_mem`, `path_update_of_not_mem`: `path_congr`/`eval_congr` with
  `Function.update_of_ne` (`j ∉ T.reads x`, so every read index `k ≠ j`); symmetric use for the other direction.
* `mem_reads_update_iff`: if `j ∉ T.reads x` then `T.reads (update x j b) = T.reads x` by
  `path_update_of_not_mem`; conversely if `j ∉ T.reads (update x j b)` apply the same lemma to
  `x' = update x j b` (note `update x' j (x j) = x`). Contrapose both directions.
* `nodup_children`: `List.nodup_cons` on `reads_node`; for inputs `x` with `x i ≠ b` use
  `x' = Function.update x i b`, which reaches `t_b`; `i ∉ t_b.reads x'` and `t_b.reads x' = t_b.reads x`
  by `path_update_of_not_mem` (applied at `x'`, using `i ∉ t_b.reads x'`, and `update x' i (x i) = x`).
* `nodup_bind_left`: `reads_bind` and `List.Nodup.sublist` (`List.sublist_append_left`).
* `nodup_bind_right`: let `J = T.reads x₀`, `y' j = if j ∈ J then x₀ j else y j`. `path_congr` gives
  `T.path y' = T.path x₀`, hence `T.eval y' = T.eval x₀` (`eval_congr`). Nodup of
  `(T.bind f).reads y' = J ++ (f (T.eval x₀)).reads y'` (`reads_bind`, `List.nodup_append`) gives that
  `(f a).reads y'` is nodup and disjoint from `J`. Then `path_congr` (the reads of `f a` on `y'` avoid `J`,
  where `y'` and `y` agree) gives `(f a).reads y = (f a).reads y'`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α β : Type*}

theorem reads_node (x : ι → Bool) (i : ι) (t₀ t₁ : QTree ι α) :
    (node i t₀ t₁).reads x = i :: (if x i then t₁.reads x else t₀.reads x) := by
  by_cases h : x i = true <;> simp [QTree.reads, QTree.path, h]

theorem path_snd (x : ι → Bool) (T : QTree ι α) : ∀ jb ∈ T.path x, jb.2 = x jb.1 := by
  induction T with
  | leaf a => intro jb hjb; simp [QTree.path] at hjb
  | node i t₀ t₁ ih₀ ih₁ =>
    intro jb hjb
    simp only [QTree.path] at hjb
    rcases List.mem_cons.1 hjb with h | h
    · subst h; rfl
    · split_ifs at h
      · exact ih₁ jb h
      · exact ih₀ jb h

theorem reads_length_le_depth (x : ι → Bool) (T : QTree ι α) : (T.reads x).length ≤ T.depth := by
  induction T with
  | leaf a => simp [QTree.reads, QTree.path, QTree.depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [reads_node, List.length_cons]
    simp only [QTree.depth]
    have hm0 := le_max_left (QTree.depth t₀) (QTree.depth t₁)
    have hm1 := le_max_right (QTree.depth t₀) (QTree.depth t₁)
    split_ifs
    · omega
    · omega

theorem path_congr (T : QTree ι α) (x y : ι → Bool) (h : ∀ j ∈ T.reads x, x j = y j) :
    T.path y = T.path x := by
  induction T with
  | leaf a => simp [QTree.path]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : x i = y i := h i (by simp [reads_node])
    simp only [QTree.path, ← hi]
    split_ifs with hxi
    · rw [ih₁ (fun j hj => h j (by simp [reads_node, hxi, hj]))]
    · rw [ih₀ (fun j hj => h j (by simp [reads_node, hxi, hj]))]

theorem eval_congr (T : QTree ι α) (x y : ι → Bool) (h : ∀ j ∈ T.reads x, x j = y j) :
    T.eval y = T.eval x := by
  induction T with
  | leaf a => simp [QTree.eval]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : x i = y i := h i (by simp [reads_node])
    simp only [QTree.eval, ← hi]
    split_ifs with hxi
    · exact ih₁ (fun j hj => h j (by simp [reads_node, hxi, hj]))
    · exact ih₀ (fun j hj => h j (by simp [reads_node, hxi, hj]))

theorem eval_update_of_not_mem [DecidableEq ι] (T : QTree ι α) (x : ι → Bool) (j : ι) (b : Bool)
    (hj : j ∉ T.reads x) : T.eval (Function.update x j b) = T.eval x := by
  apply eval_congr
  intro k hk
  have hne : k ≠ j := fun e => hj (by rw [← e]; exact hk)
  rw [Function.update_apply, if_neg hne]

theorem path_update_of_not_mem [DecidableEq ι] (T : QTree ι α) (x : ι → Bool) (j : ι) (b : Bool)
    (hj : j ∉ T.reads x) : T.path (Function.update x j b) = T.path x := by
  apply path_congr
  intro k hk
  have hne : k ≠ j := fun e => hj (by rw [← e]; exact hk)
  rw [Function.update_apply, if_neg hne]

theorem mem_reads_update_iff [DecidableEq ι] (T : QTree ι α) (x : ι → Bool) (j : ι) (b : Bool) :
    j ∈ T.reads (Function.update x j b) ↔ j ∈ T.reads x := by
  constructor
  · intro h'
    by_contra hj
    have hr : T.reads (Function.update x j b) = T.reads x := by
      simp only [QTree.reads, path_update_of_not_mem T x j b hj]
    rw [hr] at h'
    exact hj h'
  · intro hj
    by_contra h'
    have hx : Function.update (Function.update x j b) j (x j) = x := by
      rw [Function.update_idem, Function.update_eq_self]
    have hr : T.reads (Function.update (Function.update x j b) j (x j)) =
        T.reads (Function.update x j b) := by
      simp only [QTree.reads, path_update_of_not_mem T (Function.update x j b) j (x j) h']
    rw [hx] at hr
    exact h' (by rw [← hr]; exact hj)

theorem nodup_children [DecidableEq ι] {i : ι} {t₀ t₁ : QTree ι α}
    (h : ∀ x, ((node i t₀ t₁).reads x).Nodup) :
    (∀ x, (t₀.reads x).Nodup) ∧ (∀ x, (t₁.reads x).Nodup) ∧
      (∀ x, i ∉ t₀.reads x) ∧ (∀ x, i ∉ t₁.reads x) := by
  have hsel : ∀ x, (if x i then t₁.reads x else t₀.reads x).Nodup ∧
      i ∉ (if x i then t₁.reads x else t₀.reads x) := by
    intro x
    have hx := h x
    rw [reads_node, List.nodup_cons] at hx
    exact ⟨hx.2, hx.1⟩
  have transfer : ∀ (T : QTree ι α) (b : Bool),
      (∀ x, x i = b → (T.reads x).Nodup ∧ i ∉ T.reads x) →
      ∀ x, (T.reads x).Nodup ∧ i ∉ T.reads x := by
    intro T b hT x
    have hx' := hT (Function.update x i b) (by simp)
    have hr : T.reads (Function.update x i b) = T.reads x := by
      have hp := path_update_of_not_mem T (Function.update x i b) i (x i) hx'.2
      rw [Function.update_idem, Function.update_eq_self] at hp
      simp only [QTree.reads, hp]
    rw [hr] at hx'
    exact hx'
  have hsel0 : ∀ x, x i = false → (t₀.reads x).Nodup ∧ i ∉ t₀.reads x := by
    intro x hx
    have hc : ¬ (x i = true) := by simp [hx]
    have := hsel x
    rw [if_neg hc] at this
    exact this
  have hsel1 : ∀ x, x i = true → (t₁.reads x).Nodup ∧ i ∉ t₁.reads x := by
    intro x hx
    have := hsel x
    rw [if_pos hx] at this
    exact this
  have h0 := transfer t₀ false hsel0
  have h1 := transfer t₁ true hsel1
  exact ⟨fun x => (h0 x).1, fun x => (h1 x).1, fun x => (h0 x).2, fun x => (h1 x).2⟩

theorem eval_bind (T : QTree ι α) (f : α → QTree ι β) (x : ι → Bool) :
    (T.bind f).eval x = (f (T.eval x)).eval x := by
  induction T with
  | leaf a => simp [QTree.bind, QTree.eval]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.bind, QTree.eval]
    split_ifs with hxi
    · exact ih₁
    · exact ih₀

theorem path_bind (T : QTree ι α) (f : α → QTree ι β) (x : ι → Bool) :
    (T.bind f).path x = T.path x ++ (f (T.eval x)).path x := by
  induction T with
  | leaf a => simp [QTree.bind, QTree.path, QTree.eval]
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hxi : x i = true
    · simp [QTree.bind, QTree.path, QTree.eval, hxi, ih₁]
    · simp [QTree.bind, QTree.path, QTree.eval, hxi, ih₀]

theorem reads_bind (T : QTree ι α) (f : α → QTree ι β) (x : ι → Bool) :
    (T.bind f).reads x = T.reads x ++ (f (T.eval x)).reads x := by
  simp only [QTree.reads, path_bind, List.map_append]

theorem nodup_bind_left (T : QTree ι α) (f : α → QTree ι β)
    (h : ∀ x, ((T.bind f).reads x).Nodup) : ∀ x, (T.reads x).Nodup := by
  intro x
  have hx := h x
  rw [reads_bind] at hx
  exact (List.sublist_append_left _ _).nodup hx

theorem nodup_bind_right [DecidableEq ι] (T : QTree ι α) (f : α → QTree ι β)
    (h : ∀ x, ((T.bind f).reads x).Nodup) (x₀ : ι → Bool) :
    ∀ y, ((f (T.eval x₀)).reads y).Nodup := by
  intro y
  obtain ⟨y', hy'⟩ : ∃ y' : ι → Bool, ∀ j, y' j = if j ∈ T.reads x₀ then x₀ j else y j :=
    ⟨fun j => if j ∈ T.reads x₀ then x₀ j else y j, fun j => rfl⟩
  have hy'' : ∀ j ∈ T.reads x₀, x₀ j = y' j := fun j hj => by rw [hy' j, if_pos hj]
  have hTp : T.path y' = T.path x₀ := path_congr T x₀ y' hy''
  have hTr : T.reads y' = T.reads x₀ := by simp only [QTree.reads, hTp]
  have hTe : T.eval y' = T.eval x₀ := eval_congr T x₀ y' hy''
  have hnd := h y'
  rw [reads_bind, hTr, hTe] at hnd
  have hnd' := List.nodup_append.1 hnd
  have hR : ((f (T.eval x₀)).reads y').Nodup := hnd'.2.1
  have hdisj : ∀ j ∈ T.reads x₀, j ∉ (f (T.eval x₀)).reads y' :=
    fun j hj hjR => hnd'.2.2 j hj j hjR rfl
  have hyR : ∀ j ∈ (f (T.eval x₀)).reads y', y' j = y j := fun j hj => by
    rw [hy' j, if_neg (fun hjJ => hdisj j hjJ hj)]
  have hpath : (f (T.eval x₀)).path y = (f (T.eval x₀)).path y' := path_congr _ y' y hyR
  have hrd : (f (T.eval x₀)).reads y = (f (T.eval x₀)).reads y' := by
    simp only [QTree.reads, hpath]
  rw [hrd]
  exact hR

theorem nR_nonneg (T : QTree ι α) : 0 ≤ T.nR := by
  induction T with
  | leaf a => simp [QTree.nR]
  | node _ t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.nR]
    linarith

end QTree

end GwExponent.Algebra
