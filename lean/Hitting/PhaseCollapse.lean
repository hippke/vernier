-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Correlated-field phase-retrieval collapse: the phase-retrieval collapse of phase-blind template-amplitude programs.

On the real data field, template amplitudes are linear functionals of ONE data vector `x` (real samples).
A PB-TAM program that computes, at one template, every node of a binary merge tree over single-sample base
segments (cost = number of nodes = 2 n - 1 for n samples, `size_add_one`) sees only the powers of these nodes.
We prove that these powers determine `x` on the leaves up to a global sign (`tree_recovers`), provided a generic
non-degeneracy condition holds (`Generic`: no sample is zero and the two halves of every merge are not in
quadrature). Consequently every sign-invariant statistic of the data (every coherent power at every template,
the maximum F-statistic, the Neyman-Pearson likelihood ratio with a symmetric phase prior) is a function of the
2 n - 1 node powers (`collapse`), so the free decision of a PB-TAM program can be the optimal test.

The prefix (caterpillar) tree `prefixTree` is a coherent-prefix program: its nodes are the prefixes [0, k] of
the data at one template, so the collapse program is laminar and aligned.
-/
import Mathlib

namespace PhaseCollapse

open Complex

/-- A binary merge tree: leaves are base nodes on single samples, internal nodes are derived nodes that merge
two stored nodes (at the same template). -/
inductive MTree
  | leaf (t : ℕ)
  | node (l r : MTree)

namespace MTree

/-- Sample indices covered by a node. -/
def leaves : MTree → Set ℕ
  | leaf t => {t}
  | node l r => leaves l ∪ leaves r

/-- Number of nodes (the PB-TAM cost of computing every node of the tree at one template). -/
def size : MTree → ℕ
  | leaf _ => 1
  | node l r => size l + size r + 1

/-- Number of base nodes. -/
def nleaves : MTree → ℕ
  | leaf _ => 1
  | node l r => nleaves l + nleaves r

theorem size_add_one (T : MTree) : T.size + 1 = 2 * T.nleaves := by
  induction T with
  | leaf t => simp [size, nleaves]
  | node l r ihl ihr => simp only [size, nleaves]; omega

/-- Amplitude of a node at template weights `w` (in the application `w t = exp (-i φ(t; θ))`), real data `x`. -/
def amp (w : ℕ → ℂ) (x : ℕ → ℝ) : MTree → ℂ
  | leaf t => (x t : ℂ) * w t
  | node l r => amp w x l + amp w x r

/-- The powers |a|^2 of all nodes of the tree (what a phase-blind controller sees), post-order. -/
def powers (w : ℕ → ℂ) (x : ℕ → ℝ) : MTree → List ℝ
  | leaf t => [normSq (amp w x (leaf t))]
  | node l r => powers w x l ++ powers w x r ++ [normSq (amp w x (node l r))]

theorem powers_length (w : ℕ → ℂ) (x : ℕ → ℝ) (T : MTree) : (powers w x T).length = T.size := by
  induction T with
  | leaf t => simp [powers, size]
  | node l r ihl ihr => simp [powers, size, ihl, ihr] <;> omega

/-- Generic non-degeneracy: template weights nonzero, data nonzero on the leaves, and at every merge the two
halves are not in quadrature. (Under Gaussian noise this fails only on a null set: it is the vanishing of
nonzero polynomials in `x`.) -/
def Generic (w : ℕ → ℂ) (x : ℕ → ℝ) : MTree → Prop
  | leaf t => x t ≠ 0 ∧ w t ≠ 0
  | node l r => Generic w x l ∧ Generic w x r ∧ (amp w x l * (starRingEnd ℂ) (amp w x r)).re ≠ 0

theorem amp_smul (w : ℕ → ℂ) (x y : ℕ → ℝ) (s : ℝ) :
    ∀ T : MTree, (∀ t ∈ T.leaves, y t = s * x t) → amp w y T = (s : ℂ) * amp w x T
  | leaf t, h => by
      have := h t (by simp [leaves])
      simp only [amp, this]; push_cast; ring
  | node l r, h => by
      have hl := amp_smul w x y s l (fun t ht => h t (by simp [leaves, ht]))
      have hr := amp_smul w x y s r (fun t ht => h t (by simp [leaves, ht]))
      simp only [amp, hl, hr]; ring

lemma sign_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

lemma normSq_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) : normSq ((s : ℂ) * z) = normSq z := by
  rw [normSq_mul, normSq_ofReal, sign_sq hs, one_mul]

/-- Key lemma (merge step): if two nodes are known up to signs `s1`, `s2` and the merged power agrees, while the
halves are not in quadrature, then the signs agree. -/
lemma merge_sign {A B : ℂ} {s1 s2 : ℝ} (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (hq : (A * (starRingEnd ℂ) B).re ≠ 0)
    (hp : normSq ((s1 : ℂ) * A + (s2 : ℂ) * B) = normSq (A + B)) : s1 = s2 := by
  rw [normSq_add, normSq_add, normSq_sign_mul h1, normSq_sign_mul h2] at hp
  have hre : ((s1 : ℂ) * A * (starRingEnd ℂ) ((s2 : ℂ) * B)).re = s1 * s2 * (A * (starRingEnd ℂ) B).re := by
    simp only [map_mul, conj_ofReal]
    have : (s1 : ℂ) * A * ((s2 : ℂ) * (starRingEnd ℂ) B) = ((s1 * s2 : ℝ) : ℂ) * (A * (starRingEnd ℂ) B) := by
      push_cast; ring
    rw [this, re_ofReal_mul]
  rw [hre] at hp
  have hss : s1 * s2 = 1 := by
    have : (s1 * s2 - 1) * (A * (starRingEnd ℂ) B).re = 0 := by linear_combination hp / 2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hq
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | (norm_num at hss)

/-- Main theorem: the node powers of one merge tree at one template determine the data on the leaves up to a
global sign. -/
theorem tree_recovers (w : ℕ → ℂ) (x y : ℕ → ℝ) :
    ∀ T : MTree, Generic w x T → powers w x T = powers w y T →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ∈ T.leaves, y t = s * x t
  | leaf t, hg, hp => by
      obtain ⟨hx, hw0⟩ := hg
      simp only [powers, amp, List.cons.injEq, and_true] at hp
      rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal] at hp
      have hw : normSq (w t) ≠ 0 := by rw [Ne, normSq_eq_zero]; exact hw0
      have hsq : y t * y t = x t * x t := by
        have := mul_right_cancel₀ hw hp; linarith
      have : (y t - x t) * (y t + x t) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨1, Or.inl rfl, fun t' ht' => by
          simp only [leaves, Set.mem_singleton_iff] at ht'; subst ht'; linarith⟩
      · exact ⟨-1, Or.inr rfl, fun t' ht' => by
          simp only [leaves, Set.mem_singleton_iff] at ht'; subst ht'; linarith⟩
  | node l r, hg, hp => by
      obtain ⟨hgl, hgr, hq⟩ := hg
      simp only [powers] at hp
      have hlen : (powers w x l ++ powers w x r).length = (powers w y l ++ powers w y r).length := by
        simp [powers_length]
      have hp' := List.append_inj hp hlen
      have hlr := List.append_inj hp'.1 (by simp [powers_length])
      obtain ⟨s1, hs1, e1⟩ := tree_recovers w x y l hgl hlr.1
      obtain ⟨s2, hs2, e2⟩ := tree_recovers w x y r hgr hlr.2
      have hroot : normSq (amp w x (node l r)) = normSq (amp w y (node l r)) := by
        have := hp'.2; simpa using this
      have ayl := amp_smul w x y s1 l e1
      have ayr := amp_smul w x y s2 r e2
      simp only [amp, ayl, ayr] at hroot
      have hs : s1 = s2 := merge_sign hs1 hs2 hq hroot.symm
      subst hs
      exact ⟨s1, hs1, fun t ht => by
        simp only [leaves, Set.mem_union] at ht
        rcases ht with ht | ht
        · exact e1 t ht
        · exact e2 t ht⟩

/-- Every coherent power at every template (any weights `v`) of the root node is determined by the tree powers. -/
theorem tree_determines_power (w v : ℕ → ℂ) (x y : ℕ → ℝ) (T : MTree) (hg : Generic w x T)
    (hp : powers w x T = powers w y T) : normSq (amp v y T) = normSq (amp v x T) := by
  obtain ⟨s, hs, e⟩ := tree_recovers w x y T hg hp
  rw [amp_smul v x y s T e, normSq_sign_mul hs]

/-- Collapse: any statistic of the data that is invariant under a global sign flip of the leaf samples (for
example the maximum over any template bank of the coherent power, or a likelihood ratio with a symmetric phase
prior) is, on generic data, a function of the `T.size` node powers that a phase-blind controller has seen. -/
theorem collapse {β : Type*} [Inhabited β] (w : ℕ → ℂ) (T : MTree) (stat : (ℕ → ℝ) → β)
    (hstat : ∀ x y : ℕ → ℝ, ∀ s : ℝ, (s = 1 ∨ s = -1) → (∀ t ∈ T.leaves, y t = s * x t) → stat y = stat x) :
    ∃ F : List ℝ → β, ∀ x : ℕ → ℝ, Generic w x T → stat x = F (powers w x T) := by
  classical
  refine ⟨fun p => if h : ∃ x', Generic w x' T ∧ powers w x' T = p then stat (Classical.choose h) else default,
    fun x hx => ?_⟩
  have h : ∃ x', Generic w x' T ∧ powers w x' T = powers w x T := ⟨x, hx, rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨hg', hp'⟩ := Classical.choose_spec h
  obtain ⟨s, hs, e⟩ := tree_recovers w (Classical.choose h) x T hg' hp'
  exact hstat _ _ s hs e

/-- The coherent-prefix (caterpillar) tree over samples 0..n: its nodes are the prefixes [0, k]
(a laminar, aligned coherent-prefix program at one template). -/
def prefixTree : ℕ → MTree
  | 0 => leaf 0
  | n + 1 => node (prefixTree n) (leaf (n + 1))

theorem prefixTree_nleaves (n : ℕ) : (prefixTree n).nleaves = n + 1 := by
  induction n with
  | zero => simp [prefixTree, nleaves]
  | succ n ih => simp [prefixTree, nleaves, ih]

theorem prefixTree_size (n : ℕ) : (prefixTree n).size = 2 * n + 1 := by
  have h1 := size_add_one (prefixTree n)
  rw [prefixTree_nleaves] at h1; omega

theorem prefixTree_leaves (n : ℕ) : (prefixTree n).leaves = {t | t ≤ n} := by
  induction n with
  | zero => ext t; simp [prefixTree, leaves]
  | succ n ih =>
      ext t; simp only [prefixTree, leaves, ih, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
      omega

/-- Corollary for the coherent-prefix program on n + 1 samples (2 n + 1 nodes): on generic data its node powers
determine the samples up to a global sign, hence the coherent power at every template. -/
theorem prefix_collapse (w v : ℕ → ℂ) (n : ℕ) (x y : ℕ → ℝ) (hg : Generic w x (prefixTree n))
    (hp : powers w x (prefixTree n) = powers w y (prefixTree n)) :
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ≤ n, y t = s * x t) ∧
      normSq (amp v y (prefixTree n)) = normSq (amp v x (prefixTree n)) := by
  refine ⟨?_, tree_determines_power w v x y _ hg hp⟩
  obtain ⟨s, hs, e⟩ := tree_recovers w x y _ hg hp
  exact ⟨s, hs, fun t ht => e t (by rw [prefixTree_leaves]; exact ht)⟩

/-- Non-vacuity: a concrete generic instance (two samples, unit weights). -/
example : Generic (fun _ => (1 : ℂ)) (fun _ => (1 : ℝ)) (prefixTree 1) := by
  norm_num [Generic, prefixTree, amp]

end MTree

end PhaseCollapse
