-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# Fresh laws: grafting is composition of kernels (package `FreshLawBind`)

Source: FRESH.md, proof: "Condition on a feasible state at the start of an epoch ... the epoch's conditional
transition law is exactly that of the computation started from the stated memory with a fresh product input."
In the fresh semantics this is the composition rule for `bind` (pure recursion, no hypothesis); together
with `FreshBridge.freshE_eq_expect` it is the Markov property of the epoch-boundary states.

Statements.
* `law_leaf`: `(leaf a).law μ b = if a = b then 1 else 0`.
* `freshE_leafFun`: `T.freshE μ (fun _ a => g a) = ∑ a, T.law μ a * g a`.
* `law_bind`: `(T.bind f).law μ b = ∑ a, T.law μ a * (f a).law μ b`.
* `nR_bind`: `(T.bind f).nR = T.nR + ∑ a, T.law 0 a * (f a).nR`.
* `law_nonneg` (`|μ| ≤ 1`), `sum_law` (any `μ`): fresh laws are probability vectors.
* `law_ge` (`|μ| ≤ 1/2`): `(1/2)^depth · law₀ ≤ law_μ`, in particular absolute continuity
  `law_μ a = 0 → law₀ a = 0` (`law_abs_cont`).

Proof plan. All by induction on `T` (generalising `g`, `b` where needed), unfolding `freshE`/`law`:
* `law_leaf`: `rfl`/`simp [law, freshE]` (note the order `b = a` in the definition; `eq_comm`).
* `freshE_leafFun`: leaf: `Finset.sum_ite_eq'`; node: the two children's sums and
  `∑ a, (w₀ x₀ a + w₁ x₁ a) g a` (`Finset.sum_add_distrib`, `Finset.mul_sum`, `ring`).
* `law_bind`: induction on `T`: leaf: `law_leaf` and `Finset.sum_ite_eq`; node: `bind` commutes with `node`,
  both sides are the same weighted average (`Finset.sum_add_distrib`, `Finset.mul_sum`).
* `nR_bind`: leaf: `nR (leaf a) = 0` and `law_leaf`; node: `nR (node ..) = 1 + (nR₀ + nR₁)/2`, the law of a node
  under `μ = 0` is `(law t₀ + law t₁)/2` (weights `(1 + 0 * sgn b)/2 = 1/2`), `ring`.
* `law_nonneg`: weights `(1 + μ i sgn b)/2 ≥ 0` for `|μ i| ≤ 1` (`sgn` cases, `abs_le`), `positivity`.
* `sum_law`: `freshE_leafFun` with `g = 1` is not needed; induction: `∑ a, law = w₀ ∑ law₀ + w₁ ∑ law₁ = w₀ + w₁ = 1`
  (`Finset.sum_add_distrib`, `Finset.mul_sum`, `sgn`).
* `law_ge`: node: `(1 + μ i sgn b)/2 ≥ 1/4 = (1/2) (1/2)` and `(1/2)^(max d₀ d₁ + 1) ≤ (1/2) (1/2)^d_b`
  (`pow_le_pow_of_le_one`, `le_max_left/right`), law₀ ≥ 0 (`law_nonneg` with `μ = 0`).
* `law_abs_cont`: `law_ge`, `law_nonneg`, `(1/2)^d > 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α β : Type*}

/-- The law of a node is the weighted average of the laws of its two children. -/
private theorem law_node_eq [DecidableEq α] (μ : ι → ℝ) (i : ι) (t₀ t₁ : QTree ι α) (a : α) :
    (node i t₀ t₁).law μ a =
      (1 + μ i * sgn false) / 2 * t₀.law μ a + (1 + μ i * sgn true) / 2 * t₁.law μ a := by
  rfl

/-- A weighted pair of finite sums: `∑ (w₀ p + w₁ q) r = w₀ ∑ p r + w₁ ∑ q r`. -/
private theorem sum_pair_weight [Fintype α] (w₀ w₁ : ℝ) (p q r : α → ℝ) :
    ∑ a, (w₀ * p a + w₁ * q a) * r a = w₀ * ∑ a, p a * r a + w₁ * ∑ a, q a * r a := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The fresh weight `(1 + m sgn b)/2` is nonnegative when `|m| ≤ 1`. -/
private theorem weight_nonneg (m : ℝ) (hm : |m| ≤ 1) (b : Bool) :
    0 ≤ (1 + m * sgn b) / 2 := by
  have h := abs_le.mp hm
  rcases b with _ | _ <;> simp only [sgn, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith [h.1, h.2]

theorem law_leaf [DecidableEq α] (μ : ι → ℝ) (a b : α) :
    (leaf a : QTree ι α).law μ b = if a = b then 1 else 0 := by
  simp [QTree.law, QTree.freshE]

theorem freshE_leafFun [Fintype α] [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α) (g : α → ℝ) :
    T.freshE μ (fun _ a => g a) = ∑ a, T.law μ a * g a := by
  induction T with
  | leaf a =>
    simp [QTree.freshE, law_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.freshE]
    rw [ih₀, ih₁]
    simp only [law_node_eq]
    rw [sum_pair_weight]

theorem law_bind [Fintype α] [DecidableEq α] [DecidableEq β] (μ : ι → ℝ) (T : QTree ι α)
    (f : α → QTree ι β) (b : β) :
    (T.bind f).law μ b = ∑ a, T.law μ a * (f a).law μ b := by
  induction T with
  | leaf a =>
    simp [QTree.bind, law_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.bind, law_node_eq, ih₀, ih₁]
    rw [sum_pair_weight]

theorem nR_bind [Fintype α] [DecidableEq α] (T : QTree ι α) (f : α → QTree ι β) :
    (T.bind f).nR = T.nR + ∑ a, T.law (fun _ => 0) a * (f a).nR := by
  induction T with
  | leaf a =>
    simp [QTree.bind, QTree.nR, law_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hz : ∀ c, (node i t₀ t₁).law (fun _ => (0 : ℝ)) c =
        1 / 2 * t₀.law (fun _ => 0) c + 1 / 2 * t₁.law (fun _ => 0) c := by
      intro c
      rw [law_node_eq]
      norm_num
    simp only [QTree.bind, QTree.nR, ih₀, ih₁, hz]
    rw [sum_pair_weight]
    ring

theorem law_nonneg [DecidableEq α] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) (T : QTree ι α) (a : α) :
    0 ≤ T.law μ a := by
  induction T with
  | leaf c =>
    rw [law_leaf]
    split_ifs <;> norm_num
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [law_node_eq]
    exact add_nonneg (mul_nonneg (weight_nonneg _ (hμ i) false) ih₀)
      (mul_nonneg (weight_nonneg _ (hμ i) true) ih₁)

theorem sum_law [Fintype α] [DecidableEq α] (μ : ι → ℝ) (T : QTree ι α) :
    ∑ a, T.law μ a = 1 := by
  induction T with
  | leaf c =>
    simp [law_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hs : sgn false + sgn true = 0 := by simp [sgn]
    simp only [law_node_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih₀, ih₁]
    linear_combination (μ i / 2) * hs

theorem law_ge [DecidableEq α] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (T : QTree ι α) (a : α) :
    (1 / 2 : ℝ) ^ T.depth * T.law (fun _ => 0) a ≤ T.law μ a := by
  induction T with
  | leaf c =>
    simp [QTree.depth, law_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hL0 : 0 ≤ t₀.law (fun _ => (0 : ℝ)) a :=
      law_nonneg (fun _ => (0 : ℝ)) (fun _ => by simp) t₀ a
    have hL1 : 0 ≤ t₁.law (fun _ => (0 : ℝ)) a :=
      law_nonneg (fun _ => (0 : ℝ)) (fun _ => by simp) t₁ a
    have hb := abs_le.mp (hμ i)
    have hs0 : sgn false = -1 := by simp [sgn]
    have hs1 : sgn true = 1 := by simp [sgn]
    have hw0 : 1 / 4 ≤ (1 + μ i * sgn false) / 2 := by
      rw [hs0]; linarith [hb.1, hb.2]
    have hw1 : 1 / 4 ≤ (1 + μ i * sgn true) / 2 := by
      rw [hs1]; linarith [hb.1, hb.2]
    -- the mass of the lower bound on each child, with the common factor (1/2)^m
    have hm0 : (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) ≤ (1 / 2) ^ t₀.depth :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    have hm1 : (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) ≤ (1 / 2) ^ t₁.depth :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    have hX0 : 0 ≤ (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₀.law (fun _ => 0) a :=
      mul_nonneg (by positivity) hL0
    have hX1 : 0 ≤ (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₁.law (fun _ => 0) a :=
      mul_nonneg (by positivity) hL1
    have hX0M : (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₀.law (fun _ => 0) a ≤
        t₀.law μ a :=
      (mul_le_mul_of_nonneg_right hm0 hL0).trans ih₀
    have hX1M : (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₁.law (fun _ => 0) a ≤
        t₁.law μ a :=
      (mul_le_mul_of_nonneg_right hm1 hL1).trans ih₁
    have e0 := mul_le_mul hw0 hX0M hX0 (by linarith [hw0])
    have e1 := mul_le_mul hw1 hX1M hX1 (by linarith [hw1])
    have hz0 : (node i t₀ t₁).law (fun _ => (0 : ℝ)) a =
        1 / 2 * t₀.law (fun _ => 0) a + 1 / 2 * t₁.law (fun _ => 0) a := by
      rw [law_node_eq]
      norm_num
    have key : (1 / 2 : ℝ) ^ (max t₀.depth t₁.depth + 1) *
        (node i t₀ t₁).law (fun _ => 0) a =
        1 / 4 * ((1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₀.law (fun _ => 0) a) +
        1 / 4 * ((1 / 2 : ℝ) ^ (max t₀.depth t₁.depth) * t₁.law (fun _ => 0) a) := by
      rw [hz0, pow_succ]
      ring
    rw [QTree.depth, key, law_node_eq]
    linarith [e0, e1]

theorem law_abs_cont [DecidableEq α] (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (T : QTree ι α)
    (a : α) (h : T.law μ a = 0) : T.law (fun _ => 0) a = 0 := by
  have h1 := law_ge μ hμ T a
  have h2 : 0 ≤ T.law (fun _ => (0 : ℝ)) a := law_nonneg (fun _ => (0 : ℝ)) (fun _ => by simp) T a
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ T.depth := by positivity
  rw [h] at h1
  have h3 : (1 / 2 : ℝ) ^ T.depth * T.law (fun _ => 0) a = 0 :=
    le_antisymm h1 (mul_nonneg hpos.le h2)
  exact (mul_eq_zero.mp h3).resolve_left hpos.ne'


end QTree

end GwExponent.Algebra
