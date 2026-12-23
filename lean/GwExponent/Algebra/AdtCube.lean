-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.Walsh
import GwExponent.Streaming.BlockKL

/-!
# Path cost of comparison trees on the cube is trivial (package `AdtCube`, ADT Thm 2.1, barrier)

Source: `ADT.md` sect. 2, Thm 2.1.

Statement. For every `f : {±1}^ι → {0,1}` the tree `cubeTree univ.toList f` (compare every input sign with `0`, in a
fixed order; the leaf reached by `x` determines `x`) computes `f` exactly, with `|ι|` comparisons and no arithmetic
node on every path, and every compared value is an input coordinate (`InputCmpOnly`). Every compared value has null
standard deviation `1` and distance `1` from the threshold (`input_margin`), and any threshold in `(-1, 1]` gives the
same branch (`input_threshold_robust`): robust or randomized thresholds change nothing.
So no hypothesis on the individual computed or compared values can give a superlinear bound on path cost.

Proof plan.
* `sgn_ge_zero_iff`: `0 ≤ sgn b ↔ b = true` (`sgn`, `Bool` cases, `norm_num`).
* `cubeTree_run` (induction on `l`, generalising `g`): with `ov x l k = if k ∈ l then x k else true`,
  `(cubeTree l g).run (sgn ∘ x) vs = g (ov x l)`. Step `i :: l`: `CmpTree.run`, `realI`, `Interp.opd` give the test
  `0 ≤ sgn (x i)`; by `sgn_ge_zero_iff` it selects the branch `x i`; the IH gives `g (update (ov x l) i (x i))`, and
  `update (ov x l) i (x i) = ov x (i :: l)` (`funext`, `Function.update_apply`, `List.mem_cons`, `split_ifs`).
* `cubeTree_cmpCount`: same induction, `= l.length`; `cubeTree_opsCount`: `= 0`; `cubeTree_inputCmpOnly`:
  `InputCmpOnly` by induction (`⟨⟨i, rfl⟩, rfl, ih, ih⟩`).
* `cube_tree_exists`: `l = univ.toList` (`Finset.mem_toList`, `Finset.length_toList`), `ov x l = x`.
* `input_margin`: `nullVar (fun x => sgn (x i)) = 1`: `E₀ sgn = 0`, `E₀ sgn² = 1` (`expect`, `nullLaw`, `prodLaw`; or
  `nullVar_eq_sum_walsh` with the single coefficient `walsh _ {i} = 1`); `|sgn b| = 1` by cases.
* `input_threshold_robust`: cases on `b`, `linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `0 ≤ sgn b` exactly when `b` is `true`. -/
theorem sgn_ge_zero_iff (b : Bool) : (0 : ℝ) ≤ sgn b ↔ b = true := by
  cases b <;> norm_num [sgn]

omit [Fintype ι] in
/-- Replacing the value of `x` at `i` by `x i` itself does not change the restricted assignment
`k ↦ if k ∈ l then x k else true` after adding `i` to `l`. -/
private lemma ov_update_self (x : ι → Bool) (l : List ι) (i : ι) :
    Function.update (fun k => if k ∈ l then x k else true) i (x i)
      = fun k => if k ∈ i :: l then x k else true := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [List.mem_cons, hk]

/-- The tree `cubeTree l g` run on the signs of `x` evaluates `g` on the restriction of `x` to `l`
(other coordinates set to `true`). -/
theorem cubeTree_run (l : List ι) (g : (ι → Bool) → Bool) (x : ι → Bool) (vs : List ℝ) :
    (cubeTree l g).run (fun i => sgn (x i)) vs = g (fun k => if k ∈ l then x k else true) := by
  induction l generalizing g vs with
  | nil => simp [cubeTree, CmpTree.run]
  | cons i l ih =>
    have hb : (0 : ℝ) ≤ sgn (x i) ↔ x i = true := sgn_ge_zero_iff (x i)
    have hopd : ∀ vs : List ℝ, (realI (fun j => sgn (x j))).opd vs (Opd.var i) = sgn (x i) :=
      fun _ => rfl
    simp only [cubeTree, CmpTree.run, hopd]
    rw [ih, ih]
    by_cases hx : x i = true
    · have h1 : (0 : ℝ) ≤ sgn (x i) := hb.2 hx
      rw [if_pos h1, ← ov_update_self x l i, hx]
    · have hf : x i = false := by simpa using hx
      have h1 : ¬ ((0 : ℝ) ≤ sgn (x i)) := by rw [hb]; exact hx
      rw [if_neg h1, ← ov_update_self x l i, hf]

/-- On every input the tree makes exactly `|l|` comparisons. -/
theorem cubeTree_cmpCount (l : List ι) (g : (ι → Bool) → Bool) (x : ι → Bool) (vs : List ℝ) :
    (cubeTree l g).cmpCount (fun i => sgn (x i)) vs = l.length := by
  induction l generalizing g vs with
  | nil => simp [cubeTree, CmpTree.cmpCount]
  | cons i l ih =>
    simp only [cubeTree, CmpTree.cmpCount, realI, Interp.opd]
    split_ifs <;> simp [ih]

/-- The tree has no arithmetic node. -/
theorem cubeTree_opsCount (l : List ι) (g : (ι → Bool) → Bool) (x : ι → Bool) (vs : List ℝ) :
    (cubeTree l g).opsCount (fun i => sgn (x i)) vs = 0 := by
  induction l generalizing g vs with
  | nil => simp [cubeTree, CmpTree.opsCount]
  | cons i l ih =>
    simp only [cubeTree, CmpTree.opsCount, realI, Interp.opd]
    split_ifs <;> simp [ih]

/-- Every comparison of the tree compares an input coordinate with `0`. -/
theorem cubeTree_inputCmpOnly (l : List ι) (g : (ι → Bool) → Bool) : (cubeTree l g).InputCmpOnly := by
  induction l generalizing g with
  | nil => simp [cubeTree, CmpTree.InputCmpOnly]
  | cons i l ih =>
    simp only [cubeTree, CmpTree.InputCmpOnly]
    exact ⟨⟨i, rfl⟩, trivial, ih _, ih _⟩

/-- **ADT Thm 2.1.** Every Boolean function on the cube has a comparison tree with `|ι|` comparisons of input
signs with `0` and no arithmetic on every path. -/
theorem cube_tree_exists (f : (ι → Bool) → Bool) :
    ∃ T : CmpTree ι, T.InputCmpOnly ∧ ∀ x : ι → Bool,
      T.run (fun i => sgn (x i)) [] = f x ∧ T.cmpCount (fun i => sgn (x i)) [] = Fintype.card ι ∧
        T.opsCount (fun i => sgn (x i)) [] = 0 := by
  refine ⟨cubeTree Finset.univ.toList f, cubeTree_inputCmpOnly _ _, fun x => ?_⟩
  have hl : (fun k => if k ∈ (Finset.univ : Finset ι).toList then x k else true) = x := by
    funext k
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [cubeTree_run, hl]
  · rw [cubeTree_cmpCount]
    simp [Finset.length_toList]
  · rw [cubeTree_opsCount]

/-- Each compared value of the tree is an input sign: null standard deviation `1`, distance `1` from `0`. -/
theorem input_margin (i : ι) :
    nullVar (fun x : ι → Bool => sgn (x i)) = 1 ∧ ∀ x : ι → Bool, |sgn (x i) - 0| = 1 := by
  refine ⟨?_, fun x => ?_⟩
  · have hsq : GwExponent.Streaming.expect nullLaw (fun x : ι → Bool => sgn (x i) ^ 2) = 1 := by
      have h := GwExponent.Streaming.BKA.expect_one (ι := ι)
      unfold GwExponent.Streaming.expect at h ⊢
      simpa [GwExponent.Streaming.BKA.sgn_sq] using h
    unfold nullVar
    rw [hsq, GwExponent.Streaming.BKA.expect_sgn_eq_zero i]
    norm_num
  · cases x i <;> norm_num [sgn]

/-- Any threshold in `(-1, 1]` (e.g. a random one) selects the same branch as `0`. -/
theorem input_threshold_robust (b : Bool) {t : ℝ} (ht1 : -1 < t) (ht2 : t ≤ 1) :
    t ≤ sgn b ↔ (0 : ℝ) ≤ sgn b := by
  cases b
  · simp only [sgn, Bool.false_eq_true, ite_false]
    constructor
    · intro h; linarith
    · intro h; norm_num at h
  · simp only [sgn, if_true]
    constructor
    · intro _; norm_num
    · intro _; exact ht2

end GwExponent.Algebra
