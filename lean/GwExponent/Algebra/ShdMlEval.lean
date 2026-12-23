-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs
import GwExponent.Algebra.ShdMlAff

/-!
# Shd package: Lemma M (sign side) via vertex interpolation of functions affine in each coordinate

## functions affine in each coordinate are determined by their vertex values

Statements.
* `affineEach_sub`: `AffineEach` is closed under differences.
* `affineEach_comb`: if `AffineEach F`, then `F (update y a t) = (1+t)/2 F(update y a 1) + (1-t)/2 F(update y a (-1))`.
* `affineEach_vanish`: if `AffineEach G` and `G` vanishes at every vertex `sgn ∘ x`, then `G ≡ 0`.

Proof plan (about 120 lines).
* `affineEach_sub`: from the witnesses `(α, β)`, `(α', β')` take `(α - α', β - β')`; `ring`.
* `affineEach_comb`: obtain `α β` for `(y, a)`; rewrite the three values; `ring`.
* `affineEach_vanish`: prove by `Finset.induction_on` the claim
  `P s : ∀ y, (∀ i ∉ s, y i = 1 ∨ y i = -1) → G y = 0`.
  - `s = ∅`: every `y i = ±1`; put `x i := decide (y i = 1)`; then `y = fun i => sgn (x i)` (`funext`, case split,
    `sgn`), and use the hypothesis.
  - `insert a s` (`a ∉ s`): by `affineEach_comb`, `G y` is a combination of `G (update y a 1)` and
    `G (update y a (-1))`; both satisfy the hypothesis of `P s` (for `i ∉ s`: `i = a` gives `±1` by
    `Function.update_self`, `i ≠ a` gives `i ∉ insert a s` and `Function.update_of_ne`). So both vanish.
  - Conclude with `P univ` (the hypothesis is vacuous).

## Lemma M (sign side): the sign-model mean of a multilinear function is its value at the mean

Statements.
* `affineEach_mlExt`: `AffineEach (mlExt f)` for every cube function `f`.
* `mlExt_eval_of_affineEach`: if `AffineEach F`, then `mlExt (fun x => F (sgn ∘ x)) y = F y` for every real `y`
  (SHARED.md Lemma M: `E_mu p(X) = p(mu)`; no condition `|mu| ≤ 1` is needed for the identity).

Proof plan (about 50 lines).
* `affineEach_mlExt`: witnesses `α = (u₊ + u₋)/2`, `β = (u₊ - u₋)/2` with `u± = mlExt f (update y a (±1))`;
  `mlExt_update_affine`; `ring`.
* `mlExt_eval_of_affineEach`: `G y := F y - mlExt (F ∘ sgn) y` is `AffineEach` (`affineEach_sub`, `affineEach_mlExt`)
  and vanishes at the vertices (`mlExt_vertex`); `affineEach_vanish`; `sub_eq_zero`.
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Differences of functions affine in each coordinate are affine in each coordinate. -/
theorem affineEach_sub {F G : (κ → ℝ) → ℝ} (hF : AffineEach F) (hG : AffineEach G) :
    AffineEach (fun y => F y - G y) := by
  intro y a
  obtain ⟨α, β, hF'⟩ := hF y a
  obtain ⟨α', β', hG'⟩ := hG y a
  refine ⟨α - α', β - β', fun t => ?_⟩
  simp only [hF' t, hG' t]
  ring

/-- Affine interpolation between the two vertex values in coordinate `a`. -/
theorem affineEach_comb {F : (κ → ℝ) → ℝ} (hF : AffineEach F) (y : κ → ℝ) (a : κ) (t : ℝ) :
    F (Function.update y a t) =
      (1 + t) / 2 * F (Function.update y a 1) + (1 - t) / 2 * F (Function.update y a (-1)) := by
  obtain ⟨α, β, h⟩ := hF y a
  rw [h t, h 1, h (-1)]
  ring

/-- A function affine in each coordinate that vanishes on all sign vertices vanishes everywhere. -/
theorem affineEach_vanish {G : (κ → ℝ) → ℝ} (hG : AffineEach G)
    (h0 : ∀ x : κ → Bool, G (fun i => sgn (x i)) = 0) (y : κ → ℝ) : G y = 0 := by
  -- claim: `G` vanishes on every `y` whose coordinates outside `s` are `±1`, by induction on `s`
  have key : ∀ s : Finset κ, ∀ y : κ → ℝ, (∀ i ∉ s, y i = 1 ∨ y i = -1) → G y = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      have hyx : y = fun i => sgn (decide (y i = 1)) := by
        funext i
        rcases hy i (by simp) with h | h
        · simp [h, sgn]
        · simp [h, sgn]
      rw [hyx]
      exact h0 _
    | @insert a s ha ih =>
      intro y hy
      -- values of `G` at the two vertices in coordinate `a`
      have hcase : ∀ t : ℝ, (t = 1 ∨ t = -1) → G (Function.update y a t) = 0 := by
        intro t ht
        apply ih
        intro i hi
        by_cases hia : i = a
        · subst hia
          simp only [Function.update_self]
          exact ht
        · rw [Function.update_of_ne hia]
          exact hy i (by simp [hia, hi])
      have hy' := affineEach_comb hG y a (y a)
      rw [Function.update_eq_self] at hy'
      rw [hy', hcase 1 (Or.inl rfl), hcase (-1) (Or.inr rfl)]
      ring
  exact key Finset.univ y (fun i hi => absurd (Finset.mem_univ i) hi)

end GwExponent.Algebra

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The sign-model mean of any cube function is affine in each coordinate. -/
theorem affineEach_mlExt (f : (κ → Bool) → ℝ) : AffineEach (mlExt f) := by
  intro y a
  refine ⟨(mlExt f (Function.update y a 1) + mlExt f (Function.update y a (-1))) / 2,
    (mlExt f (Function.update y a 1) - mlExt f (Function.update y a (-1))) / 2, fun t => ?_⟩
  rw [mlExt_update_affine f y a t]
  ring

/-- Lemma M (sign side): the sign-model mean of `x ↦ F(sgn x)` at `y` is `F y` for `F` affine in each coordinate. -/
theorem mlExt_eval_of_affineEach {F : (κ → ℝ) → ℝ} (hF : AffineEach F) (y : κ → ℝ) :
    mlExt (fun x => F (fun i => sgn (x i))) y = F y := by
  have hG : AffineEach (fun z => F z - mlExt (fun x => F (fun i => sgn (x i))) z) :=
    affineEach_sub hF (affineEach_mlExt _)
  have h0 : ∀ x : κ → Bool,
      (fun z => F z - mlExt (fun x => F (fun i => sgn (x i))) z) (fun i => sgn (x i)) = 0 := by
    intro x
    simp only [mlExt_vertex, sub_self]
  have hz : F y - mlExt (fun x => F (fun i => sgn (x i))) y = 0 := affineEach_vanish hG h0 y
  exact (sub_eq_zero.mp hz).symm

end GwExponent.Algebra
