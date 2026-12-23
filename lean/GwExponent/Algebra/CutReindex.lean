-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Frame bounds on arbitrary position types (package `CutReindex`)

`FrameBound μ j K` is `FrameBoundOn μ (Fin j) K`; a frame bound transports along any bijection of position
types, so a frame bound at length `j` holds on every position type with `j` elements.
Source: LOWER.md Lemma 1.4 is stated for words of length `j`; the two sides of a cut are position types
`SideA A`, `SideB A` of sizes `|A|`, `|Aᶜ|`.

Proof plan.
1. `frameBound_iff_on`: `Iff.rfl` (both unfold to the same term; if not, `unfold FrameBound FrameBoundOn
   tEval tNormSq; rfl`).
2. `frameBoundOn_congr`: given `c : (α → ι) → ℝ`, put `c' := c ∘ (fun w' => w' ∘ e)` on `α' → ι`
   (`e : α ≃ α'`). The map `w ↦ w ∘ e.symm` is a bijection `(α → ι) ≃ (α' → ι)`
   (`Equiv.arrowCongr e (Equiv.refl ι)`); reindex both sums with `Equiv.sum_comp`, and reindex the product
   `∏ a, y (w a) = ∏ a', y (w (e.symm a'))` with `Equiv.prod_comp e`. Then apply `h c'`.
3. `frameBoundOn_of_card`: `frameBoundOn_congr` with `Fintype.equivFinOfCardEq hc : α ≃ Fin j`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

omit [DecidableEq ι] in
/-- `FrameBound μ j K` and `FrameBoundOn μ (Fin j) K` are the same proposition (both unfold to the same
inequality over coefficient functions `(Fin j → ι) → ℝ`). -/
theorem frameBound_iff_on (μ : Θ → ι → ℝ) (j : ℕ) (K : ℝ) :
    FrameBound μ j K ↔ FrameBoundOn μ (Fin j) K := by
  unfold FrameBound FrameBoundOn tEval tNormSq
  rfl

omit [DecidableEq ι] in
/-- Relabelling the positions: the coefficient function `c` on `α → ι` is transported to
`w' ↦ c (w' ∘ e)` on `α' → ι`; the polynomial and the squared norm are unchanged, since the map
`w ↦ w ∘ e.symm` is a bijection of words and `∏` is invariant under `e`. -/
theorem frameBoundOn_congr {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    (e : α ≃ α') (μ : Θ → ι → ℝ) {K : ℝ} (h : FrameBoundOn μ α' K) : FrameBoundOn μ α K := by
  intro c
  -- the transported coefficient function on words over `α'`
  set c' : (α' → ι) → ℝ := fun w' => c (fun a => w' (e a)) with hc'
  -- the bijection of word spaces `w ↦ w ∘ e.symm`
  let E : (α → ι) ≃ (α' → ι) := Equiv.arrowCongr e (Equiv.refl ι)
  have hE : ∀ w : α → ι, ∀ a, E w (e a) = w a := by
    intro w a
    simp [E]
  have hEa : ∀ (w : α → ι) (y : ι → ℝ), ∏ a', y (E w a') = ∏ a, y (w a) := by
    intro w y
    have : ∀ a', E w a' = w (e.symm a') := by
      intro a'
      simp [E]
    simp only [this]
    exact Equiv.prod_comp e.symm (fun a => y (w a))
  have h1 : ∀ y : ι → ℝ, tEval c' y = tEval c y := by
    intro y
    unfold tEval
    symm
    refine Fintype.sum_equiv E _ _ (fun w => ?_)
    rw [hEa w y]
    congr 1
    simp only [hc', hE]
  have h2 : tNormSq c' = tNormSq c := by
    unfold tNormSq
    symm
    refine Fintype.sum_equiv E _ _ (fun w => ?_)
    simp only [hc', hE]
  have key := h c'
  calc eθ (fun θ => tEval c (μ θ) ^ 2)
      = eθ (fun θ => tEval c' (μ θ) ^ 2) := by
        simp only [h1]
    _ ≤ K * tNormSq c' := key
    _ = K * tNormSq c := by rw [h2]

omit [DecidableEq ι] in
/-- A frame bound at length `j` holds on every position type with `j` elements. -/
theorem frameBoundOn_of_card {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {j : ℕ} {K : ℝ}
    (hc : Fintype.card α = j) (h : FrameBound μ j K) : FrameBoundOn μ α K := by
  exact frameBoundOn_congr (Fintype.equivFinOfCardEq hc) μ ((frameBound_iff_on μ j K).mp h)

end GwExponent.Algebra
