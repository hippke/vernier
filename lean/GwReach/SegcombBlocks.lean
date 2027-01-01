-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Per-block COH_SEGCOMB law — the two steps added to the families' Lemma C2

`vernier.coh_segcomb_law` (python) bounds an executed COH_SEGCOMB stage (blocks of `G` segments combined coherently,
`N` blocks summed incoherently: `stat = Σ_b 2F_b`, `src/combine/coh_segcomb.c`) by
`λ · h_b · Σ_b a2_b(cell)` with `a2_b` the families' coherent-block Lemma C2 bound evaluated at the corner maxima of
the block-local offsets over a source cell. This file proves the two elementary steps that are new relative to the
families' law:

* `noncentrality_sum_ge`: if every block's noncentrality is at least `c · a_b`, the stage's noncentrality (the sum over
  the independent blocks on disjoint data) is at least `c · Σ_b a_b` (and so `≥ c · N · min`-mean);
* `antitone3_corner`: a bound that is antitone in each of three nonnegative arguments, evaluated at upper bounds
  of the arguments, is below its value at the true arguments (the corner-maximum step: `|δ_b|`, `|fd_b|`, `|fdd|` are
  convex in the affine source offsets, so their maxima over a cell are corner values, and every source of the cell has
  arguments below them);
* `mean_ge_min_cells`: the minimum over a finite set of cells of the per-cell bound is below the value of any cell.

Not proved here: Lemma C2 itself (the families' coherent-block amplitude bound, AUDIT_R9 / AUDIT_R15, a numerical
lemma with tabulated segment amplitudes) and the noncentral-χ² miss tables (arb, hypotheses as everywhere else).
-/

open Finset

/-- Per-block lower bounds add up over the (independent, disjoint-data) blocks. -/
theorem noncentrality_sum_ge {ι : Type*} (s : Finset ι) (ρ a : ι → ℝ) (c : ℝ)
    (h : ∀ b ∈ s, c * a b ≤ ρ b) : c * ∑ b ∈ s, a b ≤ ∑ b ∈ s, ρ b := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Antitone in each argument: the value at upper bounds of the arguments is a lower bound. -/
theorem antitone3_corner (f : ℝ → ℝ → ℝ → ℝ)
    (h1 : ∀ y z, Antitone (fun x => f x y z)) (h2 : ∀ x z, Antitone (fun y => f x y z))
    (h3 : ∀ x y, Antitone (fun z => f x y z))
    {x y z X Y Z : ℝ} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) : f X Y Z ≤ f x y z := by
  calc f X Y Z ≤ f x Y Z := h1 Y Z hx
    _ ≤ f x y Z := h2 x Z hy
    _ ≤ f x y z := h3 x y hz

/-- The maximum of finitely many convex-in-the-offsets quantities: an affine function's absolute value on a segment
is bounded by its endpoint values (the one-dimensional corner step; the box case iterates it per coordinate). -/
theorem abs_affine_le_endpoints (α β t₀ t₁ θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |α + β * ((1 - θ) * t₀ + θ * t₁)| ≤ max |α + β * t₀| |α + β * t₁| := by
  have e : α + β * ((1 - θ) * t₀ + θ * t₁) = (1 - θ) * (α + β * t₀) + θ * (α + β * t₁) := by ring
  rw [e]
  calc |(1 - θ) * (α + β * t₀) + θ * (α + β * t₁)|
      ≤ |(1 - θ) * (α + β * t₀)| + |θ * (α + β * t₁)| := abs_add_le _ _
    _ = (1 - θ) * |α + β * t₀| + θ * |α + β * t₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * max |α + β * t₀| |α + β * t₁| + θ * max |α + β * t₀| |α + β * t₁| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
    _ = max |α + β * t₀| |α + β * t₁| := by ring

/-- The minimum over the cells bounds every cell's value. -/
theorem mean_ge_min_cells {κ : Type*} (cells : Finset κ) (hne : cells.Nonempty) (m : κ → ℝ) :
    ∀ c ∈ cells, cells.inf' hne m ≤ m c := fun _ hc => Finset.inf'_le m hc
