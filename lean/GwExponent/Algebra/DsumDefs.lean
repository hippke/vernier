-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Sums of statistics on disjoint segments: definitions (package `DsumDefs`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC, semi-coherent stacking) and the standard independence
argument. Setting: a finite segment type `κ` (`Q = |κ|` segments), letter sets `A q` (pairwise disjoint, `DsumDisj A`),
per-segment statistics `f q` depending only on the letters of `A q`, and the stacked statistic `dsumF f = ∑_q f q`.

Definitions (complete, no sorry):
* `DsumDisj A`: the letter sets `A q` are pairwise disjoint.
* `dsumF f x = ∑_q f q x` (the stacked statistic).
* `dsumChi2 A y = ∑_q (∏_{i ∈ A q} (1 + y_i²) - 1)` (sum of the segments' window chi-squares; compare with the window
  chi-square of the union `∏_{i ∈ ⋃ A q} (1 + y_i²) - 1`, which is larger: `dsum_chi2_le_union`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]

/-- The letter sets `A q` are pairwise disjoint. -/
def DsumDisj (A : κ → Finset ι) : Prop := ∀ q q' : κ, q ≠ q' → Disjoint (A q) (A q')

/-- Stacked statistic `∑_q f_q`. -/
def dsumF (f : κ → (ι → Bool) → ℝ) : (ι → Bool) → ℝ := fun x => ∑ q, f q x

/-- Sum over segments of the window chi-square `∏_{i ∈ A q} (1 + y_i²) - 1`. -/
noncomputable def dsumChi2 (A : κ → Finset ι) (y : ι → ℝ) : ℝ := ∑ q, (∏ i ∈ A q, (1 + y i ^ 2) - 1)

end GwExponent.Algebra
