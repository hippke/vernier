-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DsumDefs

/-!
# Linearity of the multilinear extension over the segments (package `DsumLin`)

Source: `ATTACK4.md` sect. 3.1 (Prop SC). Direct-sum lemma part (b).

Statements (no hypothesis on the segments: pure linearity):
* `dsum_mlExt`: `mlExt (∑_q f_q) y = ∑_q mlExt f_q y` for every real `y`.
* `dsum_shift`: `shift μ (∑_q f_q) θ = ∑_q shift μ f_q θ`.
* `dsum_centre`: `centre (∑_q f_q) x = ∑_q centre f_q x`.

Proof plan.
1. `dsum_mlExt`: same proof as `lev_mlExt_lin` (LevLinear):
   `unfold mlExt Streaming.expect dsumF; simp only [Finset.mul_sum]; rw [Finset.sum_comm]`
   (`expect P f = ∑ x, P x * f x`, so both sides are double sums over `x` and `q`).
2. `dsum_shift`: `unfold shift; rw [dsum_mlExt, dsum_mlExt, ← Finset.sum_sub_distrib]`.
3. `dsum_centre`: `unfold centre; rw [dsum_mlExt]; unfold dsumF; rw [Finset.sum_sub_distrib]`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] {Θ : Type*} [Fintype Θ]

/-- The multilinear extension of a stacked statistic is the sum of the segments' extensions. -/
theorem dsum_mlExt (f : κ → (ι → Bool) → ℝ) (y : ι → ℝ) : mlExt (dsumF f) y = ∑ q, mlExt (f q) y := by
  unfold mlExt Streaming.expect dsumF
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype Θ] in
/-- Direct-sum lemma (b): responses add over the segments. -/
theorem dsum_shift (μ : Θ → ι → ℝ) (f : κ → (ι → Bool) → ℝ) (θ : Θ) :
    shift μ (dsumF f) θ = ∑ q, shift μ (f q) θ := by
  unfold shift
  rw [dsum_mlExt, dsum_mlExt, ← Finset.sum_sub_distrib]

/-- Centring commutes with stacking. -/
theorem dsum_centre (f : κ → (ι → Bool) → ℝ) (x : ι → Bool) :
    centre (dsumF f) x = ∑ q, centre (f q) x := by
  unfold centre
  rw [dsum_mlExt]
  unfold dsumF
  rw [Finset.sum_sub_distrib]

end GwExponent.Algebra
