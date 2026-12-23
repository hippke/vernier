-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.ValLowDeg

/-!
# A query is answered by the null value off the low and mid exceptional sets (package `AdtQuery`, ADT Thm 3.3)

Source: `ADT.md` proof of Thm 3.3 ("So `B(g) ⊆ E ∪ B_low(g)`").

Statements. `f` a cube function, `τ > 0`.
* `query_not_bad`: case (ii): Walsh degree `≤ jhi`, `1 ≤ j0 ≤ jhi`; if `θ ∉ lowBad μ (τ/2) (j0-1) f` and the mid sum is
  `≤ (τ/2) sd(f)`, then `θ ∉ degBad μ τ f` (the shift is within tolerance).
* `query_not_bad_low`: case (i): Walsh degree `≤ j0 - 1`; `θ ∉ lowBad μ (τ/2) (j0-1) f` suffices.

Proof plan.
* `shift_eq_sum_low μ f hdeg θ : shift = ∑_{r ∈ Icc 1 jhi} f_r(μ_θ)`; split `Icc 1 jhi = Icc 1 (j0-1) ∪ Icc j0 jhi`
  (disjoint; `Finset.sum_union`, `Finset.disjoint_left`, `omega` on membership).
* `lowBad`/`degBad` membership: `Finset.mem_filter`, `not_lt`; `abs_add` and `(τ/2) σ + (τ/2) σ = τ σ`.
* `query_not_bad_low`: `shift_eq_sum_low` with `J = j0 - 1` and the `lowBad` bound (with `τ/2 ≤ τ`, `σ ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Splitting the shift: `Icc 1 jhi` is the union of `Icc 1 (j0-1)` and `Icc j0 jhi` for `1 ≤ j0 ≤ jhi`. -/
private lemma icc_split_shift {j0 jhi : ℕ} (hj0 : 1 ≤ j0) (hwin : j0 ≤ jhi) :
    Icc 1 jhi = Icc 1 (j0 - 1) ∪ Icc j0 jhi := by
  ext r
  simp only [mem_union, mem_Icc]
  omega

/-- The two pieces `Icc 1 (j0-1)` and `Icc j0 jhi` are disjoint. -/
private lemma icc_disjoint_shift (j0 jhi : ℕ) :
    Disjoint (Icc 1 (j0 - 1)) (Icc j0 jhi) := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  simp only [mem_Icc] at h1 h2
  omega

/-- Case (ii) of `QueryOK`: the shift splits into a low part (degrees `1..j0-1`) and a mid part (degrees `j0..jhi`). -/
private lemma shift_split_low_mid (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j0 jhi : ℕ}
    (hj0 : 1 ≤ j0) (hwin : j0 ≤ jhi) (hdeg : ∀ S : Finset ι, jhi < S.card → walsh f S = 0) (θ : Θ) :
    shift μ f θ = ∑ j ∈ Icc 1 (j0 - 1), degPart f j (μ θ)
      + ∑ j ∈ Icc j0 jhi, degPart f j (μ θ) := by
  rw [shift_eq_sum_low μ f hdeg θ, icc_split_shift hj0 hwin, Finset.sum_union (icc_disjoint_shift j0 jhi)]

theorem query_not_bad (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {τ : ℝ} (hτ : 0 < τ) {j0 jhi : ℕ}
    (hj0 : 1 ≤ j0) (hwin : j0 ≤ jhi) (hdeg : ∀ S : Finset ι, jhi < S.card → walsh f S = 0) (θ : Θ)
    (hlow : θ ∉ lowBad μ (τ / 2) (j0 - 1) f)
    (hmid : |∑ j ∈ Icc j0 jhi, degPart f j (μ θ)| ≤ τ / 2 * Real.sqrt (nullVar f)) :
    θ ∉ degBad μ τ f := by
  simp only [lowBad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlow
  simp only [degBad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [shift_split_low_mid μ f hj0 hwin hdeg θ]
  have htri := abs_add_le (∑ j ∈ Icc 1 (j0 - 1), degPart f j (μ θ))
    (∑ j ∈ Icc j0 jhi, degPart f j (μ θ))
  have key : τ * Real.sqrt (nullVar f) = τ / 2 * Real.sqrt (nullVar f) + τ / 2 * Real.sqrt (nullVar f) := by
    ring
  linarith

theorem query_not_bad_low (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {τ : ℝ} (hτ : 0 < τ) {j0 : ℕ}
    (hdeg : ∀ S : Finset ι, j0 - 1 < S.card → walsh f S = 0) (θ : Θ)
    (hlow : θ ∉ lowBad μ (τ / 2) (j0 - 1) f) : θ ∉ degBad μ τ f := by
  simp only [lowBad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlow
  simp only [degBad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [shift_eq_sum_low μ f hdeg θ]
  have hσ : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  have hle : τ / 2 * Real.sqrt (nullVar f) ≤ τ * Real.sqrt (nullVar f) := by
    nlinarith
  linarith

end GwExponent.Algebra
