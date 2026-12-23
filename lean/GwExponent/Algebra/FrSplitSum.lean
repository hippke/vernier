-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# The label shift split into low, window and high degrees, without absolute values (package `FrSplitSum`)

Source: MSR.md sect. 5, Thm R, proof: "The shift is u_θ = ∑_{j ≥ 1} f_j(μ_θ)", split at `8` and `jhi`; the window
part is kept as a signed sum (it is compared with `q`'s window part).

Statement.
* `shift_split3`: `8 ≤ jhi` ⇒ `shift μ f θ = ∑_{j ∈ [1,8)} f_j(μ_θ) + ∑_{j ∈ [8,jhi]} f_j(μ_θ) + ∑_{j ∈ (jhi, |ι|]} f_j(μ_θ)`.

Proof plan (`degPart f j y = 0` for `j > card ι` is the existing `degPart_eq_zero_of_gt`, Walsh.lean).
* `shift_split3`: `rw [shift_eq_sum_degPart]`. Put `N := max (Fintype.card ι) jhi`.
  (1) `∑_{Icc 1 card} = ∑_{Icc 1 N}`: `Finset.sum_subset` (`Icc 1 card ⊆ Icc 1 N`), the extra terms have
  `j > card` and vanish by `degPart_eq_zero_of_gt`.
  (2) `Ico 1 8 ∪ Icc 8 jhi ∪ Ioc jhi card = Icc 1 N` (`Finset.ext`, `simp`, `omega`; uses `8 ≤ jhi`), with the two
  disjointness facts as in `sr_size_bound` (SrThm: `hdisj1`, `hdisj2`, `Finset.disjoint_left`, `omega`);
  `Finset.sum_union` twice.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem shift_split3 (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) {jhi : ℕ} (hj : 8 ≤ jhi) :
    shift μ f θ = ∑ j ∈ Ico 1 8, degPart f j (μ θ) + ∑ j ∈ Icc 8 jhi, degPart f j (μ θ) +
      ∑ j ∈ Ioc jhi (Fintype.card ι), degPart f j (μ θ) := by
  rw [shift_eq_sum_degPart]
  have hdisj1 : Disjoint (Ico 1 8) (Icc 8 jhi) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hdisj2 : Disjoint (Ico 1 8 ∪ Icc 8 jhi) (Ioc jhi (Fintype.card ι)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hcov : Icc 1 (Fintype.card ι) ⊆ Ico 1 8 ∪ Icc 8 jhi ∪ Ioc jhi (Fintype.card ι) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  -- The extra terms of the union lie above `card ι` and vanish.
  have hzero : ∀ j ∈ Ico 1 8 ∪ Icc 8 jhi ∪ Ioc jhi (Fintype.card ι), j ∉ Icc 1 (Fintype.card ι) →
      degPart f j (μ θ) = 0 := by
    intro j hj hj'
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at hj hj'
    exact degPart_eq_zero_of_gt f (by omega) _
  rw [Finset.sum_subset hcov hzero, Finset.sum_union hdisj2, Finset.sum_union hdisj1]

end GwExponent.Algebra
