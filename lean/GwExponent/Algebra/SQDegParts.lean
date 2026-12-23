-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDefs
import GwExponent.Algebra.ValLowDeg

/-!
# Degree decomposition of a degree-k query (package `SQDegParts`)

Source: SQ.md sect. 2.2, proof of Theorem 2: "Δ = ∑_{r=1}^k Δ_r", "sd(P)² = ∑_r ‖P_r‖²", "if P_r = 0 then Δ_r = 0",
"if sd(P) = 0, P is constant on the cube, Δ = 0".

Statements (`f` of Walsh degree `≤ k`, i.e. `hdeg : ∀ S, k < S.card → walsh f S = 0`).
* `nullVar_eq_sum_low`: `nullVar f = ∑_{r ∈ [1,k]} degNormSq f r`.
* `degPart_eq_zero_of_degNormSq`: `degNormSq f r = 0 → degPart f r y = 0`.
* `shift_eq_zero_of_nullVar`: `nullVar f = 0 → shift μ f θ = 0` (zero-variance queries never move).

Proof plan.
* `nullVar_eq_sum_low`: `nullVar_eq_sum_degNormSq` (sum over `Icc 1 (card ι)`); both sums equal the sum over
  `Icc 1 (max k (card ι))` (`Finset.sum_subset`): terms with `r > k` vanish by `hdeg` (`degNormSq` is a sum of
  `walsh f S ^ 2` with `S.card = r`), terms with `r > card ι` vanish since `powersetCard r univ = ∅`
  (`Finset.powersetCard_eq_empty`). Same pattern as `shift_eq_sum_low` in `ValLowDeg.lean`.
* `degPart_eq_zero_of_degNormSq`: `Finset.sum_eq_zero_iff_of_nonneg` on `degNormSq` gives `walsh f S ^ 2 = 0`, so
  `walsh f S = 0` (`pow_eq_zero_iff`) for every `S` with `S.card = r`; then each term of `degPart` is `0`.
* `shift_eq_zero_of_nullVar`: `shift_eq_sum_degPart` and `nullVar_eq_sum_degNormSq`: all `degNormSq f r` are
  `≥ 0` with zero sum, so each is `0` (`Finset.sum_eq_zero_iff_of_nonneg`), then `degPart_eq_zero_of_degNormSq`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Degree-`j` norm vanishes for `j > |ι|` (no subsets of that size). -/
private theorem degNormSq_eq_zero_of_card_lt (f : (ι → Bool) → ℝ) {j : ℕ} (hj : Fintype.card ι < j) :
    degNormSq f j = 0 := by
  unfold degNormSq
  rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_univ]; exact hj)]
  simp

/-- Degree-`j` norm vanishes for `j > k` when `f` has Walsh degree `≤ k`. -/
private theorem degNormSq_eq_zero_of_deg (f : (ι → Bool) → ℝ) {k j : ℕ}
    (hdeg : ∀ S : Finset ι, k < S.card → walsh f S = 0) (hj : k < j) :
    degNormSq f j = 0 := by
  unfold degNormSq
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card = j := (Finset.mem_powersetCard.1 hS).2
  rw [hdeg S (by rw [hcard]; exact hj)]
  ring

theorem nullVar_eq_sum_low (f : (ι → Bool) → ℝ) {k : ℕ}
    (hdeg : ∀ S : Finset ι, k < S.card → walsh f S = 0) :
    nullVar f = ∑ r ∈ Icc 1 k, degNormSq f r := by
  rw [nullVar_eq_sum_degNormSq]
  -- both sums equal the sum over `Icc 1 (max k |ι|)`
  have e1 : ∑ j ∈ Icc 1 (Fintype.card ι), degNormSq f j
      = ∑ j ∈ Icc 1 (max k (Fintype.card ι)), degNormSq f j :=
    Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _)) fun j hj hj' =>
      degNormSq_eq_zero_of_card_lt f (by
        by_contra h
        exact hj' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, not_lt.1 h⟩))
  have e2 : ∑ r ∈ Icc 1 k, degNormSq f r
      = ∑ r ∈ Icc 1 (max k (Fintype.card ι)), degNormSq f r :=
    Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) fun r hr hr' =>
      degNormSq_eq_zero_of_deg f hdeg (by
        by_contra h
        exact hr' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr).1, not_lt.1 h⟩))
  rw [e1, e2]

/-- A vanishing degree-`r` norm forces every degree-`r` Walsh coefficient to vanish, hence `degPart = 0`. -/
theorem degPart_eq_zero_of_degNormSq (f : (ι → Bool) → ℝ) {r : ℕ} (h : degNormSq f r = 0) (y : ι → ℝ) :
    degPart f r y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  have hsq : walsh f S ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg _).1 h S hS
  rw [(pow_eq_zero_iff two_ne_zero).1 hsq, zero_mul]

theorem shift_eq_zero_of_nullVar (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (h : nullVar f = 0) (θ : Θ) :
    shift μ f θ = 0 := by
  rw [shift_eq_sum_degPart]
  rw [nullVar_eq_sum_degNormSq] at h
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj0 : degNormSq f j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => degNormSq_nonneg f i).1 h j hj
  exact degPart_eq_zero_of_degNormSq f hj0 (μ θ)

end GwExponent.Algebra
