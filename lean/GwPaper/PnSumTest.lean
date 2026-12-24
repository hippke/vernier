-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnSquares
import GwPaper.PnRot

/-!
# PnSumTest: power bound for every test on the incoherent sum, in terms of the total noncentrality only

Statement. `pn_sum_power_le`: for `k ≥ 1`, every signal `a` with total noncentrality `Λ = Σ_j a_j²` and every measurable
`B ⊆ ℝ` with `gaussPi{x | sumSq 0 x ∈ B} ≤ α` (`α ≥ 0`):
`gaussPi{x | sumSq a x ∈ B} ≤ α + √((exp(Λ² / (2k)) - 1) · α)`.

Proof plan. Let `Λ = Σ a_j² ≥ 0` (`Finset.sum_nonneg`, `sq_nonneg`) and the spread vector `a' = fun _ => √(Λ/k)`.
1. `PnRot.pn_sumSq_law_set a a'` (hypothesis from `PnCosh.pn_spread_sum_sq`): the power at `a` equals the power at `a'`.
2. `E := {y | Σ_j y_j² ∈ B}` is measurable and flip-invariant (`PnSquares.pn_measurableSet_sumSq`, `pn_flipInv_sumSq`);
   `{x | sumSq a' x ∈ B} = {x | x + a' ∈ E}` and `{x | sumSq 0 x ∈ B} = E` (`unfold sumSq`, `Pi.add_apply`, `add_zero`; `Set.ext`).
3. `PnCore.pn_flipInv_power_le a' E`: bound with `Σ_j a'_j⁴ = Λ²/k` (`PnCosh.pn_spread_sum_pow_four`); `(Λ²/k)/2 = Λ²/(2k)`
   (`div_div`, `mul_comm`; `ring`), rewrite inside `ENNReal.ofReal`.

Helper lemmas: `private` or prefix `pnSumTest_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_sum_power_le (k : ℕ) (hk : 1 ≤ k) (a : Fin k → ℝ) (B : Set ℝ) (hB : MeasurableSet B) (α : ℝ)
    (hα : 0 ≤ α) (hlev : gaussPi k {x | sumSq 0 x ∈ B} ≤ ENNReal.ofReal α) :
    gaussPi k {x | sumSq a x ∈ B} ≤
      ENNReal.ofReal (α + √((Real.exp ((∑ j, a j ^ 2) ^ 2 / (2 * k)) - 1) * α)) := by
  have hΛ : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
  have hsum : ∑ j, a j ^ 2 = ∑ _j : Fin k, √((∑ j, a j ^ 2) / k) ^ 2 :=
    (pn_spread_sum_sq k hk _ hΛ).symm
  have h1 : gaussPi k {x | sumSq a x ∈ B} =
      gaussPi k {x | sumSq (fun _ => √((∑ j, a j ^ 2) / k)) x ∈ B} :=
    pn_sumSq_law_set a (fun _ => √((∑ j, a j ^ 2) / k)) hsum B hB
  have hE : MeasurableSet {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} := pn_measurableSet_sumSq B hB
  have hinv : IsFlipInv {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} := pn_flipInv_sumSq B
  have hset0 : {x : Fin k → ℝ | sumSq 0 x ∈ B} = {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} := by
    ext x
    simp [sumSq]
  have hlev' : gaussPi k {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B} ≤ ENNReal.ofReal α := by
    rw [← hset0]; exact hlev
  have hpow := pn_flipInv_power_le (fun _ => √((∑ j, a j ^ 2) / k)) _ hE hinv α hα hlev'
  have hset1 : {x : Fin k → ℝ | sumSq (fun _ => √((∑ j, a j ^ 2) / k)) x ∈ B} =
      {x : Fin k → ℝ | x + (fun _ => √((∑ j, a j ^ 2) / k)) ∈ {y : Fin k → ℝ | ∑ j, y j ^ 2 ∈ B}} := rfl
  rw [h1, hset1]
  refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 := pn_spread_sum_pow_four k hk (∑ j, a j ^ 2) hΛ
  have he : (∑ _j : Fin k, √((∑ j, a j ^ 2) / k) ^ 4) / 2 = (∑ j, a j ^ 2) ^ 2 / (2 * k) := by
    rw [h4]; ring
  have he' : (∑ j, (fun _ => √((∑ j, a j ^ 2) / k)) j ^ 4) / 2 = (∑ j, a j ^ 2) ^ 2 / (2 * k) := he
  rw [he']

end GwPaper.Pm
