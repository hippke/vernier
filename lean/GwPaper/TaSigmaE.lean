-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaSigmaParts

/-!
# Ta package `TaSigmaE`: R5 Lemma S2, the segment phase error `≤ sigmaE P y z`

* `ta_sigmaE_core` (= `TaMain.ta_sigmaE`): with the moment hypotheses of the continuous uniform law and vanishing
  odd moments, the weighted mean-square radian error about `2π δḟ T²/24` is `≤ sigmaE P y z ^ 2`.

## Proof plan
1. Pointwise split (`ring`): the summand error equals `O i + E i` with
   `O i = 2π df t + π/3 dfdd t³`, `E i = π dfd (t² - T²/12)`.
2. `Σ w (O+E)² = Σ w O² + 2 Σ w O E + Σ w E²` (`Finset.sum_congr` + `ring`, `Finset.sum_add_distrib`,
   `Finset.mul_sum`).
3. Cross term: `Σ w O E = π dfd (2π df Σ w t (t²-T²/12) + π/3 dfdd Σ w t³ (t²-T²/12)) = 0` by `ho1`, `ho3`
   (rewrite the summand by `ring` into `π*dfd*(2*π*df) * (w i * t i * (t i^2 - T^2/12)) + π*dfd*(π/3*dfdd) *
   (w i * t i^3 * (t i^2 - T^2/12))`, then `Finset.sum_add_distrib`, `← Finset.mul_sum`, `ho1`, `ho3`, `simp`).
4. `ta_sigma_odd` and `ta_sigma_even` bound the two squares.
5. `sigmaE P y z ^ 2 = (π/(P√12) + πz/(6√448))² + (πy/(2√180))²` by `Real.sq_sqrt` (argument `≥ 0`: `positivity`);
   `linarith`.
`hw1` is not needed.
-/

open Real Finset

namespace GwPaper.Ct

variable {ι : Type*}

theorem ta_sigmaE_core (s : Finset ι) (w : ι → ℝ) (t : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1)
    (T P y z : ℝ) (hT : 0 < T) (hP : 0 < P) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm2 : ∑ i ∈ s, w i * t i ^ 2 ≤ T ^ 2 / 12)
    (hm4 : ∑ i ∈ s, w i * (t i ^ 2 - T ^ 2 / 12) ^ 2 ≤ T ^ 4 / 180)
    (hm6 : ∑ i ∈ s, w i * t i ^ 6 ≤ T ^ 6 / 448)
    (ho1 : ∑ i ∈ s, w i * t i * (t i ^ 2 - T ^ 2 / 12) = 0)
    (ho3 : ∑ i ∈ s, w i * t i ^ 3 * (t i ^ 2 - T ^ 2 / 12) = 0)
    (df dfd dfdd : ℝ) (hdf : |df| ≤ 1 / (2 * P * T)) (hdfd : |dfd| ≤ y / (2 * T ^ 2))
    (hdfdd : |dfdd| ≤ z / (2 * T ^ 3)) :
    ∑ i ∈ s, w i * (2 * π * (df * t i + dfd * t i ^ 2 / 2 + dfdd * t i ^ 3 / 6) - 2 * π * dfd * T ^ 2 / 24) ^ 2
      ≤ sigmaE P y z ^ 2 := by
  have hcross : ∑ i ∈ s, w i * (2 * π * df * t i + π / 3 * dfdd * t i ^ 3)
      * (π * dfd * (t i ^ 2 - T ^ 2 / 12)) = 0 := by
    have hrw : ∀ i ∈ s, w i * (2 * π * df * t i + π / 3 * dfdd * t i ^ 3)
        * (π * dfd * (t i ^ 2 - T ^ 2 / 12))
        = (π * dfd * (2 * π * df)) * (w i * t i * (t i ^ 2 - T ^ 2 / 12))
          + (π * dfd * (π / 3 * dfdd)) * (w i * t i ^ 3 * (t i ^ 2 - T ^ 2 / 12)) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ho1, ho3]
    ring
  have hsplit : ∑ i ∈ s, w i * (2 * π * (df * t i + dfd * t i ^ 2 / 2 + dfdd * t i ^ 3 / 6)
      - 2 * π * dfd * T ^ 2 / 24) ^ 2
      = ∑ i ∈ s, w i * (2 * π * df * t i + π / 3 * dfdd * t i ^ 3) ^ 2
        + 2 * ∑ i ∈ s, w i * (2 * π * df * t i + π / 3 * dfdd * t i ^ 3)
          * (π * dfd * (t i ^ 2 - T ^ 2 / 12))
        + ∑ i ∈ s, w i * (π * dfd * (t i ^ 2 - T ^ 2 / 12)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hO := ta_sigma_odd s w t hw0 T P z hT hP hz hm2 hm6 df dfdd hdf hdfdd
  have hE := ta_sigma_even s w t hw0 T y hT hy hm4 dfd hdfd
  have hsig : sigmaE P y z ^ 2 = (π / (P * Real.sqrt 12) + π * z / (6 * Real.sqrt 448)) ^ 2
      + (π * y / (2 * Real.sqrt 180)) ^ 2 := by
    unfold sigmaE
    exact Real.sq_sqrt (by positivity)
  rw [hsplit, hcross, hsig]
  linarith

end GwPaper.Ct
