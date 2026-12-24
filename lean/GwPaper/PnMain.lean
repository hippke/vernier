-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnReach

/-!
# PnMain: headline theorems of sub-part Pn (necessity half of the sensitivity law `D² ∝ T √N` of incoherent sums)

Paper, Sect. 3.1 ("doubling the summed segment count `L/T` raises `D²` by `√2`";
twelfth root, `D² ∝ T N^(1/2)`). Model: `N` segments of coherence time `T`, `4N` independent standard Gaussian components
(`gaussPi`), signal mean vector `a`, per-segment noncentrality `ν = ρ²(T)(1 - m) = 0.24 g T (1-m)/D²` (`PmDefs.rho2`, `Tdata`),
incoherent sum `sumSq a x = Σ_j (x_j + a_j)²` (noncentral `χ²_{4N}(N ν)`).

Headlines.
* `pn_flipInv_power`: every test whose rejection region is invariant under coordinate sign flips, of level `α`, has power
  `≤ α + √((exp(Σ_j a_j⁴/2) - 1) α)` (second-moment bound; any `k`, any `a`).
* `pn_sum_power`: every test on the sum, of level `α`, has power `≤ α + √((exp(Λ²/(2k)) - 1) α)`, `Λ = Σ a_j²`.
* `pn_sum_test_fails`: at level 0.01 no test on the sum of `N` segment statistics reaches power 0.9 once
  `D² ≥ 0.24 g T (1-m) √N / 5.8` (every `N ≥ 1`).
* `pn_segment_test_fails`: the same for every test on the squared components (any statistic of the segment powers) once
  `D² ≥ 0.24 g T (1-m) √N / 2.9`, when each segment carries noncentrality `ν`.
* `pn_sqrt_law_window`: the reach `reachD2 N` of sums at level 0.01 and power 0.9 lies in `[X√N/140, X√N/5.8]`,
  `X = 0.24 g T (1-m)`, and doubling `N` multiplies it by a factor in `[√2 · 5.8/140, √2 · 140/5.8]`.

Proof plan: restatements (`exact` of `PnCore.pn_flipInv_power_le`, `PnSumTest.pn_sum_power_le`, `PnSegment.pn_sum_test_fails`,
`PnSegment.pn_segment_test_fails`, `⟨PnReach.pn_reachD2_bounds .., PnReach.pn_reachD2_doubling ..⟩`).
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_flipInv_power {k : ℕ} (a : Fin k → ℝ) (E : Set (Fin k → ℝ)) (hE : MeasurableSet E)
    (hinv : IsFlipInv E) (α : ℝ) (hα : 0 ≤ α) (hlev : gaussPi k E ≤ ENNReal.ofReal α) :
    gaussPi k {x | x + a ∈ E} ≤
      ENNReal.ofReal (α + √((Real.exp ((∑ j, a j ^ 4) / 2) - 1) * α)) := by
  exact pn_flipInv_power_le a E hE hinv α hα hlev

theorem pn_sum_power (k : ℕ) (hk : 1 ≤ k) (a : Fin k → ℝ) (B : Set ℝ) (hB : MeasurableSet B) (α : ℝ)
    (hα : 0 ≤ α) (hlev : gaussPi k {x | sumSq 0 x ∈ B} ≤ ENNReal.ofReal α) :
    gaussPi k {x | sumSq a x ∈ B} ≤
      ENNReal.ofReal (α + √((Real.exp ((∑ j, a j ^ 2) ^ 2 / (2 * k)) - 1) * α)) := by
  exact pn_sum_power_le k hk a B hB α hα hlev

theorem pn_sum_test_fails_main (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D)
    (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)))
    (hdepth : 0.24 * g * T * (1 - m) * √(N : ℝ) / 5.8 ≤ D ^ 2)
    (B : Set ℝ) (hB : MeasurableSet B) (hlev : gaussPi (4 * N) {x | sumSq 0 x ∈ B} ≤ ENNReal.ofReal 0.01) :
    gaussPi (4 * N) {x | sumSq a x ∈ B} < ENNReal.ofReal 0.9 := by
  exact pn_sum_test_fails N hN g T m D hD a ha hdepth B hB hlev

theorem pn_segment_test_fails_main (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D) (a : Fin (4 * N) → ℝ)
    (hseg : ∀ i : Fin N, ∑ r : Fin 4, a (finProdFinEquiv (r, i)) ^ 2 = rho2 (Tdata T) g D * (1 - m))
    (hdepth : 0.24 * g * T * (1 - m) * √(N : ℝ) / 2.9 ≤ D ^ 2)
    (B : Set (Fin (4 * N) → ℝ)) (hB : MeasurableSet B)
    (hlev : gaussPi (4 * N) {x | (fun j => x j ^ 2) ∈ B} ≤ ENNReal.ofReal 0.01) :
    gaussPi (4 * N) {x | (fun j => (x j + a j) ^ 2) ∈ B} < ENNReal.ofReal 0.9 := by
  exact pn_segment_test_fails N hN g T m D hD a hseg hdepth B hB hlev

theorem pn_sqrt_law_window (N : ℕ) (hN : 1 ≤ N) (g T m : ℝ) (hX : 0 < 0.24 * g * T * (1 - m)) :
    (0.24 * g * T * (1 - m) * √(N : ℝ) / 140 ≤ reachD2 N 0.01 0.9 g T m ∧
      reachD2 N 0.01 0.9 g T m ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / 5.8) ∧
    (√2 * (5.8 / 140) ≤ reachD2 (2 * N) 0.01 0.9 g T m / reachD2 N 0.01 0.9 g T m ∧
      reachD2 (2 * N) 0.01 0.9 g T m / reachD2 N 0.01 0.9 g T m ≤ √2 * (140 / 5.8)) := by
  exact ⟨pn_reachD2_bounds N hN g T m hX, pn_reachD2_doubling N hN g T m hX⟩

end GwPaper.Pm
