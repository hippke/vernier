-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnSumTest
import GwPaper.PnNum
import GwPaper.PnSegCap
import GwPaper.PnSquares

/-!
# PnSegment: necessity at the paper's level 0.01 and power 0.9 for the incoherent sum of `N` segments

Model (Sect. 2.1 and 3.1): `N` segments, `4N` Gaussian components, per-segment noncentrality
`ν = ρ²(T_data(T), g, D)(1 - m) = 0.24 g T (1 - m)/D²`, total `N ν`.

Statements.
* `pn_sum_test_fails`: if `D² ≥ 0.24 g T (1-m) √N / 5.8` (i.e. `ν √N ≤ 5.8`), every test on the sum with false alarm `≤ 0.01` has
  detection probability `< 0.9`, for every signal vector of total noncentrality `N ν`.
* `pn_segment_test_fails`: if every segment carries noncentrality `ν` and `D² ≥ 0.24 g T (1-m) √N / 2.9`, every test that uses
  only the squared components (hence any statistic of the `N` segment powers: weighted sums, maxima, counts of threshold
  crossings) with false alarm `≤ 0.01` has detection probability `< 0.9`.

Proof plan.
* `pn_sum_test_fails`: `ν ≥ 0` (`N ν = Σ a_j² ≥ 0`, `N ≥ 1`: `nonneg_of_mul_nonneg_right`/`pos_of_mul_pos` style). Apply
  `PnSumTest.pn_sum_power_le (4N) (by omega) a B hB 0.01 (by norm_num) hlev`. The exponent: `(N ν)² / (2 · (4N)) = N ν² / 8`
  (`push_cast`, `field_simp`, `ring`) `≤ 5.8²/8 = 4.205` (`PnSegCap.pn_nu_sq_le N hN g T m D hD 5.8 (by norm_num) hν hdepth`).
  Then `Real.exp_le_exp`, `PnNum.pn_exp_leaf`, monotonicity of `√` and `+`, `PnNum.pn_power_leaf`; conclude with
  `lt_of_le_of_lt` and `(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2`.
* `pn_segment_test_fails`: `PnSegCap.pn_cap_of_segments` gives the cap `a_j² ≤ ν` and `Σ a_j² = N ν`; `ν ≥ 0` from `hseg ⟨0, hN⟩`
  (sum of squares). `PnSquares.pn_squares_power_le_cap a ν (N ν)` gives the bound with `exp(ν · Nν / 2) = exp(Nν²/2)`, and
  `N ν² ≤ 2.9²` (`pn_nu_sq_le` with `c = 2.9`), `2.9²/2 = 4.205`; finish as above.

Helper lemmas: `private` or prefix `pnSegment_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

/-- Exponential leaf transported through the square root (level 0.01, `E ≤ 70`). -/
private lemma pnSegment_sqrt_le (E : ℝ) (h : E ≤ 70) : √((E - 1) * 0.01) ≤ √((70 - 1) * 0.01) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))

theorem pn_sum_test_fails (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D)
    (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)))
    (hdepth : 0.24 * g * T * (1 - m) * √(N : ℝ) / 5.8 ≤ D ^ 2)
    (B : Set ℝ) (hB : MeasurableSet B) (hlev : gaussPi (4 * N) {x | sumSq 0 x ∈ B} ≤ ENNReal.ofReal 0.01) :
    gaussPi (4 * N) {x | sumSq a x ∈ B} < ENNReal.ofReal 0.9 := by
  set ν := rho2 (Tdata T) g D * (1 - m) with hνdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hν : 0 ≤ ν := by
    have hs : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (a j))
    rw [ha] at hs
    by_contra h
    push_neg at h
    have := mul_neg_of_pos_of_neg hN0 h
    linarith
  have hN2 : (N : ℝ) * ν ^ 2 ≤ 5.8 ^ 2 := pn_nu_sq_le N hN g T m D hD 5.8 (by norm_num) hν hdepth
  have hexp : (∑ j, a j ^ 2) ^ 2 / (2 * ((4 * N : ℕ) : ℝ)) ≤ 4.205 := by
    rw [ha]
    have e : ((N : ℝ) * ν) ^ 2 = (N : ℝ) * ((N : ℝ) * ν ^ 2) := by ring
    have h3 : (N : ℝ) * ((N : ℝ) * ν ^ 2) ≤ (N : ℝ) * 5.8 ^ 2 := mul_le_mul_of_nonneg_left hN2 hN0.le
    have hpos : (0 : ℝ) < 2 * ((4 * N : ℕ) : ℝ) := by push_cast; positivity
    rw [div_le_iff₀ hpos, e]
    push_cast
    norm_num at h3 ⊢
    linarith
  have hexpb : Real.exp ((∑ j, a j ^ 2) ^ 2 / (2 * ((4 * N : ℕ) : ℝ))) ≤ 70 :=
    (Real.exp_le_exp.mpr hexp).trans pn_exp_leaf
  have hbound := pn_sum_power_le (4 * N) (by omega) a B hB 0.01 (by norm_num) hlev
  refine lt_of_le_of_lt hbound ?_
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  have hs := pnSegment_sqrt_le _ hexpb
  linarith [pn_power_leaf]

theorem pn_segment_test_fails (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D) (a : Fin (4 * N) → ℝ)
    (hseg : ∀ i : Fin N, ∑ r : Fin 4, a (finProdFinEquiv (r, i)) ^ 2 = rho2 (Tdata T) g D * (1 - m))
    (hdepth : 0.24 * g * T * (1 - m) * √(N : ℝ) / 2.9 ≤ D ^ 2)
    (B : Set (Fin (4 * N) → ℝ)) (hB : MeasurableSet B)
    (hlev : gaussPi (4 * N) {x | (fun j => x j ^ 2) ∈ B} ≤ ENNReal.ofReal 0.01) :
    gaussPi (4 * N) {x | (fun j => (x j + a j) ^ 2) ∈ B} < ENNReal.ofReal 0.9 := by
  set ν := rho2 (Tdata T) g D * (1 - m) with hνdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hν : 0 ≤ ν := by
    have h0 := hseg ⟨0, by omega⟩
    rw [← h0]
    exact Finset.sum_nonneg (fun r _ => sq_nonneg _)
  obtain ⟨hcap, hsum⟩ := pn_cap_of_segments N a ν hseg
  have hN2 : (N : ℝ) * ν ^ 2 ≤ 2.9 ^ 2 := pn_nu_sq_le N hN g T m D hD 2.9 (by norm_num) hν hdepth
  have hexp : ν * ((N : ℝ) * ν) / 2 ≤ 4.205 := by
    have e : ν * ((N : ℝ) * ν) / 2 = ((N : ℝ) * ν ^ 2) / 2 := by ring
    rw [e]
    norm_num at hN2 ⊢
    linarith
  have hexpb : Real.exp (ν * ((N : ℝ) * ν) / 2) ≤ 70 :=
    (Real.exp_le_exp.mpr hexp).trans pn_exp_leaf
  have hbound := pn_squares_power_le_cap a ν ((N : ℝ) * ν) hν hcap hsum.le B hB 0.01 (by norm_num) hlev
  refine lt_of_le_of_lt hbound ?_
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
  have hs := pnSegment_sqrt_le _ hexpb
  linarith [pn_power_leaf]

end GwPaper.Pm
