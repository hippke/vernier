-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaMain
import GwPaper.TdNcxMono
import GwPaper.TdNcxProb

/-!
# TdMissMono: the lattice-law miss is nondecreasing in the normalised offset `t`

`m(t) = ofReal (ncCdf d (lamStage L D c · retCos2 (latMis amp μ σ t)) x)` with `latMis amp μ σ t = amp (√(μ t) + σ)²`
is nondecreasing in `t ∈ ℝ` (input of `tb_offset_avg` through `hβ`): a larger offset means a larger mismatch, a
smaller retained non-centrality and a larger miss probability.
* `td_latMis_mono`: `latMis amp μ σ` is monotone for `amp, μ, σ ≥ 0`;
* `td_latMis_nonneg`: `0 ≤ latMis amp μ σ t` for `amp ≥ 0`;
* `td_lamStage_nonneg`: `0 ≤ lamStage L D c` for `L ≥ 0` (any `D`, `c`; `D = 0` gives `0` by division by zero);
* `td_missfun_monotone`: the statement of `td_missfun_mono` (`TdMain`).

Proof plan.
* `td_latMis_mono`: `intro t t' h; unfold latMis`; `Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hμ)`, then
  `pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hσ) (add_le_add_right _ σ) 2`,
  `mul_le_mul_of_nonneg_left _ hamp`.
* `td_latMis_nonneg`: `unfold latMis; positivity` (or `mul_nonneg hamp (sq_nonneg _)`).
* `td_lamStage_nonneg`: `unfold lamStage`; `div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (GwQ1.gOrient_nonneg c)) hL)
  (sq_nonneg D)`.
* `td_missfun_monotone`: `intro t t' h`; `ENNReal.ofReal_le_ofReal`; with `r t = retCos2 (latMis amp μ σ t)`:
  `r t' ≤ r t` by `ta_retCos2_antitone (td_latMis_nonneg ..) (td_latMis_nonneg ..) (td_latMis_mono .. h)`;
  `λ t' ≤ λ t` by `mul_le_mul_of_nonneg_left _ (td_lamStage_nonneg L D c hL)`; `0 ≤ λ t'` by
  `mul_nonneg (td_lamStage_nonneg ..) (ta_retCos2_mem _).1`; then
  `td_ncCdf_antitoneOn d x hx (Set.mem_Ici.2 h0') (Set.mem_Ici.2 h0) hle`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_latMis_mono (amp μ σ : ℝ) (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    Monotone (latMis amp μ σ) := by
  intro t t' h
  unfold latMis
  refine mul_le_mul_of_nonneg_left ?_ hamp
  have hs : Real.sqrt (μ * t) ≤ Real.sqrt (μ * t') :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hμ)
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hσ) (by linarith) 2

theorem td_latMis_nonneg (amp μ σ t : ℝ) (hamp : 0 ≤ amp) : 0 ≤ latMis amp μ σ t := by
  unfold latMis
  exact mul_nonneg hamp (sq_nonneg _)

theorem td_lamStage_nonneg (L D c : ℝ) (hL : 0 ≤ L) : 0 ≤ lamStage L D c := by
  unfold lamStage
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (GwQ1.gOrient_nonneg c)) hL) (sq_nonneg D)

theorem td_missfun_monotone (d : ℕ) (hd : 1 ≤ d) (x L D c amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    Monotone fun t => ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ t)) x) := by
  intro t t' h
  have hr : retCos2 (latMis amp μ σ t') ≤ retCos2 (latMis amp μ σ t) :=
    ta_retCos2_antitone (Set.mem_Ici.2 (td_latMis_nonneg amp μ σ t hamp))
      (Set.mem_Ici.2 (td_latMis_nonneg amp μ σ t' hamp)) (td_latMis_mono amp μ σ hamp hμ hσ h)
  have hle : lamStage L D c * retCos2 (latMis amp μ σ t') ≤ lamStage L D c * retCos2 (latMis amp μ σ t) :=
    mul_le_mul_of_nonneg_left hr (td_lamStage_nonneg L D c hL)
  have h0' : 0 ≤ lamStage L D c * retCos2 (latMis amp μ σ t') :=
    mul_nonneg (td_lamStage_nonneg L D c hL) (ta_retCos2_mem _).1
  have h0 : 0 ≤ lamStage L D c * retCos2 (latMis amp μ σ t) :=
    mul_nonneg (td_lamStage_nonneg L D c hL) (ta_retCos2_mem _).1
  exact ENNReal.ofReal_le_ofReal (td_ncCdf_antitoneOn d x hx (Set.mem_Ici.2 h0') (Set.mem_Ici.2 h0) hle)

end GwPaper.Ct
