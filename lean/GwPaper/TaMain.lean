-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TaRetained
import GwPaper.TaLawProps
import GwPaper.TaCubic
import GwPaper.TaMinkowski
import GwPaper.TaSigmaE
import GwPaper.TaMidgrid
import GwPaper.TaNearest
import GwPaper.TaD4Capture
import GwPaper.TaDirParseval
import GwPaper.TaHeadline
import GwPaper.TaSegment
import GwPaper.TaGridMetric
import GwPaper.TaQformLDL

/-!
# Ta: retained power of the cubic phase (interface of sub-part Ta, group Ct)

Paper ("off-grid interpolation uses either nearest-bin lookup or short four-tap filters, with the resulting
signal loss absorbed rigorously into each stage's certified mismatch") and the retained-power lemmas behind
`vernier/retained.py` (`cos2/1`, `linear/1`) and `plan_law.sigma_e` (R5 Lemma S2).

Statements (all generic over finite weighted samples; no hypotheses beyond the visible ones):
* `ta_retained_cos2` / `ta_retained_lin`: mean-square phase error `≤ m` keeps `≥ cos²(√m)` (resp. `≥ 1 - m`) of the
  power (port of the proved `PruneTree.phase_loss_cos_sqrt` of the Vernier tree, plus the linear law);
* `ta_retCos2_antitone`, `ta_lin_le_cos2`: monotonicity and comparison of the two laws;
* `ta_ms_cubic`: the cubic phase makes the template error exactly linear in the parameter offset, so the
  mean-square phase error about the group means equals the phase-metric quadratic form (no metric approximation);
* `ta_ms_add`: Minkowski (triangle) inequality for the root-mean-square error of a sum of two error patterns;
* `ta_sigmaE`: the segment phase error of a bin read at oversampling `P` with fd and fdd residuals is `≤ sigmaE P y z`
  (R5 Lemma S2) under explicit moment hypotheses on the sample times; `ta_moments_midgrid`: these hold for the
  uniform midpoint grid of `n ≥ 2` samples;
* `ta_nearest_bin`: nearest-bin lookup leaves a frequency residual `≤ 1/(2 P T)`;
* `ta_d4_capture`: the 4-tap matched Dirichlet filter (`coh_segcomb.c`, `eval_one_d4`) keeps `≥ 80/(9π²)` of the
  power of a tone at any fractional offset, for the exact `n`-point DFT kernel (`n ≥ 4`);
* `ta_dirichlet_parseval`: the squared Dirichlet amplitudes over one period of bins sum to 1;
* `ta_retained_cubic` (headline): lattice offset with metric form `≤ amp μ t` plus segment error with
  RMS `≤ √amp σ` keeps `≥ retCos2 (latMis amp μ σ t)` of the power.
Proof plans: see the design notes of part Ta and the package headers; each statement is closed by one `exact` of the package
lemma `<name>_core` (packages `TaRetained`, `TaLawProps`, `TaCubic`, `TaMinkowski`, `TaSigmaE`, `TaMidgrid`,
`TaNearest`, `TaD4Capture`, `TaDirParseval`, `TaHeadline`). Extra statements for Tf (imported here):
`TaSegment` (`ta_ms_le_of_groups`, `ta_segment_midgrid`), `TaGridMetric` (`ta_grid_metric`: discrete vs continuous
metric, factor `1 + 2/n²`), `TaQformLDL` (`ta_qform_le_of_ldl`).
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

/-- cos² law (port of `PruneTree.phase_loss_cos_sqrt`). -/
theorem ta_retained_cos2 (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ)
    (c : γ → ℝ) (hw : IsWeights G s v w) (m : ℝ) (hm : m ≤ (π / 2) ^ 2)
    (hV : msPhase G s v w X c ≤ m) :
    retCos2 m ≤ retPow G s v w X := by
  exact ta_retained_cos2_core G s v w X c hw m hm hV

/-- linear law (`PruneTree.phase_loss`, averaged over groups, any group constants). -/
theorem ta_retained_lin (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ)
    (c : γ → ℝ) (hw : IsWeights G s v w) (m : ℝ) (hV : msPhase G s v w X c ≤ m) :
    retLin m ≤ retPow G s v w X := by
  exact ta_retained_lin_core G s v w X c hw m hV

theorem ta_retCos2_antitone : AntitoneOn retCos2 (Set.Ici 0) := by
  exact ta_retCos2_antitone_core

theorem ta_lin_le_cos2 (m : ℝ) (hm : 0 ≤ m) : retLin m ≤ retCos2 m := by
  exact ta_lin_le_cos2_core m hm

theorem ta_retCos2_mem (m : ℝ) : 0 ≤ retCos2 m ∧ retCos2 m ≤ 1 := by
  exact ta_retCos2_mem_core m

/-- The cubic phase: the radian error `2π φ_{Δθ}(t)` has mean-square error about its weighted group means equal
to the phase-metric quadratic form. -/
theorem ta_ms_cubic (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (t : γ → ι → ℝ)
    (hw : IsWeights G s v w) (Δ : Fin 3 → ℝ) :
    msPhase G s v w (fun g i => 2 * π * cubicPhase Δ (t g i))
        (fun g => ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (t g j))) =
      qform (phaseMetric G s v w t) Δ := by
  exact ta_ms_cubic_core G s v w t hw Δ

/-- Minkowski inequality for root-mean-square phase errors. -/
theorem ta_ms_add (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (hw : IsWeights G s v w)
    (Y Z : γ → ι → ℝ) (cY cZ : γ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : msPhase G s v w Y cY ≤ a ^ 2) (hZ : msPhase G s v w Z cZ ≤ b ^ 2) :
    msPhase G s v w (fun g i => Y g i + Z g i) (fun g => cY g + cZ g) ≤ (a + b) ^ 2 := by
  exact ta_ms_add_core G s v w hw Y Z cY cZ a b ha hb hY hZ

/-- R5 Lemma S2 on one segment (time `t` relative to the segment midpoint, segment length `T`): frequency residual
`|δf| ≤ 1/(2PT)`, fd residual `|δḟ| ≤ y/(2T²)`, fdd residual `|δf̈| ≤ z/(2T³)`; sample weights with the moment
bounds of the continuous uniform law (`Σ w t² ≤ T²/12`, `Σ w (t² - T²/12)² ≤ T⁴/180`, `Σ w t⁶ ≤ T⁶/448`) and
vanishing odd moments. Then the RMS phase error about the constant `2π δḟ T²/24` is `≤ sigmaE P y z`. -/
theorem ta_sigmaE (s : Finset ι) (w : ι → ℝ) (t : ι → ℝ) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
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
  exact ta_sigmaE_core s w t hw0 hw1 T P y z hT hP hy hz hm2 hm4 hm6 ho1 ho3 df dfd dfdd hdf hdfd hdfdd

/-- The uniform midpoint grid of `n ≥ 2` samples on `[-T/2, T/2]` satisfies the moment hypotheses of `ta_sigmaE`
(for `n = 1` the fourth-moment bound fails: `1/144 > 1/180`). -/
theorem ta_moments_midgrid (n : ℕ) (hn : 2 ≤ n) (T : ℝ) (hT : 0 < T) :
    let t : ℕ → ℝ := fun i => T * (((i : ℝ) + 1 / 2) / n - 1 / 2)
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 2 ≤ T ^ 2 / 12) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * (t i ^ 2 - T ^ 2 / 12) ^ 2 ≤ T ^ 4 / 180) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 6 ≤ T ^ 6 / 448) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i * (t i ^ 2 - T ^ 2 / 12) = 0) ∧
    (∑ i ∈ range n, (1 / (n : ℝ)) * t i ^ 3 * (t i ^ 2 - T ^ 2 / 12) = 0) := by
  exact ta_moments_midgrid_core n hn T hT

/-- Nearest-bin lookup in a spectrum of bin width `1/(P T)`: the residual of the rounded bin is `≤ 1/(2PT)`. -/
theorem ta_nearest_bin (P T ν : ℝ) (hP : 0 < P) (hT : 0 < T) :
    |ν - (round (ν * (P * T)) : ℝ) / (P * T)| ≤ 1 / (2 * P * T) := by
  exact ta_nearest_bin_core P T ν hP hT

/-- The 4-tap matched Dirichlet filter (`eval_one_d4`): taps at `kf - 1 .. kf + 2` for a tone at `kf + del`,
weights `sinc(del - (m - 1))` normalised to unit noise gain; with the exact mid-referenced `n`-point kernel the
captured amplitude squared is `≥ Σ_m sinc²(del - (m-1)) ≥ 80/(9π²)` (`≈ 0.9006`, attained at `del = 1/2` in the
sinc limit). -/
theorem ta_d4_capture (n : ℕ) (hn : 4 ≤ n) (del : ℝ) (h0 : 0 ≤ del) (h1 : del < 1) :
    80 / (9 * π ^ 2) ≤
      (∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) * dirN n (del - ((m : ℝ) - 1))) ^ 2 /
        ∑ m ∈ range 4, sincN (del - ((m : ℝ) - 1)) ^ 2 := by
  exact ta_d4_capture_core n hn del h0 h1

/-- Parseval for the mid-referenced Dirichlet kernel: over one period of `n` bins the squared amplitudes of a unit
tone sum to `1`. -/
theorem ta_dirichlet_parseval (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ j ∈ range n, dirN n (x - j) ^ 2 = 1 := by
  exact ta_dirichlet_parseval_core n hn x

/-- **Headline (Ta).** A template at parameter offset `Δ` from the source with phase-metric form `≤ amp μ t`, whose
per-segment reading adds a phase error `Z` with mean-square error `≤ amp σ²`, keeps at least
`retCos2 (latMis amp μ σ t)` of the power. -/
theorem ta_retained_cubic (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (tm : γ → ι → ℝ)
    (hw : IsWeights G s v w) (Δ : Fin 3 → ℝ) (Z : γ → ι → ℝ) (cZ : γ → ℝ) (amp μ σ t : ℝ)
    (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (hmet : qform (phaseMetric G s v w tm) Δ ≤ amp * (μ * t))
    (hZ : msPhase G s v w Z cZ ≤ amp * σ ^ 2) :
    retCos2 (latMis amp μ σ t) ≤ retPow G s v w (fun g i => 2 * π * cubicPhase Δ (tm g i) + Z g i) := by
  exact ta_retained_cubic_core G s v w tm hw Δ Z cZ amp μ σ t hamp hμ hσ ht hmet hZ

end GwPaper.Ct
