-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaSigmaE
import GwPaper.TaMidgrid

/-!
# Ta package `TaSegment`: segment errors on the midpoint grid, and from segments to `msPhase`
(extra statements for Tf's `hZ`)

* `ta_ms_le_of_groups`: if every group's weighted mean square about `c g` is `≤ b`, then `msPhase ≤ b`.
* `ta_segment_midgrid`: on the uniform midpoint grid of `n ≥ 2` samples of a segment of length `T`, residuals
  `|δf| ≤ 1/(2PT)`, `|δḟ| ≤ y/(2T²)`, `|δf̈| ≤ z/(2T³)` give mean-square radian error `≤ sigmaE P y z ^ 2` about the
  constant `2π δḟ T²/24`.
Together: a stage whose segments are read on midpoint grids with these residuals has `msPhase ≤ sigmaE² `, i.e. Tf's
`hZ` with `amp ≥ 1`, `σ = sigmaE P y z` — PROVIDED the executor's residuals are bounded as stated (see the report:
the executed `P` is the spectra's `P`, not the design's `P_f`).

## Proof plan
* `ta_ms_le_of_groups`: `msPhase = Σ v g · E_g ≤ Σ v g · b = b` (`Finset.sum_le_sum` with
  `mul_le_mul_of_nonneg_left (h g hg) (hw.1 g hg)`, then `← Finset.sum_mul`, `hw.2.1`).
* `ta_segment_midgrid`: `obtain ⟨h2, h4, h6, h1, h3⟩ := ta_moments_midgrid_core n hn T hT`, then
  `ta_sigmaE_core (range n) (fun _ => 1/n) (fun i => T * taTau n i)` with `hw0` (`positivity`) and
  `hw1 : Σ_{i<n} 1/n = 1` (`Finset.sum_const`, `card_range`, `nsmul_eq_mul`, `field_simp`). The `let` of the moments
  lemma unfolds definitionally to `T * taTau n i` (`taTau` unfolds by `rfl`/`simp only [taTau]`).
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

theorem ta_ms_le_of_groups (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hw : IsWeights G s v w) (Z : γ → ι → ℝ) (c : γ → ℝ) (b : ℝ)
    (h : ∀ g ∈ G, ∑ i ∈ s g, w g i * (Z g i - c g) ^ 2 ≤ b) :
    msPhase G s v w Z c ≤ b := by
  obtain ⟨hv0, hv1, _, _⟩ := hw
  unfold msPhase
  calc ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (Z g i - c g) ^ 2
      ≤ ∑ g ∈ G, v g * b :=
        Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (h g hg) (hv0 g hg))
    _ = b := by rw [← Finset.sum_mul, hv1, one_mul]

theorem ta_segment_midgrid (n : ℕ) (hn : 2 ≤ n) (T P y z : ℝ) (hT : 0 < T) (hP : 0 < P) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (df dfd dfdd : ℝ) (hdf : |df| ≤ 1 / (2 * P * T)) (hdfd : |dfd| ≤ y / (2 * T ^ 2))
    (hdfdd : |dfdd| ≤ z / (2 * T ^ 3)) :
    ∑ i ∈ range n, (1 / (n : ℝ)) *
        (2 * π * (df * (T * taTau n i) + dfd * (T * taTau n i) ^ 2 / 2 + dfdd * (T * taTau n i) ^ 3 / 6)
          - 2 * π * dfd * T ^ 2 / 24) ^ 2
      ≤ sigmaE P y z ^ 2 := by
  obtain ⟨hm2, hm4, hm6, ho1, ho3⟩ := ta_moments_midgrid_core n hn T hT
  have hw0 : ∀ i ∈ range n, (0 : ℝ) ≤ 1 / (n : ℝ) := fun i _ => by positivity
  have hw1 : ∑ i ∈ range n, (1 / (n : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN0 : (n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  exact ta_sigmaE_core (range n) (fun _ => 1 / (n : ℝ)) (fun i => T * taTau n i) hw0 hw1 T P y z hT hP hy hz
    hm2 hm4 hm6 ho1 ho3 df dfd dfdd hdf hdfd hdfdd

end GwPaper.Ct
