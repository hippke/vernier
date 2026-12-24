-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TbCellFund
import GwPaper.TbCellOpen
import GwPaper.TbCellClosed
import GwPaper.TbBoxCell
import GwPaper.TbCovRad
import GwPaper.TbBall
import GwPaper.TbCap
import GwPaper.TbCdfLower
import GwPaper.TbAtoms
import GwPaper.TbWeights
import GwPaper.TbOffsetAvg
import GwPaper.TbCube

/-!
# Tb: cell-averaged retained power under a uniform shift (interface of sub-part Tb, group Ct)

Paper ("independent random vector shifts applied to each stage's template lattice render any source's
intra-cell offset uniform, allowing detection power to be certified with the cell-averaged phase-loss bound").
Sources: `plan_law.bcc_cdf_lb`, `plan_law.offset_law`, `twins.a3star_cdf_lower`, `twins.offset_law`;
`GwReach/Shift.lean` (`map_offset_unif`: the offset of every fixed source is uniform on the rule cell).

Statements:
* `tb_exists_fundCell`: the BCC lattice has a measurable fundamental cell `F` with `truncOctOpen ⊆ F ⊆ truncOct`
  (nearest-point rule with a translation-invariant tie-break);
* `tb_volume_fundCell`: every measurable fundamental cell of the BCC lattice has volume 4;
* `tb_truncOct_sqn`: the covering radius of `truncOct` is `√5/2` (`sqn x ≤ 5/4`);
* `tb_cap_volume`: the part of the Euclidean ball of radius `ρ` beyond the plane at distance `d ≥ 0` has volume
  `≤ capVol ρ d`; `tb_ball_volume`: the ball has volume `4π ρ³/3`;
* `tb_cdf_lower`: `bccCdfLb t ≤ P(sqn δ ≤ (5/4) t)` for `δ` uniform on any such cell (the certificate's offset law);
* `tb_atoms_le`: discretisation of a monotone function's average by right-endpoint atoms whose CDF values are
  certified lower bounds (Abel summation);
* `tb_offset_avg` (headline): for EVERY source position `θ` and every measurable fundamental cell `F'` of the
  shift law, the offset average of any nondecreasing finite function of the normalised offset `t` is at most the
  certificate's atom sum `Σ_j bccW n j · m((j+1)/n)`.
Proof plans: the design notes of part Tb; the proofs below only cite the package lemmas (the design notes of part Tb, packages
`Tb*.lean`). For the executor's shift law (uniform on the cube `[0,2)³`, two BCC cells) see `tb_offset_avg_cube`
in `TbCube.lean`.
-/

open MeasureTheory Real Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_exists_fundCell :
    ∃ F : Set (Fin 3 → ℝ), GwReach.IsFundCell bccHom F ∧ MeasurableSet F ∧ F ⊆ truncOct ∧
      truncOctOpen ⊆ F := by
  exact ⟨tbCell, tb_cell_fund, tb_measurableSet_cell, tb_cell_sub_truncOct, tb_open_sub_cell⟩

theorem tb_volume_fundCell (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F) :
    volume F = 4 := by
  exact tb_vol_fund F hF hFm

theorem tb_truncOct_sqn (x : Fin 3 → ℝ) (hx : x ∈ truncOct) : sqn x ≤ 5 / 4 := by
  exact tb_cov_rad x hx

theorem tb_ball_volume (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2} = ENNReal.ofReal (4 * π / 3 * ρ ^ 3) := by
  exact tb_vol_ball3 ρ hρ

theorem tb_cap_volume (a : Fin 3 → ℝ) (ha : sqn a = 1) (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2 ∧ d ≤ ∑ i, a i * x i} ≤ ENNReal.ofReal (capVol ρ d) := by
  exact tb_cap_le a ha ρ d hρ hd

/-- The certified offset law of the A3* lattice. -/
theorem tb_cdf_lower (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (t : ℝ) :
    ENNReal.ofReal (bccCdfLb t) ≤ GwReach.cellUnif volume F {x | sqn x ≤ 5 / 4 * t} := by
  exact tb_cdf_lb_aux F hF hFm hsub hsup t

/-- Right-endpoint atom discretisation of the average of a nondecreasing function. -/
theorem tb_atoms_le {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (T : Ω → ℝ)
    (hT : Measurable T) (n : ℕ) (hn : 1 ≤ n) (tj Fj : ℕ → ℝ) (htj : Monotone tj) (hF : Monotone Fj)
    (hF0 : 0 ≤ Fj 0) (hFn : Fj (n - 1) = 1)
    (hcdf : ∀ j < n, ENNReal.ofReal (Fj j) ≤ ρ {ω | T ω ≤ tj j}) (hTn : ∀ ω, T ω ≤ tj (n - 1))
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) (hmfin : ∀ x, m x ≠ ⊤) :
    ∫⁻ ω, m (T ω) ∂ρ ≤
      ∑ j ∈ range n, ENNReal.ofReal (Fj j - (if j = 0 then 0 else Fj (j - 1))) * m (tj j) := by
  exact tb_atoms_aux ρ T hT n hn tj Fj htj hF hF0 hFn hcdf hTn m hm hmfin

/-- The atom weights are a probability vector. -/
theorem tb_bccW_nonneg_sum (n : ℕ) (hn : 1 ≤ n) :
    (∀ j, 0 ≤ bccW n j) ∧ ∑ j ∈ range n, bccW n j = 1 := by
  exact tb_weights n hn

/-- **Headline (Tb).** For every source position `θ` (c-space coordinates of the stage lattice), every rule cell
`F` with `truncOctOpen ⊆ F ⊆ truncOct`, every measurable fundamental cell `F'` carrying the uniform shift, and every
nondecreasing finite `m`, the shift average of `m` at the normalised squared offset `t = sqn(δ)/(5/4)` of the rule
template is at most the certificate's atom sum. -/
theorem tb_offset_avg (F F' : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (hF' : GwReach.IsFundCell bccHom F')
    (hF'm : MeasurableSet F') (θ : Fin 3 → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) (hmfin : ∀ x, m x ≠ ⊤) :
    ∫⁻ u, m (sqn (GwReach.cellRep hF (θ - u)) / (5 / 4)) ∂(GwReach.cellUnif volume F') ≤
      ∑ j ∈ range n, ENNReal.ofReal (bccW n j) * m (((j : ℝ) + 1) / n) := by
  exact tb_offset_avg_aux F F' hF hFm hsub hsup hF' hF'm θ n hn m hm hmfin

end GwPaper.Ct
