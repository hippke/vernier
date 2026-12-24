-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IbMain
import GwPaper.IcMain
import GwQ5.Main
import GwPaper.IdRatios

/-!
# Id (group Ik): depth conventions of Sect. 2.1, precise interval versions

Paper: "Alternative conventions rescale depths almost uniformly, with `D50 ≈ 1.56 D90`, `D95 ≈ 0.94 D90` and a `2 %`
shift per decade in false-alarm probability". Formalised for the paper's independent-cell model
(`N = 4.1177·10^22` cells, population over `c = |cos ι| ~ U(0,1)`) and the max-statistic test, with depth
`maxDepth N α x` (largest depth at which a max test of size `≤ α` detects the planted cell for a fraction `x` of the
population; signal-cell detection, the convention of the 145.26 row of Table 1). Float values
`D50 = 226.927`, `D90 = 145.2635`, `D95 = 137.137` at `α = 1%`;
`D90 = 142.545` at `0.1%`, `148.200` at `10%`; ratios `1.5622`, `0.9441`, `1.0202`, `1.0191`.
The "almost uniform rescaling of all designs and rankings" is an empirical statement (out of scope).

Interface of sub-part Id (frozen; proofs in `GwPaper/Id*.lean`, see the design notes of part Id): brackets of five depths and the
four ratio statements. Numeric inputs: `GwQ5.hpow_kernel`, `GwQ1.size_cert_exact` and Ic's `ic_det_*`;
the threshold-size leaves are Id's own packages.

## Proof plan (assembly; see the design notes of part Id)
Every theorem is one line from the Id packages (identical statements under other names; tested glue):
`id_maxSize_eq := idz_maxSize_eq n ht` (`IdSize`), `id_sigDet_eq := idg_sigDet_eq D ht` (`IdSigDet`),
`id_D90 := idd_D90`, `id_D50 := idd_D50`, `id_D95 := idd_D95`, `id_D90a3 := idd_D90a3`, `id_D90a1 := idd_D90a1`
(`IdDepths`), `id_ratio_D50 := idr_ratio_D50`, `id_ratio_D95 := idr_ratio_D95`,
`id_ratio_decade_up := idr_ratio_decade_up`, `id_ratio_decade_down := idr_ratio_decade_down` (`IdRatios`).
Package order: `IdSize`, `IdNumTools`, `IdSizeLeafA3hi`, `IdSizeLeafA1hi`, `IdSizeLeafA2lo`, `IdSizeLeafA3lo`,
`IdSizeLeafA1lo`, `IdQtailMono`, `IdRiemann`, `IdSigDet`, `IdSigBounds`, `IdBracket`, `IdThresh`, `IdDepths`,
`IdRatios`, `IdMain` (`IdSigBounds` needs `IbMain`; `IdDepths` needs `IcMain`).
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ik

/-- Exact size of the max test (from `GwQ1.maxTest_size_exact`). -/
theorem id_maxSize_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : maxSize n t = 1 - (1 - GwQ1.chiSf 1 t) ^ n := by
  exact idz_maxSize_eq n ht

/-- The detection probability as an orientation integral of the Poisson-series tail. -/
theorem id_sigDet_eq (D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sigDet D t = ∫ c in (0 : ℝ)..1, GwQ1.Qtail t (GwQ1.lamOf D c) := by
  exact idg_sigDet_eq D ht

/-- `145.26 ≤ D90(1%) ≤ 145.3`. -/
theorem id_D90 : (7263 / 50 : ℝ) ≤ maxDepth nCells (1 / 100) (9 / 10) ∧
    maxDepth nCells (1 / 100) (9 / 10) ≤ 1453 / 10 := by
  exact idd_D90

/-- `226.85 ≤ D50(1%) ≤ 227`. -/
theorem id_D50 : (22685 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (1 / 2) ∧
    maxDepth nCells (1 / 100) (1 / 2) ≤ 227 := by
  exact idd_D50

/-- `137.1 ≤ D95(1%) ≤ 137.2`. -/
theorem id_D95 : (1371 / 10 : ℝ) ≤ maxDepth nCells (1 / 100) (19 / 20) ∧
    maxDepth nCells (1 / 100) (19 / 20) ≤ 1372 / 10 := by
  exact idd_D95

/-- `142.5 ≤ D90(0.1%) ≤ 142.6`. -/
theorem id_D90a3 : (1425 / 10 : ℝ) ≤ maxDepth nCells (1 / 1000) (9 / 10) ∧
    maxDepth nCells (1 / 1000) (9 / 10) ≤ 1426 / 10 := by
  exact idd_D90a3

/-- `148.15 ≤ D90(10%) ≤ 148.25`. -/
theorem id_D90a1 : (14815 / 100 : ℝ) ≤ maxDepth nCells (1 / 10) (9 / 10) ∧
    maxDepth nCells (1 / 10) (9 / 10) ≤ 14825 / 100 := by
  exact idd_D90a1

/-- **`D50 ≈ 1.56 D90`**: `1.56 ≤ D50/D90 ≤ 1.565` (size `1%`). -/
theorem id_ratio_D50 :
    (156 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (1 / 2) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 100) (1 / 2) / maxDepth nCells (1 / 100) (9 / 10) ≤ 1565 / 1000 := by
  exact idr_ratio_D50

/-- **`D95 ≈ 0.94 D90`**: `0.94 ≤ D95/D90 ≤ 0.945` (size `1%`). -/
theorem id_ratio_D95 :
    (94 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (19 / 20) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 100) (19 / 20) / maxDepth nCells (1 / 100) (9 / 10) ≤ 945 / 1000 := by
  exact idr_ratio_D95

/-- **2 % per decade (up)**: `1.015 ≤ D90(10%)/D90(1%) ≤ 1.025`. -/
theorem id_ratio_decade_up :
    (1015 / 1000 : ℝ) ≤ maxDepth nCells (1 / 10) (9 / 10) / maxDepth nCells (1 / 100) (9 / 10) ∧
      maxDepth nCells (1 / 10) (9 / 10) / maxDepth nCells (1 / 100) (9 / 10) ≤ 1025 / 1000 := by
  exact idr_ratio_decade_up

/-- **2 % per decade (down)**: `1.015 ≤ D90(1%)/D90(0.1%) ≤ 1.025`. -/
theorem id_ratio_decade_down :
    (1015 / 1000 : ℝ) ≤ maxDepth nCells (1 / 100) (9 / 10) / maxDepth nCells (1 / 1000) (9 / 10) ∧
      maxDepth nCells (1 / 100) (9 / 10) / maxDepth nCells (1 / 1000) (9 / 10) ≤ 1025 / 1000 := by
  exact idr_ratio_decade_down

end GwPaper.Ik
