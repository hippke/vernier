-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbCapRot
import GwPaper.TbCapSlice
import GwPaper.TbCapInt

/-!
# Tb: the cap volume bound (assembly; no package, proved here from `TbCapRot`, `TbCapSlice`, `TbCapInt`)

`tb_cap_le`: the part of the ball `sqn x ≤ ρ²` beyond the plane `⟨a, x⟩ = d` (`a` a unit vector, `d ≥ 0`) has
volume `capVol ρ d` (here stated as `≤`, as needed by `tb_cdf_lower`); in fact equality holds.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cap_eq (a : Fin 3 → ℝ) (ha : sqn a = 1) (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2 ∧ d ≤ ∑ i, a i * x i} = ENNReal.ofReal (capVol ρ d) := by
  rw [tb_cap_rot a ha ρ d, tb_cap_slice ρ d hρ hd, tb_cap_int ρ d hρ hd]

theorem tb_cap_le (a : Fin 3 → ℝ) (ha : sqn a = 1) (ρ d : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    volume {x : Fin 3 → ℝ | sqn x ≤ ρ ^ 2 ∧ d ≤ ∑ i, a i * x i} ≤ ENNReal.ofReal (capVol ρ d) :=
  (tb_cap_eq a ha ρ d hρ hd).le

end GwPaper.Ct
