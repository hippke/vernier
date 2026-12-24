-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdAbelLim
import GwPaper.TdChiTail

/-!
# TdNcxMono: the miss probability `ncCdf d λ x` decreases in the non-centrality `λ ≥ 0`

`ncCdf d λ x = 1 - Σ' j poisW (λ/2) j · chiSf (d-1+j) x`, and `a_j = chiSf (d-1+j) x` is nondecreasing in `j`
(`GwQ1.chiSf_mono_index`) with values in `[0,1]`: the Poisson mixture is nondecreasing in `λ/2` (`td_poisMix_mono`).
No condition on `d` is needed (for `d = 0`, `d - 1 = 0`).

Proof plan. `intro u hu v hv huv`; `simp only [ncCdf]`; `sub_le_sub_left _ 1`; apply
`td_poisMix_mono (fun j => GwQ1.chiSf (d - 1 + j) x) ha h0 h1` at `u/2 ≤ v/2` (`div_le_div_of_nonneg_right huv`,
`u/2, v/2 ∈ Ici 0` by `div_nonneg`), where `ha : Monotone _` is
`fun i j hij => GwQ1.chiSf_mono_index hx (Nat.add_le_add_left hij _)`, `h0 = GwQ1.chiSf_nonneg _ hx`,
`h1 = td_chiSf_le_one _ x hx`.

Checked (compiles):
```
intro u hu v hv huv
simp only [ncCdf]
have hu' : (0:ℝ) ≤ u / 2 := div_nonneg hu (by norm_num)
have hv' : (0:ℝ) ≤ v / 2 := div_nonneg hv (by norm_num)
have := td_poisMix_mono (fun j => GwQ1.chiSf (d - 1 + j) x)
  (fun i j hij => GwQ1.chiSf_mono_index hx (Nat.add_le_add_left hij _))
  (fun j => GwQ1.chiSf_nonneg _ hx) (fun j => td_chiSf_le_one _ x hx) hu' hv'
  (div_le_div_of_nonneg_right huv (by norm_num))
simp only at this
linarith
```
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ncCdf_antitoneOn (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    AntitoneOn (fun lam => ncCdf d lam x) (Set.Ici 0) := by
  intro u hu v hv huv
  simp only [ncCdf]
  have hu' : (0:ℝ) ≤ u / 2 := div_nonneg hu (by norm_num)
  have hv' : (0:ℝ) ≤ v / 2 := div_nonneg hv (by norm_num)
  have := td_poisMix_mono (fun j => GwQ1.chiSf (d - 1 + j) x)
    (fun i j hij => GwQ1.chiSf_mono_index hx (Nat.add_le_add_left hij _))
    (fun j => GwQ1.chiSf_nonneg _ hx) (fun j => td_chiSf_le_one _ x hx) hu' hv'
    (div_le_div_of_nonneg_right huv (by norm_num))
  simp only at this
  linarith

end GwPaper.Ct
