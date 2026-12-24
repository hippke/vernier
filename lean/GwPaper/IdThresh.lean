-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IdSize
import GwPaper.IdSizeLeafA3hi
import GwPaper.IdSizeLeafA1hi
import GwPaper.IdSizeLeafA2lo
import GwPaper.IdSizeLeafA3lo
import GwPaper.IdSizeLeafA1lo
import GwQ1.Certificate

/-!
# IdThresh (sub-part Id, group Ik): sizes of the six bracket thresholds

`N = nCells`. Thresholds `t_hi` (size `≤ α`) and `t_lo` (size `> α`):
`α = 1%`: `121.5926` (`GwQ1.tThr`, leaf `GwQ1.size_cert_exact`) / `121.592` (leaf `id_leaf_A2lo`);
`α = 0.1%`: `126.2811` (`id_leaf_A3hi`) / `126.2809` (`id_leaf_A3lo`);
`α = 10%`: `116.8140` (`id_leaf_A1hi`) / `116.8137` (`id_leaf_A1lo`).
Float sizes: `0.0099986`, `0.0100015`, `0.00099995`, `0.00100005`, `0.0999949`, `0.1000089`.

## Proof plan (never let `norm_num`/`simp` see a power `^ nCells` or `^ GwQ1.Ncells` on reals)
* `t_hi` cases: `id_maxSize_le_of_pow (by norm_num) h` with `h : 1 - α ≤ (1 - GwQ1.chiSf 1 t)^nCells`, obtained by
  `rw [GwQ1.chiSf_one]; exact id_leaf_A3hi` (the leaf is literally `GwQ1.chiSf_one` unfolded at the same numeral).
  For `1%`: `GwQ1.size_cert_exact : 1 - 1/100 ≤ (1 - chiSf 1 tThr)^GwQ1.Ncells`; rewrite
  `GwQ1.tThr = 1215926/10000` (`unfold GwQ1.tThr; norm_num`, as a separate `have`) and the exponent
  `GwQ1.Ncells = nCells` (`have hN : GwQ1.Ncells = nCells := by norm_num [GwQ1.Ncells, nCells, GwQ2.nCells]`; `rw [hN] at h`).
* `t_lo` cases: `id_lt_maxSize_of_pow (by norm_num) h` with `h : ¬ (1 - α ≤ (1 - GwQ1.chiSf 1 t)^nCells)` from
  `rw [GwQ1.chiSf_one]; exact id_leaf_A2lo` (etc.). Keep the `¬ ≤` form (a `<` with `^ nCells` breaks the elaborator).
-/

open Real

noncomputable section

namespace GwPaper.Ik

theorem idt_hi_a2 : maxSize nCells (1215926 / 10000) ≤ 1 / 100 := by
  have ht : GwQ1.tThr = 1215926 / 10000 := by
    unfold GwQ1.tThr
    norm_num
  have hN : GwQ1.Ncells = nCells := by
    norm_num [GwQ1.Ncells, nCells, GwQ2.nCells]
  have h := GwQ1.size_cert_exact
  rw [ht, hN] at h
  exact id_maxSize_le_of_pow (by norm_num) h

theorem idt_lo_a2 : (1 / 100 : ℝ) < maxSize nCells (121592 / 1000) := by
  have h : ¬ ((1 - 1 / 100 : ℝ) ≤ (1 - GwQ1.chiSf 1 (121592 / 1000)) ^ nCells) := by
    rw [GwQ1.chiSf_one]
    exact id_leaf_A2lo
  exact id_lt_maxSize_of_pow (by norm_num) h

theorem idt_hi_a3 : maxSize nCells (1262811 / 10000) ≤ 1 / 1000 := by
  have h : (1 - 1 / 1000 : ℝ) ≤ (1 - GwQ1.chiSf 1 (1262811 / 10000)) ^ nCells := by
    rw [GwQ1.chiSf_one]
    exact id_leaf_A3hi
  exact id_maxSize_le_of_pow (by norm_num) h

theorem idt_lo_a3 : (1 / 1000 : ℝ) < maxSize nCells (1262809 / 10000) := by
  have h : ¬ ((1 - 1 / 1000 : ℝ) ≤ (1 - GwQ1.chiSf 1 (1262809 / 10000)) ^ nCells) := by
    rw [GwQ1.chiSf_one]
    exact id_leaf_A3lo
  exact id_lt_maxSize_of_pow (by norm_num) h

theorem idt_hi_a1 : maxSize nCells (1168140 / 10000) ≤ 1 / 10 := by
  have h : (1 - 1 / 10 : ℝ) ≤ (1 - GwQ1.chiSf 1 (1168140 / 10000)) ^ nCells := by
    rw [GwQ1.chiSf_one]
    exact id_leaf_A1hi
  exact id_maxSize_le_of_pow (by norm_num) h

theorem idt_lo_a1 : (1 / 10 : ℝ) < maxSize nCells (1168137 / 10000) := by
  have h : ¬ ((1 - 1 / 10 : ℝ) ≤ (1 - GwQ1.chiSf 1 (1168137 / 10000)) ^ nCells) := by
    rw [GwQ1.chiSf_one]
    exact id_leaf_A1lo
  exact id_lt_maxSize_of_pow (by norm_num) h

end GwPaper.Ik
