-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IdBracket
import GwPaper.IdSigBounds
import GwPaper.IdThresh
import GwPaper.IcMain
import GwQ5.Main

/-!
# IdDepths (sub-part Id, group Ik): the five depth brackets

Same statements as `id_D90 … id_D90a1` of `IdMain` (proved there by `exact idd_…`).
Each is `id_bracket` with the size facts of `IdThresh` and the detection sums of Ic (`ic_det_lo_*`, `ic_det_hi_*`)
or GwQ5 (`hpow_kernel` for `D90(1%) ≥ 145.26`), converted by `id_sigDet_ge_left` / `id_sigDet_le_right`.
Float detection values at the bracket ends (all ten sides hold, margins
`2.25e-5 … 3.8e-4`).

| theorem | α | x | D_lo, t_hi | D_hi, t_lo | lower sum | upper sum |
|---|---|---|---|---|---|---|
| `idd_D90`   | 1/100  | 9/10  | 7263/50, 1215926/10000 | 1453/10, 121592/1000 | `GwQ5.hpow_kernel` | `ic_det_hi_D90` |
| `idd_D50`   | 1/100  | 1/2   | 22685/100, 1215926/10000 | 227, 121592/1000 | `ic_det_lo_D50` | `ic_det_hi_D50` |
| `idd_D95`   | 1/100  | 19/20 | 1371/10, 1215926/10000 | 1372/10, 121592/1000 | `ic_det_lo_D95` | `ic_det_hi_D95` |
| `idd_D90a3` | 1/1000 | 9/10  | 1425/10, 1262811/10000 | 1426/10, 1262809/10000 | `ic_det_lo_D90a3` | `ic_det_hi_D90a3` |
| `idd_D90a1` | 1/10   | 9/10  | 14815/100, 1168140/10000 | 14825/100, 1168137/10000 | `ic_det_lo_D90a1` | `ic_det_hi_D90a1` |

## Proof plan (pattern, `idd_D50`)
```
obtain ⟨K, J, hK, hlo⟩ := ic_det_lo_D50
obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D50
exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a2
  (hlo.trans (id_sigDet_ge_left _ (by norm_num) J hK)) (by norm_num) idt_lo_a2
  ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)
```
For `idd_D90` the lower sum is `GwQ5.hpow_kernel : 9/10 ≤ (Σ_{k<20000} Bnd 110 tThr (lamOf Dk (k/(20000:ℕ))))/(20000:ℕ)`;
rewrite `GwQ5.Dk = 7263/50` (`rfl` or `unfold GwQ5.Dk`) and `GwQ1.tThr = 1215926/10000` (`unfold GwQ1.tThr; norm_num`,
as a separate `have`, then `rw … at h`), then `h.trans (id_sigDet_ge_left (7263/50) (by norm_num) 110 (K := 20000) (by norm_num))`.
If the elaborated node `↑k / ↑(20000:ℕ)` does not match syntactically, use `convert … using 4` or `Nat.cast_ofNat`.
-/

open MeasureTheory Real Finset

noncomputable section

namespace GwPaper.Ik

/-- `145.26 ≤ D90(1%) ≤ 145.3`. -/
theorem idd_D90 : (7263 / 50 : ℝ) ≤ maxDepth nCells (1 / 100) (9 / 10) ∧
    maxDepth nCells (1 / 100) (9 / 10) ≤ 1453 / 10 := by
  obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D90
  have ht : GwQ1.tThr = 1215926 / 10000 := by
    unfold GwQ1.tThr
    norm_num
  have hD : GwQ5.Dk = 7263 / 50 := rfl
  have h := GwQ5.hpow_kernel
  rw [ht, hD] at h
  exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a2
    (h.trans (id_sigDet_ge_left (7263 / 50) (by norm_num) 110 (K := 20000) (by norm_num))) (by norm_num) idt_lo_a2
    ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)

/-- `226.85 ≤ D50(1%) ≤ 227`. -/
theorem idd_D50 : (22685 / 100 : ℝ) ≤ maxDepth nCells (1 / 100) (1 / 2) ∧
    maxDepth nCells (1 / 100) (1 / 2) ≤ 227 := by
  obtain ⟨K, J, hK, hlo⟩ := ic_det_lo_D50
  obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D50
  exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a2
    (hlo.trans (id_sigDet_ge_left _ (by norm_num) J hK)) (by norm_num) idt_lo_a2
    ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)

/-- `137.1 ≤ D95(1%) ≤ 137.2`. -/
theorem idd_D95 : (1371 / 10 : ℝ) ≤ maxDepth nCells (1 / 100) (19 / 20) ∧
    maxDepth nCells (1 / 100) (19 / 20) ≤ 1372 / 10 := by
  obtain ⟨K, J, hK, hlo⟩ := ic_det_lo_D95
  obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D95
  exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a2
    (hlo.trans (id_sigDet_ge_left _ (by norm_num) J hK)) (by norm_num) idt_lo_a2
    ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)

/-- `142.5 ≤ D90(0.1%) ≤ 142.6`. -/
theorem idd_D90a3 : (1425 / 10 : ℝ) ≤ maxDepth nCells (1 / 1000) (9 / 10) ∧
    maxDepth nCells (1 / 1000) (9 / 10) ≤ 1426 / 10 := by
  obtain ⟨K, J, hK, hlo⟩ := ic_det_lo_D90a3
  obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D90a3
  exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a3
    (hlo.trans (id_sigDet_ge_left _ (by norm_num) J hK)) (by norm_num) idt_lo_a3
    ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)

/-- `148.15 ≤ D90(10%) ≤ 148.25`. -/
theorem idd_D90a1 : (14815 / 100 : ℝ) ≤ maxDepth nCells (1 / 10) (9 / 10) ∧
    maxDepth nCells (1 / 10) (9 / 10) ≤ 14825 / 100 := by
  obtain ⟨K, J, hK, hlo⟩ := ic_det_lo_D90a1
  obtain ⟨K', J', hK', hhi⟩ := ic_det_hi_D90a1
  exact id_bracket (by norm_num) (by norm_num) (by norm_num) idt_hi_a1
    (hlo.trans (id_sigDet_ge_left _ (by norm_num) J hK)) (by norm_num) idt_lo_a1
    ((id_sigDet_le_right _ (by norm_num) J' hK').trans_lt hhi)

end GwPaper.Ik
