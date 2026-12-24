-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab03: sup certificate on the slab `c ∈ [3/2, 2]` (kernel leaf)

Box `a ∈ [-53/2, 53/2]`, `b ∈ [0, 9]`, `c ∈ [3/2, 2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
Plan: `have := cj_chk_sup_sound 2 lo hi d (by decide +kernel)` with `lo = ![-4A, 0, 4c₀]`, `hi = ![4A, 4B, 4c₁]`
(scale `2^{-2}`), then `convert this using 2` and `norm_num` on the coordinates (`Fin` cases, `Matrix.cons_val_*`).
If one `decide +kernel` exceeds the 6 GB cap, split the box in `a` (and `b`) into sub-boxes, one theorem each, and
glue with `cj_box_split` (memory is per declaration). Choose the depth `d` from the Python mirror of the checker
(see `CjChkCode`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Reduction of a sub-box to the kernel checker (scale `2^{-2}`). -/
theorem cjsupslab03_leaf (lo hi : Fin 3 → ℤ) (d : ℕ) (h : cjChkSup 2 lo hi d = true) :
    CjBoxSupCert (fun i => ((lo i : ℤ) : ℝ) / 4) (fun i => ((hi i : ℤ) : ℝ) / 4) := by
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  simpa only [h4] using cj_chk_sup_sound 2 lo hi d h

/-- Gluing two integer sub-boxes split at `t / 4` along coordinate `i` (`cj_box_split`). -/
theorem cjsupslab03_split (lo hi lo2 hi1 : Fin 3 → ℤ) (i : Fin 3) (t : ℤ)
    (e2 : lo2 = Function.update lo i t) (e1 : hi1 = Function.update hi i t)
    (h1 : CjBoxSupCert (fun j => ((lo j : ℤ) : ℝ) / 4) (fun j => ((hi1 j : ℤ) : ℝ) / 4))
    (h2 : CjBoxSupCert (fun j => ((lo2 j : ℤ) : ℝ) / 4) (fun j => ((hi j : ℤ) : ℝ) / 4)) :
    CjBoxSupCert (fun j => ((lo j : ℤ) : ℝ) / 4) (fun j => ((hi j : ℤ) : ℝ) / 4) := by
  subst e1 e2
  refine cj_box_split _ _ i ((t : ℝ) / 4) ?_ ?_
  · convert h1 using 1
    funext j; simp only [Function.update_apply]; split_ifs <;> rfl
  · convert h2 using 1
    funext j; simp only [Function.update_apply]; split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
/-- Sub-box 0 (mirror: depth 5, ≈ 7700 ops). -/
theorem cjsupslab03_l00 :
    CjBoxSupCert (fun i => (((![-106, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![-53, 36, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 1 (mirror: depth 5, ≈ 14292 ops). -/
theorem cjsupslab03_l01 :
    CjBoxSupCert (fun i => (((![-53, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![-27, 18, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 2 (mirror: depth 7, ≈ 55892 ops). -/
theorem cjsupslab03_l02 :
    CjBoxSupCert (fun i => (((![-27, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![-14, 9, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 7 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 3 (mirror: depth 9, ≈ 183998 ops). -/
theorem cjsupslab03_l03 :
    CjBoxSupCert (fun i => (((![-14, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![0, 9, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 9 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 4 (mirror: depth 5, ≈ 39740 ops). -/
theorem cjsupslab03_l04 :
    CjBoxSupCert (fun i => (((![-27, 9, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![-14, 18, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 5 (mirror: depth 7, ≈ 188110 ops). -/
theorem cjsupslab03_l05 :
    CjBoxSupCert (fun i => (((![-14, 9, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![0, 13, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 7 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 6 (mirror: depth 5, ≈ 52104 ops). -/
theorem cjsupslab03_l06 :
    CjBoxSupCert (fun i => (((![-14, 13, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![0, 18, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 7 (mirror: depth 5, ≈ 9612 ops). -/
theorem cjsupslab03_l07 :
    CjBoxSupCert (fun i => (((![-53, 18, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![0, 36, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 5 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 8 (mirror: depth 7, ≈ 83642 ops). -/
theorem cjsupslab03_l08 :
    CjBoxSupCert (fun i => (((![0, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![13, 4, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 7 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 9 (mirror: depth 8, ≈ 172092 ops). -/
theorem cjsupslab03_l09 :
    CjBoxSupCert (fun i => (((![0, 4, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![13, 9, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 10 (mirror: depth 0, ≈ 406 ops). -/
theorem cjsupslab03_l10 :
    CjBoxSupCert (fun i => (((![13, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![26, 9, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 0 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 11 (mirror: depth 8, ≈ 57456 ops). -/
theorem cjsupslab03_l11 :
    CjBoxSupCert (fun i => (((![0, 9, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![26, 18, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 8 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 12 (mirror: depth 0, ≈ 354 ops). -/
theorem cjsupslab03_l12 :
    CjBoxSupCert (fun i => (((![26, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![53, 18, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 0 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 13 (mirror: depth 2, ≈ 2450 ops). -/
theorem cjsupslab03_l13 :
    CjBoxSupCert (fun i => (((![0, 18, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![53, 36, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 2 (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- Sub-box 14 (mirror: depth 3, ≈ 1936 ops). -/
theorem cjsupslab03_l14 :
    CjBoxSupCert (fun i => (((![53, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![106, 36, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  cjsupslab03_leaf _ _ 3 (by decide +kernel)

theorem cjsupslab03_int :
    CjBoxSupCert (fun i => (((![-106, 0, 6] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) (fun i => (((![106, 36, 8] : Fin 3 → ℤ) i : ℤ) : ℝ) / 4) :=
  (cjsupslab03_split ![-106, 0, 6] ![106, 36, 8] ![0, 0, 6] ![0, 36, 8] 0 (0) (by decide) (by decide)
      (cjsupslab03_split ![-106, 0, 6] ![0, 36, 8] ![-53, 0, 6] ![-53, 36, 8] 0 (-53) (by decide) (by decide)
      cjsupslab03_l00
      (cjsupslab03_split ![-53, 0, 6] ![0, 36, 8] ![-53, 18, 6] ![0, 18, 8] 1 (18) (by decide) (by decide)
      (cjsupslab03_split ![-53, 0, 6] ![0, 18, 8] ![-27, 0, 6] ![-27, 18, 8] 0 (-27) (by decide) (by decide)
      cjsupslab03_l01
      (cjsupslab03_split ![-27, 0, 6] ![0, 18, 8] ![-27, 9, 6] ![0, 9, 8] 1 (9) (by decide) (by decide)
      (cjsupslab03_split ![-27, 0, 6] ![0, 9, 8] ![-14, 0, 6] ![-14, 9, 8] 0 (-14) (by decide) (by decide)
      cjsupslab03_l02
      cjsupslab03_l03)
      (cjsupslab03_split ![-27, 9, 6] ![0, 18, 8] ![-14, 9, 6] ![-14, 18, 8] 0 (-14) (by decide) (by decide)
      cjsupslab03_l04
      (cjsupslab03_split ![-14, 9, 6] ![0, 18, 8] ![-14, 13, 6] ![0, 13, 8] 1 (13) (by decide) (by decide)
      cjsupslab03_l05
      cjsupslab03_l06))))
      cjsupslab03_l07))
      (cjsupslab03_split ![0, 0, 6] ![106, 36, 8] ![53, 0, 6] ![53, 36, 8] 0 (53) (by decide) (by decide)
      (cjsupslab03_split ![0, 0, 6] ![53, 36, 8] ![0, 18, 6] ![53, 18, 8] 1 (18) (by decide) (by decide)
      (cjsupslab03_split ![0, 0, 6] ![53, 18, 8] ![26, 0, 6] ![26, 18, 8] 0 (26) (by decide) (by decide)
      (cjsupslab03_split ![0, 0, 6] ![26, 18, 8] ![0, 9, 6] ![26, 9, 8] 1 (9) (by decide) (by decide)
      (cjsupslab03_split ![0, 0, 6] ![26, 9, 8] ![13, 0, 6] ![13, 9, 8] 0 (13) (by decide) (by decide)
      (cjsupslab03_split ![0, 0, 6] ![13, 9, 8] ![0, 4, 6] ![13, 4, 8] 1 (4) (by decide) (by decide)
      cjsupslab03_l08
      cjsupslab03_l09)
      cjsupslab03_l10)
      cjsupslab03_l11)
      cjsupslab03_l12)
      cjsupslab03_l13)
      cjsupslab03_l14))


theorem cj_sup_slab_03 : CjBoxSupCert ![(-53 / 2 : ℝ), 0, (3 / 2 : ℝ)] ![(53 / 2 : ℝ), (9 : ℝ), (2 : ℝ)] := by
  convert cjsupslab03_int using 1 <;> funext i <;> fin_cases i <;> norm_num

end GwPaper.Cr
