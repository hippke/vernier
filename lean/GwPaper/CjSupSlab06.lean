-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjChkCode

/-!
# CjSupSlab06: sup certificate on the slab `c ∈ [3, 7/2]` (kernel leaf)

Box `a ∈ [-40, 40]`, `b ∈ [0, 27/2]`, `c ∈ [3, 7/2]` (`B = 3c₁ + 3`, `A = 2B + 3c₁ + 5/2`: outside it CjS2/CjS3 apply).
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

/-- Glue: the slab statement from one successful run of the checker at scale `2^{-2}` (any depth `d`).
Close the leaf with `cj_sup_slab_06_of_chk d (by decide +kernel)` once `cjChkSup` has a real body. -/
theorem cj_sup_slab_06_of_chk (d : ℕ) (h : cjChkSup 2 ![-160, 0, 12] ![160, 54, 14] d = true) :
    CjBoxSupCert ![(-40 : ℝ), 0, (3 : ℝ)] ![(40 : ℝ), (27 / 2 : ℝ), (7 / 2 : ℝ)] := by
  have key := cj_chk_sup_sound 2 ![-160, 0, 12] ![160, 54, 14] d h
  have e1 : (fun i => (((![-160, 0, 12] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(-40 : ℝ), 0, (3 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  have e2 : (fun i => (((![160, 54, 14] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(40 : ℝ), (27 / 2 : ℝ), (7 / 2 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2] at key
  exact key

/-! Sub-box tree (split as `cjchkKid1`/`cjchkKid2`; leaves below ≈ 3·10⁵ kernel operations each,
costs). -/

/-- Box certificate at integer corners and scale `2^K`. -/
private def cj6Cert (K : ℕ) (lo hi : Fin 3 → ℤ) : Prop :=
  CjBoxSupCert (fun j => (lo j : ℝ) / 2 ^ K) (fun j => (hi j : ℝ) / 2 ^ K)

private theorem cj6_split (K : ℕ) (lo hi lo1 hi1 lo2 hi2 : Fin 3 → ℤ) (i : Fin 3)
    (h : ∀ j, lo1 j = 2 * lo j ∧ hi2 j = 2 * hi j ∧
      hi1 j = (if j = i then lo i + hi i else 2 * hi j) ∧
      lo2 j = (if j = i then lo i + hi i else 2 * lo j))
    (c1 : cj6Cert (K + 1) lo1 hi1) (c2 : cj6Cert (K + 1) lo2 hi2) : cj6Cert K lo hi := by
  unfold cj6Cert at *
  have hpos : (0 : ℝ) < 2 ^ K := by positivity
  refine cj_box_split _ _ i (((lo i + hi i : ℤ) : ℝ) / 2 ^ (K + 1)) ?_ ?_
  · convert c1 using 1
    · funext j; rw [(h j).1]; push_cast; rw [pow_succ]; field_simp
    · funext j
      rw [(h j).2.2.1]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; push_cast; rw [pow_succ]; field_simp
  · convert c2 using 1
    · funext j
      rw [(h j).2.2.2]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte]; push_cast; rw [pow_succ]; field_simp
    · funext j; rw [(h j).2.1]; push_cast; rw [pow_succ]; field_simp

private theorem cj6_leaf (K : ℕ) (lo hi : Fin 3 → ℤ) (d : ℕ) (h : cjChkSup K lo hi d = true) :
    cj6Cert K lo hi := cj_chk_sup_sound K lo hi d h

-- ops ≈ 7118
set_option maxHeartbeats 4000000 in
private theorem cj6_n00 : cj6Cert 4 ![-640, 0, 48] ![-320, 216, 56] :=
  cj6_leaf 4 ![-640, 0, 48] ![-320, 216, 56] 3 (by decide +kernel)

-- ops ≈ 13312
set_option maxHeartbeats 4000000 in
private theorem cj6_n010 : cj6Cert 5 ![-640, 0, 96] ![-320, 432, 112] :=
  cj6_leaf 5 ![-640, 0, 96] ![-320, 432, 112] 6 (by decide +kernel)

-- ops ≈ 111638
set_option maxHeartbeats 4000000 in
private theorem cj6_n0110 : cj6Cert 6 ![-640, 0, 192] ![-320, 864, 224] :=
  cj6_leaf 6 ![-640, 0, 192] ![-320, 864, 224] 9 (by decide +kernel)

-- ops ≈ 133702
set_option maxHeartbeats 4000000 in
private theorem cj6_n011100 : cj6Cert 8 ![-1280, 0, 768] ![-640, 1728, 896] :=
  cj6_leaf 8 ![-1280, 0, 768] ![-640, 1728, 896] 8 (by decide +kernel)

-- ops ≈ 170528
set_option maxHeartbeats 4000000 in
private theorem cj6_n01110100 : cj6Cert 10 ![-2560, 0, 3072] ![-1280, 3456, 3584] :=
  cj6_leaf 10 ![-2560, 0, 3072] ![-1280, 3456, 3584] 8 (by decide +kernel)

-- ops ≈ 274448
set_option maxHeartbeats 4000000 in
private theorem cj6_n011101010 : cj6Cert 11 ![-2560, 0, 6144] ![0, 3456, 7168] :=
  cj6_leaf 11 ![-2560, 0, 6144] ![0, 3456, 7168] 8 (by decide +kernel)

-- ops ≈ 240416
set_option maxHeartbeats 4000000 in
private theorem cj6_n0111010110 : cj6Cert 12 ![-5120, 6912, 12288] ![-2560, 13824, 14336] :=
  cj6_leaf 12 ![-5120, 6912, 12288] ![-2560, 13824, 14336] 7 (by decide +kernel)

-- ops ≈ 67678
set_option maxHeartbeats 4000000 in
private theorem cj6_n0111010111 : cj6Cert 12 ![-2560, 6912, 12288] ![0, 13824, 14336] :=
  cj6_leaf 12 ![-2560, 6912, 12288] ![0, 13824, 14336] 5 (by decide +kernel)

private theorem cj6_n011101011 : cj6Cert 11 ![-2560, 3456, 6144] ![0, 6912, 7168] :=
  cj6_split 11 ![-2560, 3456, 6144] ![0, 6912, 7168] ![-5120, 6912, 12288] ![-2560, 13824, 14336] ![-2560, 6912, 12288] ![0, 13824, 14336] 0
    (by decide) cj6_n0111010110 cj6_n0111010111

private theorem cj6_n01110101 : cj6Cert 10 ![-1280, 0, 3072] ![0, 3456, 3584] :=
  cj6_split 10 ![-1280, 0, 3072] ![0, 3456, 3584] ![-2560, 0, 6144] ![0, 3456, 7168] ![-2560, 3456, 6144] ![0, 6912, 7168] 1
    (by decide) cj6_n011101010 cj6_n011101011

private theorem cj6_n0111010 : cj6Cert 9 ![-1280, 0, 1536] ![0, 1728, 1792] :=
  cj6_split 9 ![-1280, 0, 1536] ![0, 1728, 1792] ![-2560, 0, 3072] ![-1280, 3456, 3584] ![-1280, 0, 3072] ![0, 3456, 3584] 0
    (by decide) cj6_n01110100 cj6_n01110101

-- ops ≈ 33550
set_option maxHeartbeats 4000000 in
private theorem cj6_n0111011 : cj6Cert 9 ![-1280, 1728, 1536] ![0, 3456, 1792] :=
  cj6_leaf 9 ![-1280, 1728, 1536] ![0, 3456, 1792] 5 (by decide +kernel)

private theorem cj6_n011101 : cj6Cert 8 ![-640, 0, 768] ![0, 1728, 896] :=
  cj6_split 8 ![-640, 0, 768] ![0, 1728, 896] ![-1280, 0, 1536] ![0, 1728, 1792] ![-1280, 1728, 1536] ![0, 3456, 1792] 1
    (by decide) cj6_n0111010 cj6_n0111011

private theorem cj6_n01110 : cj6Cert 7 ![-640, 0, 384] ![0, 864, 448] :=
  cj6_split 7 ![-640, 0, 384] ![0, 864, 448] ![-1280, 0, 768] ![-640, 1728, 896] ![-640, 0, 768] ![0, 1728, 896] 0
    (by decide) cj6_n011100 cj6_n011101

-- ops ≈ 1984
set_option maxHeartbeats 4000000 in
private theorem cj6_n01111 : cj6Cert 7 ![-640, 864, 384] ![0, 1728, 448] :=
  cj6_leaf 7 ![-640, 864, 384] ![0, 1728, 448] 1 (by decide +kernel)

private theorem cj6_n0111 : cj6Cert 6 ![-320, 0, 192] ![0, 864, 224] :=
  cj6_split 6 ![-320, 0, 192] ![0, 864, 224] ![-640, 0, 384] ![0, 864, 448] ![-640, 864, 384] ![0, 1728, 448] 1
    (by decide) cj6_n01110 cj6_n01111

private theorem cj6_n011 : cj6Cert 5 ![-320, 0, 96] ![0, 432, 112] :=
  cj6_split 5 ![-320, 0, 96] ![0, 432, 112] ![-640, 0, 192] ![-320, 864, 224] ![-320, 0, 192] ![0, 864, 224] 0
    (by decide) cj6_n0110 cj6_n0111

private theorem cj6_n01 : cj6Cert 4 ![-320, 0, 48] ![0, 216, 56] :=
  cj6_split 4 ![-320, 0, 48] ![0, 216, 56] ![-640, 0, 96] ![-320, 432, 112] ![-320, 0, 96] ![0, 432, 112] 0
    (by decide) cj6_n010 cj6_n011

private theorem cj6_n0 : cj6Cert 3 ![-320, 0, 24] ![0, 108, 28] :=
  cj6_split 3 ![-320, 0, 24] ![0, 108, 28] ![-640, 0, 48] ![-320, 216, 56] ![-320, 0, 48] ![0, 216, 56] 0
    (by decide) cj6_n00 cj6_n01

-- ops ≈ 55328
set_option maxHeartbeats 4000000 in
private theorem cj6_n1 : cj6Cert 3 ![0, 0, 24] ![320, 108, 28] :=
  cj6_leaf 3 ![0, 0, 24] ![320, 108, 28] 12 (by decide +kernel)

private theorem cj6_nr : cj6Cert 2 ![-160, 0, 12] ![160, 54, 14] :=
  cj6_split 2 ![-160, 0, 12] ![160, 54, 14] ![-320, 0, 24] ![0, 108, 28] ![0, 0, 24] ![320, 108, 28] 0
    (by decide) cj6_n0 cj6_n1


theorem cj_sup_slab_06 : CjBoxSupCert ![(-40 : ℝ), 0, (3 : ℝ)] ![(40 : ℝ), (27 / 2 : ℝ), (7 / 2 : ℝ)] := by
  have key : cj6Cert 2 ![-160, 0, 12] ![160, 54, 14] := cj6_nr
  unfold cj6Cert at key
  have e1 : (fun i => (((![-160, 0, 12] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(-40 : ℝ), 0, (3 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  have e2 : (fun i => (((![160, 54, 14] : Fin 3 → ℤ) i : ℤ) : ℝ) / 2 ^ 2) =
      ![(40 : ℝ), (27 / 2 : ℝ), (7 / 2 : ℝ)] := by
    funext i; fin_cases i <;> norm_num
  rw [e1, e2] at key
  exact key

end GwPaper.Cr
