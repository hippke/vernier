-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjLip
import GwPaper.CjShell

/-!
# CjBox: box lemmas for the sup certificate (package)

* `cj_box_center`: if `‖cdG m‖ ≤ U` at the centre `m = (lo + hi)/2` and `U + (hi₀-lo₀)/4 + (hi₁-lo₁)/6 + (hi₂-lo₂)/8
  ≤ 43/50` then `CjBoxSupCert lo hi` (`cj_G_lip` with `|y i - m i| ≤ (hi i - lo i)/2`, `norm_sub_norm_le`).
* `cj_box_inner`: if `cdV ≤ cjVsh` at all eight vertices then `CjBoxSupCert lo hi` (`cdV` is a convex quadratic form:
  `cdV` of a convex combination ≤ max over vertices; do it coordinate by coordinate: for fixed other coordinates
  `t ↦ cdV` is a convex quadratic in `t` (leading coefficient ≥ 0), so its max on `[lo i, hi i]` is at an end;
  three applications).
* `cj_box_split`: `CjBoxSupCert` of the two halves (split coordinate `i` at `t ∈ [lo i, hi i]`, `Function.update`)
  gives `CjBoxSupCert lo hi` (case `y i ≤ t` or `t ≤ y i`).
* `cj_box_of_pieces`: if at the centre the piece certificate `CjPieceOK` holds on a partition with `½ Σ ℓ ≤ U`
  (`cj_pieces_bound`) — this is `cj_box_center` with `U` from CjPiece; and the `P16` version with `cjP16 m ≤ U²`,
  `0 ≤ U` (from CjP16; imported by CjChkCode, not here, to keep this file light).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_box_center (lo hi : Θ) (U : ℝ) (hU : ‖cdG (fun i => (lo i + hi i) / 2)‖ ≤ U)
    (hm : U + (hi 0 - lo 0) / 4 + (hi 1 - lo 1) / 6 + (hi 2 - lo 2) / 8 ≤ 43 / 50) :
    CjBoxSupCert lo hi := by
  intro y hy
  right
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hl := cj_G_lip y (fun i => (lo i + hi i) / 2)
  have e0 : |y 0 - (fun i => (lo i + hi i) / 2) 0| ≤ (hi 0 - lo 0) / 2 := by
    simp only; rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
  have e1 : |y 1 - (fun i => (lo i + hi i) / 2) 1| ≤ (hi 1 - lo 1) / 2 := by
    simp only; rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have e2 : |y 2 - (fun i => (lo i + hi i) / 2) 2| ≤ (hi 2 - lo 2) / 2 := by
    simp only; rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have := norm_sub_norm_le (cdG y) (cdG (fun i => (lo i + hi i) / 2))
  linarith

private theorem cj_box_convex (p q : Θ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cdV (fun i => (1 - t) * p i + t * q i) ≤ (1 - t) * cdV p + t * cdV q := by
  unfold cdV
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  nlinarith [mul_nonneg h1 (sq_nonneg (p 0 - q 0 + 3 * (p 2 - q 2) / 5)),
    mul_nonneg h1 (sq_nonneg (p 1 - q 1)), mul_nonneg h1 (sq_nonneg (p 2 - q 2))]

private theorem cj_box_seg (i : Fin 3) (y : Θ) (l h K : ℝ) (hl : l ≤ y i) (hh : y i ≤ h)
    (h1 : cdV (Function.update y i l) ≤ K) (h2 : cdV (Function.update y i h) ≤ K) :
    cdV y ≤ K := by
  by_cases hlh : l = h
  · have : y = Function.update y i l := by
      funext j
      by_cases hj : j = i
      · subst hj; simp; linarith
      · simp [hj]
    rw [this]; exact h1
  · have hlt : 0 < h - l := by
      have : l < h := lt_of_le_of_ne (hl.trans hh) hlh
      linarith
    set t := (y i - l) / (h - l) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hlt.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hlt]; linarith
    have hy : y = fun j => (1 - t) * (Function.update y i l) j + t * (Function.update y i h) j := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        rw [ht]; field_simp; ring
      · simp only [Function.update_of_ne hj]; ring
    have := cj_box_convex (Function.update y i l) (Function.update y i h) t ht0 ht1
    rw [← hy] at this
    nlinarith

theorem cj_box_inner (lo hi : Θ)
    (hv : ∀ e : Fin 3 → Bool, cdV (fun i => if e i then hi i else lo i) ≤ cjVsh) :
    CjBoxSupCert lo hi := by
  intro y hy
  left
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have key : ∀ (a0 a1 a2 : Bool), cdV (Function.update (Function.update (Function.update y 0
      (if a0 then hi 0 else lo 0)) 1 (if a1 then hi 1 else lo 1)) 2 (if a2 then hi 2 else lo 2))
      ≤ cjVsh := by
    intro a0 a1 a2
    have := hv (fun i => if i = 0 then a0 else if i = 1 then a1 else a2)
    convert this using 2
    funext j
    fin_cases j <;> simp
  show cdV y ≤ 8613 / 10000
  have hc : cjVsh = 8613 / 10000 := rfl
  rw [← hc]
  refine cj_box_seg 0 y (lo 0) (hi 0) _ h0.1 h0.2 ?_ ?_
  · refine cj_box_seg 1 _ (lo 1) (hi 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cj_box_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false false false
      · simpa using key false false true
    · refine cj_box_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false true false
      · simpa using key false true true
  · refine cj_box_seg 1 _ (lo 1) (hi 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cj_box_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true false false
      · simpa using key true false true
    · refine cj_box_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true true false
      · simpa using key true true true

theorem cj_box_split (lo hi : Θ) (i : Fin 3) (t : ℝ)
    (h1 : CjBoxSupCert lo (Function.update hi i t)) (h2 : CjBoxSupCert (Function.update lo i t) hi) :
    CjBoxSupCert lo hi := by
  intro y hy
  rcases le_total (y i) t with h | h
  · apply h1 y
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact ⟨(hy j).1, h⟩
    · simp only [Function.update_of_ne hj]; exact hy j
  · apply h2 y
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact ⟨h, (hy j).2⟩
    · simp only [Function.update_of_ne hj]; exact hy j

end GwPaper.Cr
