-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmDefs

/-!
# CmBoxV: `cdV` on a box is at most its largest corner value; boxes with all corners in `cdV ≤ 6` miss `cmFar`
(package)

Plan. `cdV` is convex (sum of squares of linear forms). Along coordinate `i` with the other two fixed, `cdV` is a convex
quadratic in `y i`, so its maximum on `[lo i, hi i]` is at an end (`ConvexOn.le_max_of_mem_Icc`-type, or directly: a
convex quadratic `q(x) = A x² + B x + C`, `A ≥ 0`, satisfies `q(x) ≤ max (q lo) (q hi)` for `x ∈ [lo, hi]` by
`x = (1-θ) lo + θ hi` and `q(x) ≤ (1-θ) q(lo) + θ q(hi)`, nlinarith). Apply three times (coordinates 0, 1, 2) to reach a corner
`fun i => if e i then hi i else lo i` (`Function.update`). Then `cm_box_far_empty` is immediate.
(Same statement shape as `CjBox.cj_box_inner`; its proof may be reused.)
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cmbv_convex (p q : Θ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cdV (fun i => (1 - t) * p i + t * q i) ≤ (1 - t) * cdV p + t * cdV q := by
  unfold cdV
  have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  nlinarith [mul_nonneg h1 (sq_nonneg (p 0 - q 0 + 3 * (p 2 - q 2) / 5)),
    mul_nonneg h1 (sq_nonneg (p 1 - q 1)), mul_nonneg h1 (sq_nonneg (p 2 - q 2))]

private theorem cmbv_seg (i : Fin 3) (y : Θ) (l h K : ℝ) (hl : l ≤ y i) (hh : y i ≤ h)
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
    have := cmbv_convex (Function.update y i l) (Function.update y i h) t ht0 ht1
    rw [← hy] at this
    nlinarith

theorem cmbv_le_K (lo hi y : Θ) (hy : y ∈ cmBox lo hi) (K : ℝ)
    (hv : ∀ e : Fin 3 → Bool, cdV (fun i => if e i then hi i else lo i) ≤ K) : cdV y ≤ K := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have key : ∀ (a0 a1 a2 : Bool), cdV (Function.update (Function.update (Function.update y 0
      (if a0 then hi 0 else lo 0)) 1 (if a1 then hi 1 else lo 1)) 2 (if a2 then hi 2 else lo 2))
      ≤ K := by
    intro a0 a1 a2
    have := hv (fun i => if i = 0 then a0 else if i = 1 then a1 else a2)
    convert this using 2
    funext j
    fin_cases j <;> simp
  refine cmbv_seg 0 y (lo 0) (hi 0) _ h0.1 h0.2 ?_ ?_
  · refine cmbv_seg 1 _ (lo 1) (hi 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cmbv_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false false false
      · simpa using key false false true
    · refine cmbv_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key false true false
      · simpa using key false true true
  · refine cmbv_seg 1 _ (lo 1) (hi 1) _ (by simpa using h1.1) (by simpa using h1.2) ?_ ?_
    · refine cmbv_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true false false
      · simpa using key true false true
    · refine cmbv_seg 2 _ (lo 2) (hi 2) _ (by simpa using h2.1) (by simpa using h2.2) ?_ ?_
      · simpa using key true true false
      · simpa using key true true true

theorem cm_V_le_corner (lo hi y : Θ) (hy : y ∈ cmBox lo hi) :
    ∃ e : Fin 3 → Bool, cdV y ≤ cdV (fun i => if e i then hi i else lo i) := by
  obtain ⟨e, he⟩ := Finite.exists_max (fun e : Fin 3 → Bool => cdV (fun i => if e i then hi i else lo i))
  exact ⟨e, cmbv_le_K lo hi y hy _ he⟩

theorem cm_box_far_empty (lo hi : Θ) (hv : ∀ e : Fin 3 → Bool, cdV (fun i => if e i then hi i else lo i) ≤ cmV1) :
    cmFar ∩ cmBox lo hi = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hf, hb⟩
  have := cmbv_le_K lo hi y hb cmV1 hv
  exact absurd hf (not_lt.mpr this)

end GwPaper.Cr
