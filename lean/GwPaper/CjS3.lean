-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjPiece
import GwPaper.CjSymm

/-!
# CjS3: large `|a|` (U6 S3) (package)

If `b, c ≥ 0` and `|a| ≥ 2b + 3c + 5/2` then `|φ'(v)| ≥ |a| - 2b - 3c ≥ 5/2` on `[-1, 1]`, and `φ'' = 2b + 6cv`
changes sign at most once (at `v₀ = -b/(3c)`). Pieces `[-1, v₀] ∩ [-1,1]`, `[v₀, 1] ∩ [-1,1]`: on each `φ'` has
constant sign and `|φ'|` is monotone, so `CjPieceOK` with `ℓ = 4/5` (`φ` changes by `≥ (5/2)ℓ = 2` over length `ℓ`
from the small-`|φ'|` end; if the piece is shorter than `ℓ` the trivial case). Hence `‖G‖ ≤ ½(4/5 + 4/5) = 4/5`.
Case split on the sign of `a` and on whether `v₀ ∈ (-1, 1)` (if `c = 0` or `v₀ ∉ (-1,1)`: one piece, `‖G‖ ≤ 2/5`).
Then `cj_pieces_bound` with `n = 2` (a degenerate piece of length 0 is allowed).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cjs3_hd (y : Θ) (v : ℝ) : HasDerivAt (cdPhi y) (cjDPhi y v) v := by
  have h := (((hasDerivAt_id v).const_mul (y 0)).add (((hasDerivAt_id v).pow 2).const_mul (y 1))).add
    (((hasDerivAt_id v).pow 3).const_mul (y 2))
  unfold cdPhi cjDPhi
  convert h using 1
  · ext s; simp
  · simp; ring

private theorem cjs3_sub_pos (y : Θ) (α x : ℝ) (hx : α ≤ x)
    (h : ∀ v ∈ Icc α x, 5 / 2 ≤ cjDPhi y v) : 5 / 2 * (x - α) ≤ cdPhi y x - cdPhi y α := by
  have hc : Continuous (cdPhi y) := continuous_iff_continuousAt.2 fun v => (cjs3_hd y v).continuousAt
  have hm : MonotoneOn (fun v => cdPhi y v - 5 / 2 * v) (Icc α x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc α x) (by fun_prop)
    · intro v _
      exact ((cjs3_hd y v).sub ((hasDerivAt_id v).const_mul (5 / 2))).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have h2 : HasDerivAt (fun v => cdPhi y v - 5 / 2 * v) (cjDPhi y v - 5 / 2 * 1) v :=
        (cjs3_hd y v).sub ((hasDerivAt_id v).const_mul (5 / 2))
      rw [h2.deriv]
      have := h v (Ioo_subset_Icc_self hv)
      linarith
  have := hm ⟨le_refl _, hx⟩ ⟨hx, le_refl _⟩ hx
  simp only at this
  linarith

private theorem cjs3_sub_neg (y : Θ) (α x : ℝ) (hx : α ≤ x)
    (h : ∀ v ∈ Icc α x, cjDPhi y v ≤ -(5 / 2)) : 5 / 2 * (x - α) ≤ cdPhi y α - cdPhi y x := by
  have hc : Continuous (cdPhi y) := continuous_iff_continuousAt.2 fun v => (cjs3_hd y v).continuousAt
  have hm : AntitoneOn (fun v => cdPhi y v + 5 / 2 * v) (Icc α x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc α x) (by fun_prop)
    · intro v _
      exact ((cjs3_hd y v).add ((hasDerivAt_id v).const_mul (5 / 2))).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have h2 : HasDerivAt (fun v => cdPhi y v + 5 / 2 * v) (cjDPhi y v + 5 / 2 * 1) v :=
        (cjs3_hd y v).add ((hasDerivAt_id v).const_mul (5 / 2))
      rw [h2.deriv]
      have := h v (Ioo_subset_Icc_self hv)
      linarith
  have := hm ⟨le_refl _, hx⟩ ⟨hx, le_refl _⟩ hx
  simp only at this
  linarith

/-- `φ' ≥ 5/2`, `φ'' ≥ 0` piece. -/
private theorem cjs3_pc1 (y : Θ) (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1)
    (hd : ∀ v ∈ Icc (-1 : ℝ) 1, 5 / 2 ≤ cjDPhi y v)
    (hc : 4 / 5 < β - α → ∀ v ∈ Icc α β, 0 ≤ cjDDPhi y v) : CjPieceOK y α β (4 / 5) := by
  refine ⟨hab, by norm_num, ?_⟩
  by_cases h : β - α ≤ 4 / 5
  · exact Or.inl h
  have h' := lt_of_not_ge h
  refine Or.inr (Or.inl ⟨fun v hv => ⟨?_, hc h' v hv⟩, ?_⟩)
  · have := hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩; linarith
  · have := cjs3_sub_pos y α (α + 4 / 5) (by linarith)
      (fun v hv => hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    linarith

/-- `φ' ≥ 5/2`, `φ'' ≤ 0` piece. -/
private theorem cjs3_pc3 (y : Θ) (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1)
    (hd : ∀ v ∈ Icc (-1 : ℝ) 1, 5 / 2 ≤ cjDPhi y v)
    (hc : 4 / 5 < β - α → ∀ v ∈ Icc α β, cjDDPhi y v ≤ 0) : CjPieceOK y α β (4 / 5) := by
  refine ⟨hab, by norm_num, ?_⟩
  by_cases h : β - α ≤ 4 / 5
  · exact Or.inl h
  have h' := lt_of_not_ge h
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨fun v hv => ⟨?_, hc h' v hv⟩, ?_⟩)))
  · have := hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩; linarith
  · have := cjs3_sub_pos y (β - 4 / 5) β (by linarith)
      (fun v hv => hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    linarith

/-- `φ' ≤ -5/2`, `φ'' ≤ 0` piece. -/
private theorem cjs3_pc2 (y : Θ) (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1)
    (hd : ∀ v ∈ Icc (-1 : ℝ) 1, cjDPhi y v ≤ -(5 / 2))
    (hc : 4 / 5 < β - α → ∀ v ∈ Icc α β, cjDDPhi y v ≤ 0) : CjPieceOK y α β (4 / 5) := by
  refine ⟨hab, by norm_num, ?_⟩
  by_cases h : β - α ≤ 4 / 5
  · exact Or.inl h
  have h' := lt_of_not_ge h
  refine Or.inr (Or.inr (Or.inl ⟨fun v hv => ⟨?_, hc h' v hv⟩, ?_⟩))
  · have := hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩; linarith
  · have := cjs3_sub_neg y α (α + 4 / 5) (by linarith)
      (fun v hv => hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    linarith

/-- `φ' ≤ -5/2`, `φ'' ≥ 0` piece. -/
private theorem cjs3_pc4 (y : Θ) (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1)
    (hd : ∀ v ∈ Icc (-1 : ℝ) 1, cjDPhi y v ≤ -(5 / 2))
    (hc : 4 / 5 < β - α → ∀ v ∈ Icc α β, 0 ≤ cjDDPhi y v) : CjPieceOK y α β (4 / 5) := by
  refine ⟨hab, by norm_num, ?_⟩
  by_cases h : β - α ≤ 4 / 5
  · exact Or.inl h
  have h' := lt_of_not_ge h
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fun v hv => ⟨?_, hc h' v hv⟩, ?_⟩))))
  · have := hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩; linarith
  · have := cjs3_sub_neg y (β - 4 / 5) β (by linarith)
      (fun v hv => hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    linarith

private theorem cjs3_two (y : Θ) (m : ℝ) (_hm1 : -1 ≤ m) (_hm2 : m ≤ 1)
    (h1 : CjPieceOK y (-1) m (4 / 5)) (h2 : CjPieceOK y m 1 (4 / 5)) : ‖cdG y‖ ≤ 4 / 5 := by
  have := cj_pieces_bound y 2 (fun k => if k = 0 then -1 else if k = 1 then m else 1)
    (fun _ => 4 / 5) (by simp) (by simp) (by
      intro k hk
      interval_cases k
      · simpa using h1
      · simpa using h2)
  simp at this
  linarith

private theorem cjs3_m (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ m : ℝ, -1 ≤ m ∧ m ≤ 1 ∧
      (4 / 5 < m - (-1) → ∀ v ∈ Icc (-1 : ℝ) m, 2 * b + 6 * c * v ≤ 0) ∧
      (4 / 5 < 1 - m → ∀ v ∈ Icc m (1 : ℝ), 0 ≤ 2 * b + 6 * c * v) := by
  rcases hc.eq_or_lt with h0 | hpos
  · refine ⟨-1, le_refl _, by norm_num, fun h => by norm_num at h, ?_⟩
    intro _ v _
    rw [← h0]; linarith
  · refine ⟨max (-1) (min 1 (-b / (3 * c))), le_max_left _ _, max_le (by norm_num) (min_le_left _ _), ?_, ?_⟩
    · intro h v hv
      have hv0 : v ≤ max (-1) (min 1 (-b / (3 * c))) := hv.2
      have hne : -1 < max (-1) (min 1 (-b / (3 * c))) := by linarith
      have hmm : max (-1) (min 1 (-b / (3 * c))) = min 1 (-b / (3 * c)) := by
        rcases le_total (-1) (min 1 (-b / (3 * c))) with h' | h'
        · exact max_eq_right h'
        · rw [max_eq_left h'] at hne; linarith
      rw [hmm] at hv0
      have : v ≤ -b / (3 * c) := hv0.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · intro h v hv
      have hv0 : max (-1) (min 1 (-b / (3 * c))) ≤ v := hv.1
      have hmin : min 1 (-b / (3 * c)) ≤ v := (le_max_right _ _).trans hv0
      rcases min_le_iff.1 hmin with h' | h'
      · nlinarith
      · rw [div_le_iff₀ (by positivity)] at h'
        nlinarith

theorem cj_sup_S3 (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 2 * b + 3 * c + 5 / 2 ≤ |a|) :
    ‖cdG ![a, b, c]‖ ≤ 4 / 5 := by
  obtain ⟨m, hm1, hm2, hL, hR⟩ := cjs3_m b c hb hc
  have hdd : ∀ v, cjDDPhi ![a, b, c] v = 2 * b + 6 * c * v := by
    intro v; simp [cjDDPhi]
  have hd : ∀ v, cjDPhi ![a, b, c] v = a + 2 * b * v + 3 * c * v ^ 2 := by
    intro v; simp [cjDPhi]
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [abs_of_nonneg ha0] at ha
    have hp : ∀ v ∈ Icc (-1 : ℝ) 1, 5 / 2 ≤ cjDPhi ![a, b, c] v := by
      intro v hv
      rw [hd]
      nlinarith [mul_nonneg hb (show 0 ≤ v + 1 by linarith [hv.1]), mul_nonneg hc (sq_nonneg v)]
    refine cjs3_two _ m hm1 hm2
      (cjs3_pc3 _ _ _ hm1 (le_refl _) hm2 hp (fun h v hv => by rw [hdd]; exact hL h v hv))
      (cjs3_pc1 _ _ _ hm2 hm1 (le_refl _) hp (fun h v hv => by rw [hdd]; exact hR h v hv))
  · rw [abs_of_neg ha0] at ha
    have hp : ∀ v ∈ Icc (-1 : ℝ) 1, cjDPhi ![a, b, c] v ≤ -(5 / 2) := by
      intro v hv
      rw [hd]
      nlinarith [mul_nonneg hb (show 0 ≤ 1 - v by linarith [hv.2]),
        mul_nonneg hc (show 0 ≤ 1 - v ^ 2 by nlinarith [hv.1, hv.2])]
    refine cjs3_two _ m hm1 hm2
      (cjs3_pc2 _ _ _ hm1 (le_refl _) hm2 hp (fun h v hv => by rw [hdd]; exact hL h v hv))
      (cjs3_pc4 _ _ _ hm2 hm1 (le_refl _) hp (fun h v hv => by rw [hdd]; exact hR h v hv))

end GwPaper.Cr
