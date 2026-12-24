-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjPiece

/-!
# CmFirstDeriv: `‖G(a,b,c)‖ μ ≤ 2` when `2b + 3c + μ ≤ |a|`, `b, c ≥ 0`, `μ > 0` (package)

Plan. `|φ'(v)| ≥ |a| - 2b - 3c ≥ μ` on `[-1,1]` with the sign of `a`. Split at `v* = clamp(-b/(3c))` (`c = 0`: `v* = -1`):
on `[-1, v*]` `φ'' ≤ 0`, on `[v*, 1]` `φ'' ≥ 0`. For `a > 0`: pieces of type "`φ' > 0, φ'' ≤ 0`, sublevel from `β`" and
"`φ' > 0, φ'' ≥ 0`, sublevel from `α`" with `ℓ = 2/μ` (`φ(x+ℓ) - φ(x) ≥ μ ℓ = 2` by the mean value theorem or the explicit
integral `∫ φ'`; if `ℓ` exceeds the piece the trivial disjunct `β - α ≤ ℓ` holds). For `a < 0` the mirrored types (or
`cj_G_neg_ac` + `cj_G_neg_b`-type symmetry: `‖G(-a, b, -c)‖ = ‖G(a,b,c)‖` does not keep `c ≥ 0`; use the types directly).
`cj_pieces_bound` with `n = 2` gives `‖G‖ ≤ ½ (2/μ + 2/μ)`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cmfd_hd (y : Θ) (v : ℝ) : HasDerivAt (cdPhi y) (cjDPhi y v) v := by
  have h := (((hasDerivAt_id v).const_mul (y 0)).add (((hasDerivAt_id v).pow 2).const_mul (y 1))).add
    (((hasDerivAt_id v).pow 3).const_mul (y 2))
  unfold cdPhi cjDPhi
  convert h using 1
  · ext s; simp
  · simp; ring

/-- Mean value step, `φ' ≥ μ` on `[-1,1]`. -/
private theorem cmfd_inc (y : Θ) (μ : ℝ) (hpos : ∀ v ∈ Icc (-1 : ℝ) 1, μ ≤ cjDPhi y v)
    (x ℓ : ℝ) (hx : -1 ≤ x) (hxl : x + ℓ ≤ 1) (hℓ : 0 ≤ ℓ) :
    μ * ℓ ≤ cdPhi y (x + ℓ) - cdPhi y x := by
  rcases hℓ.eq_or_lt with h0 | h0
  · subst h0; simp
  · obtain ⟨ξ, hξ, hξ2⟩ := exists_hasDerivAt_eq_slope (cdPhi y) (cjDPhi y) (a := x) (b := x + ℓ)
      (by linarith) (fun v _ => (cmfd_hd y v).continuousAt.continuousWithinAt)
      (fun v _ => cmfd_hd y v)
    have h1 := hpos ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [hξ2, show x + ℓ - x = ℓ by ring] at h1
    rw [le_div_iff₀ h0] at h1
    linarith

/-- Mean value step, `φ' ≤ -μ` on `[-1,1]`. -/
private theorem cmfd_dec (y : Θ) (μ : ℝ) (hneg : ∀ v ∈ Icc (-1 : ℝ) 1, cjDPhi y v ≤ -μ)
    (x ℓ : ℝ) (hx : -1 ≤ x) (hxl : x + ℓ ≤ 1) (hℓ : 0 ≤ ℓ) :
    μ * ℓ ≤ cdPhi y x - cdPhi y (x + ℓ) := by
  rcases hℓ.eq_or_lt with h0 | h0
  · subst h0; simp
  · obtain ⟨ξ, hξ, hξ2⟩ := exists_hasDerivAt_eq_slope (cdPhi y) (cjDPhi y) (a := x) (b := x + ℓ)
      (by linarith) (fun v _ => (cmfd_hd y v).continuousAt.continuousWithinAt)
      (fun v _ => cmfd_hd y v)
    have h1 := hneg ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [hξ2, show x + ℓ - x = ℓ by ring, div_le_iff₀ h0] at h1
    linarith

/-- Piece type 4 (`φ' > 0`, `φ'' ≤ 0`, from `β`) / type 2 (`φ' > 0`, `φ'' ≥ 0`, from `α`) for `a > 0`. -/
private theorem cmfd_piece_pos (y : Θ) (μ : ℝ) (hμ : 0 < μ) (hpos : ∀ v ∈ Icc (-1 : ℝ) 1, μ ≤ cjDPhi y v)
    (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1) :
    ((α < β → ∀ v ∈ Icc α β, cjDDPhi y v ≤ 0) → CjPieceOK y α β (2 / μ)) ∧
    ((α < β → ∀ v ∈ Icc α β, 0 ≤ cjDDPhi y v) → CjPieceOK y α β (2 / μ)) := by
  have hℓ : 0 ≤ 2 / μ := by positivity
  have hmℓ : μ * (2 / μ) = 2 := by field_simp
  have hp : ∀ v ∈ Icc α β, 0 < cjDPhi y v := fun v hv =>
    lt_of_lt_of_le hμ (hpos v ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  refine ⟨fun hdd => ⟨hab, hℓ, ?_⟩, fun hdd => ⟨hab, hℓ, ?_⟩⟩
  · by_cases h : β - α ≤ 2 / μ
    · exact Or.inl h
    · right; right; right; left
      have hlt : α < β := by linarith
      refine ⟨fun v hv => ⟨hp v hv, hdd hlt v hv⟩, ?_⟩
      have := cmfd_inc y μ hpos (β - 2 / μ) (2 / μ) (by linarith) (by linarith) hℓ
      rw [sub_add_cancel] at this
      linarith
  · by_cases h : β - α ≤ 2 / μ
    · exact Or.inl h
    · right; left
      have hlt : α < β := by linarith
      refine ⟨fun v hv => ⟨hp v hv, hdd hlt v hv⟩, ?_⟩
      have := cmfd_inc y μ hpos α (2 / μ) hα (by linarith) hℓ
      linarith

/-- Piece type 3 (`φ' < 0`, `φ'' ≤ 0`, from `α`) / type 5 (`φ' < 0`, `φ'' ≥ 0`, from `β`) for `a < 0`. -/
private theorem cmfd_piece_neg (y : Θ) (μ : ℝ) (hμ : 0 < μ) (hneg : ∀ v ∈ Icc (-1 : ℝ) 1, cjDPhi y v ≤ -μ)
    (α β : ℝ) (hab : α ≤ β) (hα : -1 ≤ α) (hβ : β ≤ 1) :
    ((α < β → ∀ v ∈ Icc α β, cjDDPhi y v ≤ 0) → CjPieceOK y α β (2 / μ)) ∧
    ((α < β → ∀ v ∈ Icc α β, 0 ≤ cjDDPhi y v) → CjPieceOK y α β (2 / μ)) := by
  have hℓ : 0 ≤ 2 / μ := by positivity
  have hmℓ : μ * (2 / μ) = 2 := by field_simp
  have hp : ∀ v ∈ Icc α β, cjDPhi y v < 0 := fun v hv =>
    lt_of_le_of_lt (hneg v ⟨by linarith [hv.1], by linarith [hv.2]⟩) (by linarith)
  refine ⟨fun hdd => ⟨hab, hℓ, ?_⟩, fun hdd => ⟨hab, hℓ, ?_⟩⟩
  · by_cases h : β - α ≤ 2 / μ
    · exact Or.inl h
    · right; right; left
      have hlt : α < β := by linarith
      refine ⟨fun v hv => ⟨hp v hv, hdd hlt v hv⟩, ?_⟩
      have := cmfd_dec y μ hneg α (2 / μ) hα (by linarith) hℓ
      linarith
  · by_cases h : β - α ≤ 2 / μ
    · exact Or.inl h
    · right; right; right; right; left
      have hlt : α < β := by linarith
      refine ⟨fun v hv => ⟨hp v hv, hdd hlt v hv⟩, ?_⟩
      have := cmfd_dec y μ hneg (β - 2 / μ) (2 / μ) (by linarith) (by linarith) hℓ
      rw [sub_add_cancel] at this
      linarith

/-- The split point: the zero of `φ''` clamped to `[-1,1]` (`-1` if `c = 0`). -/
private def cmfdP (b c : ℝ) : ℝ := if c = 0 then -1 else max (-1) (min 1 (-b / (3 * c)))

private theorem cmfdP_mem (b c : ℝ) : -1 ≤ cmfdP b c ∧ cmfdP b c ≤ 1 := by
  unfold cmfdP
  split_ifs
  · norm_num
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem cmfdP_left (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    -1 < cmfdP b c → ∀ v, v ≤ cmfdP b c → 2 * b + 6 * c * v ≤ 0 := by
  intro h v hv
  unfold cmfdP at h hv
  split_ifs at h hv with hc0
  · norm_num at h
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 : -1 < min 1 (-b / (3 * c)) := by
      rcases le_total (-1) (min 1 (-b / (3 * c))) with h2 | h2
      · rw [max_eq_right h2] at h; exact h
      · rw [max_eq_left h2] at h; linarith
    rw [max_eq_right h1.le] at hv
    have h3 : v ≤ -b / (3 * c) := hv.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith

private theorem cmfdP_right (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    cmfdP b c < 1 → ∀ v, cmfdP b c ≤ v → 0 ≤ 2 * b + 6 * c * v := by
  intro h v hv
  unfold cmfdP at h hv
  split_ifs at h hv with hc0
  · subst hc0; simp; linarith
  · have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h4 : min 1 (-b / (3 * c)) < 1 := lt_of_le_of_lt (le_max_right _ _) h
    have h5 : min 1 (-b / (3 * c)) = -b / (3 * c) := by
      rcases le_total 1 (-b / (3 * c)) with h6 | h6
      · rw [min_eq_left h6] at h4; exact absurd h4 (lt_irrefl _)
      · exact min_eq_right h6
    have h3 : -b / (3 * c) ≤ v := by
      rw [← h5]; exact (le_max_right _ _).trans hv
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith

theorem cm_first_deriv (a b c μ : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hμ : 0 < μ) (ha : 2 * b + 3 * c + μ ≤ |a|) :
    ‖cdG ![a, b, c]‖ * μ ≤ 2 := by
  set y : Θ := ![a, b, c] with hy
  have h0 : y 0 = a := rfl
  have h1 : y 1 = b := rfl
  have h2 : y 2 = c := rfl
  have hdd : ∀ v, cjDDPhi y v = 2 * b + 6 * c * v := by
    intro v; unfold cjDDPhi; rw [h1, h2]
  have hd : ∀ v, cjDPhi y v = a + 2 * b * v + 3 * c * v ^ 2 := by
    intro v; unfold cjDPhi; rw [h0, h1, h2]
  obtain ⟨hp1, hp2⟩ := cmfdP_mem b c
  set q := cmfdP b c with hq
  have hL := cmfdP_left b c hb hc
  have hR := cmfdP_right b c hb hc
  have hpiece : ∀ (α β : ℝ), α ≤ β → -1 ≤ α → β ≤ 1 →
      ((α < β → ∀ v ∈ Icc α β, cjDDPhi y v ≤ 0) → CjPieceOK y α β (2 / μ)) ∧
      ((α < β → ∀ v ∈ Icc α β, 0 ≤ cjDDPhi y v) → CjPieceOK y α β (2 / μ)) := by
    intro α β hab hα hβ
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0] at ha
      refine cmfd_piece_pos y μ hμ (fun v hv => ?_) α β hab hα hβ
      rw [hd]
      nlinarith [mul_nonneg hb (show 0 ≤ v + 1 by linarith [hv.1]), mul_self_nonneg v]
    · rw [abs_of_neg ha0] at ha
      refine cmfd_piece_neg y μ hμ (fun v hv => ?_) α β hab hα hβ
      rw [hd]
      nlinarith [mul_nonneg hb (show 0 ≤ 1 - v by linarith [hv.2]),
        mul_nonneg hc (show 0 ≤ 1 - v ^ 2 by nlinarith [hv.1, hv.2])]
  have hok : ∀ k < 2, CjPieceOK y ((fun k : ℕ => if k = 0 then (-1 : ℝ) else if k = 1 then q else 1) k)
      ((fun k : ℕ => if k = 0 then (-1 : ℝ) else if k = 1 then q else 1) (k + 1)) ((fun _ : ℕ => 2 / μ) k) := by
    intro k hk
    interval_cases k
    · simp only [ite_true, one_ne_zero, ite_false, zero_add]
      refine (hpiece (-1) q hp1 le_rfl hp2).1 fun hlt v hv => ?_
      rw [hdd]; exact hL hlt v hv.2
    · simp only [one_ne_zero, ite_false, ite_true, show (1 : ℕ) + 1 ≠ 0 by omega,
        show (1 : ℕ) + 1 ≠ 1 by omega]
      refine (hpiece q 1 hp2 hp1 le_rfl).2 fun hlt v hv => ?_
      rw [hdd]; exact hR hlt v hv.1
  have := cj_pieces_bound y 2 (fun k : ℕ => if k = 0 then (-1 : ℝ) else if k = 1 then q else 1)
    (fun _ => 2 / μ) (by simp) (by simp) hok
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at this
  calc ‖cdG y‖ * μ ≤ 1 / 2 * (2 / μ + 2 / μ) * μ := by gcongr
    _ = 2 := by field_simp; ring

end GwPaper.Cr
