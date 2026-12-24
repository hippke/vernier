-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmBoxLin

/-!
# CmBoxPiece: `CmBoxPiece lo hi α β ℓ` gives `CjPieceOK y α β ℓ` for every `y` in the box (package)

Plan. Fix `y ∈ cmBox lo hi`. Bridges: `cjDPhi y v = (cmDC v) · y`, `cjDDPhi y v = (cmDDC v) · y`,
`cdPhi y x₂ - cdPhi y x₁ = (cmIC x₁ x₂) · y` (unfold, `Matrix.cons_val_*`, ring), so `cm_lmin_le` / `cm_le_lmax` turn the
corner conditions into the pointwise ones at `v = α`, `v = β`. `φ''` is affine in `v`: on `[α, β]`,
`cjDDPhi y v = ((β - v) cjDDPhi y α + (v - α) cjDDPhi y β)/(β - α)` (or monotone in `v` with sign of `y 2`), hence the sign
on the whole piece (`α = β` separately). `φ'` is monotone on the piece where `φ''` has a sign
(`monotoneOn_of_deriv_nonneg` on `Icc α β` with `cjDPhi`'s derivative `cjDDPhi`; or directly
`cjDPhi y v - cjDPhi y α = (v - α)(2 y 1 + 3 y 2 (v + α)) = (v-α)(cjDDPhi y α + cjDDPhi y v)/2`, ring), which gives
the strict sign of `φ'` from the end value. Sublevel and root conditions transfer verbatim. Six cases, `rcases`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cmbp_dd_ge (y : Θ) (α β m v : ℝ) (hv : v ∈ Icc α β)
    (ha : m ≤ cjDDPhi y α) (hb : m ≤ cjDDPhi y β) : m ≤ cjDDPhi y v := by
  obtain ⟨h1, h2⟩ := hv
  unfold cjDDPhi at *
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have : v = α := by linarith
    subst this; exact ha
  · have key : (β - α) * (m - (2 * y 1 + 6 * y 2 * v)) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hc)]

private lemma cmbp_dd_le (y : Θ) (α β m v : ℝ) (hv : v ∈ Icc α β)
    (ha : cjDDPhi y α ≤ m) (hb : cjDDPhi y β ≤ m) : cjDDPhi y v ≤ m := by
  obtain ⟨h1, h2⟩ := hv
  unfold cjDDPhi at *
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have : v = α := by linarith
    subst this; exact ha
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]

private lemma cmbp_dphi_diff (y : Θ) (u v : ℝ) :
    cjDPhi y v - cjDPhi y u = (v - u) * (cjDDPhi y u + cjDDPhi y v) / 2 := by
  unfold cjDPhi cjDDPhi; ring

private lemma cmbp_dphi_form (y : Θ) (v : ℝ) :
    cjDPhi y v = cmDC v 0 * y 0 + cmDC v 1 * y 1 + cmDC v 2 * y 2 := by
  simp [cjDPhi, cmDC]; ring

private lemma cmbp_ddphi_form (y : Θ) (v : ℝ) :
    cjDDPhi y v = cmDDC v 0 * y 0 + cmDDC v 1 * y 1 + cmDDC v 2 * y 2 := by
  simp [cjDDPhi, cmDDC]; ring

private lemma cmbp_ic_form (y : Θ) (x1 x2 : ℝ) :
    cdPhi y x2 - cdPhi y x1 = cmIC x1 x2 0 * y 0 + cmIC x1 x2 1 * y 1 + cmIC x1 x2 2 * y 2 := by
  simp [cdPhi, cmIC]; ring

theorem cm_box_piece_ok (lo hi : Θ) (α β ℓ : ℝ) (h : CmBoxPiece lo hi α β ℓ) :
    ∀ y ∈ cmBox lo hi, CjPieceOK y α β ℓ := by
  intro y hy
  obtain ⟨hab, hl, h⟩ := h
  have L := fun p => cm_lmin_le lo hi p y hy
  have M := fun p => cm_le_lmax lo hi p y hy
  refine ⟨hab, hl, ?_⟩
  rcases h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨lam, hlam, hq, h | h⟩
  · exact Or.inl h
  · right; left
    have e2 := (cmbp_ddphi_form y α) ▸ (h2.trans (L (cmDDC α)))
    have e3 := (cmbp_ddphi_form y β) ▸ (h3.trans (L (cmDDC β)))
    have e1 := (cmbp_dphi_form y α) ▸ (h1.trans_le (L (cmDC α)))
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cmbp_dd_ge y α β 0 v hv e2 e3
      refine ⟨?_, hd⟩
      have := cmbp_dphi_diff y α v
      have : 0 ≤ (v - α) * (cjDDPhi y α + cjDDPhi y v) / 2 :=
        div_nonneg (mul_nonneg (sub_nonneg.2 hv.1) (add_nonneg e2 hd)) (by norm_num)
      linarith
    · have := h4.trans (L (cmIC α (α + ℓ))); rw [← cmbp_ic_form] at this; linarith
  · right; right; left
    have e2 := (cmbp_ddphi_form y α) ▸ ((M (cmDDC α)).trans h2)
    have e3 := (cmbp_ddphi_form y β) ▸ ((M (cmDDC β)).trans h3)
    have e1 := (cmbp_dphi_form y α) ▸ ((M (cmDC α)).trans_lt h1)
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cmbp_dd_le y α β 0 v hv e2 e3
      refine ⟨?_, hd⟩
      have := cmbp_dphi_diff y α v
      have : (v - α) * (cjDDPhi y α + cjDDPhi y v) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hv.1)
          (add_nonpos e2 hd)) (by norm_num)
      linarith
    · have := (M (cmIC α (α + ℓ))); rw [← cmbp_ic_form] at this; linarith
  · right; right; right; left
    have e2 := (cmbp_ddphi_form y α) ▸ ((M (cmDDC α)).trans h2)
    have e3 := (cmbp_ddphi_form y β) ▸ ((M (cmDDC β)).trans h3)
    have e1 := (cmbp_dphi_form y β) ▸ (h1.trans_le (L (cmDC β)))
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cmbp_dd_le y α β 0 v hv e2 e3
      refine ⟨?_, hd⟩
      have := cmbp_dphi_diff y β v
      have : 0 ≤ (v - β) * (cjDDPhi y β + cjDDPhi y v) / 2 :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hv.2)
          (add_nonpos e3 hd)) (by norm_num)
      linarith
    · have := h4.trans (L (cmIC (β - ℓ) β)); rw [← cmbp_ic_form] at this; linarith
  · right; right; right; right; left
    have e2 := (cmbp_ddphi_form y α) ▸ (h2.trans (L (cmDDC α)))
    have e3 := (cmbp_ddphi_form y β) ▸ (h3.trans (L (cmDDC β)))
    have e1 := (cmbp_dphi_form y β) ▸ ((M (cmDC β)).trans_lt h1)
    refine ⟨fun v hv => ?_, ?_⟩
    · have hd := cmbp_dd_ge y α β 0 v hv e2 e3
      refine ⟨?_, hd⟩
      have := cmbp_dphi_diff y β v
      have : (v - β) * (cjDDPhi y β + cjDDPhi y v) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hv.2)
          (add_nonneg e3 hd)) (by norm_num)
      linarith
    · have := (M (cmIC (β - ℓ) β)); rw [← cmbp_ic_form] at this; linarith
  · right; right; right; right; right
    refine ⟨lam, hlam, hq, Or.inl fun v hv => ?_⟩
    exact cmbp_dd_ge y α β lam v hv
      ((cmbp_ddphi_form y α) ▸ (h.1.trans (L (cmDDC α))))
      ((cmbp_ddphi_form y β) ▸ (h.2.trans (L (cmDDC β))))
  · right; right; right; right; right
    refine ⟨lam, hlam, hq, Or.inr fun v hv => ?_⟩
    have := cmbp_dd_le y α β (-lam) v hv
      ((cmbp_ddphi_form y α) ▸ ((M (cmDDC α)).trans h.1))
      ((cmbp_ddphi_form y β) ▸ ((M (cmDDC β)).trans h.2))
    exact this

end GwPaper.Cr
