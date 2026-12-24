-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjVdc

/-!
# CjVdcRefl: the other three orientations of Lemma S(b) (package)

From `cj_vdc_inc`:
* `φ' < 0, φ'' ≤ 0` (measured from `α`): apply `cj_vdc_inc` to `-φ` and conjugate
  (`exp(I·(-φ)) = conj (exp (I φ))`, `‖conj z‖ = ‖z‖`, `integral_conj`).
* `φ' > 0, φ'' ≤ 0` (measured from `β`): reflect `v ↦ α + β - v` (`intervalIntegral.integral_comp_sub_left`):
  `ψ(v) = -φ(α+β-v)` has `ψ' = φ'(α+β-v) > 0`, `ψ'' = -φ''(α+β-v) ≥ 0`, `ψ(α+ℓ) - ψ(α) = φ(β) - φ(β-ℓ)`;
  conjugate as above.
* `φ' < 0, φ'' ≥ 0` (measured from `β`): reflect without conjugation (`ψ(v) = φ(α+β-v)`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cjr_conj_norm (φ : ℝ → ℝ) (α β : ℝ) (hab : α ≤ β) :
    ‖∫ v in α..β, Complex.exp (Complex.I * ((-φ v : ℝ) : ℂ))‖
      = ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ := by
  have h : ∀ v, Complex.exp (Complex.I * ((-φ v : ℝ) : ℂ))
      = (starRingEnd ℂ) (Complex.exp (Complex.I * (φ v : ℂ))) := by
    intro v
    rw [← Complex.exp_conj]
    congr 1
    simp
  simp_rw [h]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, integral_conj,
    Complex.norm_conj]

private lemma cjr_refl_norm (φ : ℝ → ℝ) (α β : ℝ) :
    ∫ v in α..β, Complex.exp (Complex.I * (φ (α + β - v) : ℂ))
      = ∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ)) := by
  have := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ => Complex.exp (Complex.I * (φ v : ℂ))) (a := α) (b := β) (α + β)
  simpa using this

private lemma cjr_deriv_refl (φ φ' : ℝ → ℝ) (c : ℝ) (hd : ∀ v, HasDerivAt φ (φ' v) v) (v : ℝ) :
    HasDerivAt (fun x => φ (c - x)) (-φ' (c - v)) v :=
  HasDerivAt.comp_const_sub c v (hd (c - v))


theorem cj_vdc_dec_neg (φ φ' φ'' : ℝ → ℝ) (α β ℓ : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (hneg : ∀ v ∈ Set.Icc α β, φ' v < 0) (hconc : ∀ v ∈ Set.Icc α β, φ'' v ≤ 0)
    (hlev : β - α ≤ ℓ ∨ (α + ℓ ≤ β ∧ 2 ≤ φ α - φ (α + ℓ))) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  have h := cj_vdc_inc (fun v => -φ v) (fun v => -φ' v) (fun v => -φ'' v) α β ℓ hab hℓ
    (fun v => (hd v).neg) (fun v => (hdd v).neg) hc.neg
    (fun v hv => by have := hneg v hv; linarith)
    (fun v hv => by have := hconc v hv; linarith)
    (by
      rcases hlev with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by simp only [neg_sub_neg]; linarith⟩)
  rwa [cjr_conj_norm φ α β hab] at h

theorem cj_vdc_inc_right (φ φ' φ'' : ℝ → ℝ) (α β ℓ : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (hpos : ∀ v ∈ Set.Icc α β, 0 < φ' v) (hconc : ∀ v ∈ Set.Icc α β, φ'' v ≤ 0)
    (hlev : β - α ≤ ℓ ∨ (α ≤ β - ℓ ∧ 2 ≤ φ β - φ (β - ℓ))) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  set c := α + β with hc'
  have h := cj_vdc_inc (fun v => -φ (c - v)) (fun v => φ' (c - v)) (fun v => -φ'' (c - v))
    α β ℓ hab hℓ
    (fun v => by exact (cjr_deriv_refl φ φ' c hd v).neg.congr_deriv (by ring))
    (fun v => cjr_deriv_refl φ' φ'' c hdd v)
    (by exact (hc.comp (continuous_const.sub continuous_id)).neg)
    (fun v hv => hpos _ ⟨by simp only [hc']; linarith [hv.2], by simp only [hc']; linarith [hv.1]⟩)
    (fun v hv => by
      have := hconc _ (⟨by simp only [hc']; linarith [hv.2], by simp only [hc']; linarith [hv.1]⟩ : c - v ∈ Set.Icc α β)
      linarith)
    (by
      rcases hlev with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨by linarith, ?_⟩
        have e1 : c - (α + ℓ) = β - ℓ := by simp only [hc']; ring
        have e2 : c - α = β := by simp only [hc']; ring
        simp only [e1, e2]
        linarith)
  rw [cjr_conj_norm (fun v => φ (c - v)) α β hab] at h
  rwa [hc', cjr_refl_norm φ α β] at h

theorem cj_vdc_neg_right (φ φ' φ'' : ℝ → ℝ) (α β ℓ : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (hneg : ∀ v ∈ Set.Icc α β, φ' v < 0) (hconv : ∀ v ∈ Set.Icc α β, 0 ≤ φ'' v)
    (hlev : β - α ≤ ℓ ∨ (α ≤ β - ℓ ∧ 2 ≤ φ (β - ℓ) - φ β)) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  set c := α + β with hc'
  have h := cj_vdc_inc (fun v => φ (c - v)) (fun v => -φ' (c - v)) (fun v => φ'' (c - v))
    α β ℓ hab hℓ
    (fun v => cjr_deriv_refl φ φ' c hd v)
    (fun v => by exact (cjr_deriv_refl φ' φ'' c hdd v).neg.congr_deriv (by ring))
    (hc.comp (continuous_const.sub continuous_id))
    (fun v hv => by
      have := hneg _ (⟨by simp only [hc']; linarith [hv.2], by simp only [hc']; linarith [hv.1]⟩ : c - v ∈ Set.Icc α β)
      linarith)
    (fun v hv => hconv _ ⟨by simp only [hc']; linarith [hv.2], by simp only [hc']; linarith [hv.1]⟩)
    (by
      rcases hlev with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨by linarith, ?_⟩
        have e1 : c - (α + ℓ) = β - ℓ := by simp only [hc']; ring
        have e2 : c - α = β := by simp only [hc']; ring
        simp only [e1, e2]
        linarith)
  rwa [hc', cjr_refl_norm φ α β] at h

end GwPaper.Cr
