-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjVdcRefl

/-!
# CjVdcRoot: root piece of Lemma S (`φ'' ≥ λ > 0`, `φ'` may vanish once) (package)

Statement. If `φ'' ≥ λ > 0` on `[α, β]` and `16 ≤ λ ℓ²`, `0 ≤ ℓ`, then `‖∫_α^β e^{iφ}‖ ≤ ℓ`.
Proof. `φ'` is strictly increasing on `[α, β]`. Three cases:
(i) `φ' > 0` on `(α, β]`... handle uniformly with `ε`: for every small `ε > 0`, let `r` be the zero of `φ'` (IVT) if
there is one, otherwise `r = α` or `r = β`. On `[r + ε, β]`: `φ' > 0`, `φ'' ≥ 0`, and with `ℓ₁ = ℓ/2`
`φ(r+ε+ℓ₁) - φ(r+ε) ≥ λ ℓ₁²/2 ≥ 2` (Taylor with `φ'(r+ε) ≥ 0`: `MonotoneOn` of `φ'`, `integral` of `φ'`), so
`cj_vdc_inc` gives `≤ ℓ/2`; on `[α, r - ε]` the mirror `cj_vdc_neg_right` gives `≤ ℓ/2`; the two `ε`-gaps cost
`≤ 2ε` (`cj_vdc_trivial`). Let `ε → 0` (`le_of_forall_pos_lt_add`). (`intervalIntegral.integral_add_adjacent_intervals`.)
The concave version (`φ'' ≤ -λ`) by conjugation (`φ ↦ -φ`).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cjroot_mono (f f' : ℝ → ℝ) (hf : ∀ v, HasDerivAt f (f' v) v) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ v ∈ Set.Icc x y, 0 ≤ f' v) : f x ≤ f y := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (continuous_iff_continuousAt.2 fun v => (hf v).continuousAt).continuousOn
    (fun v _ => (hf v).differentiableAt.differentiableWithinAt)
    (fun v hv => by rw [(hf v).deriv]; exact h v (interior_subset hv))
  exact hm ⟨le_refl x, hxy⟩ ⟨hxy, le_refl y⟩ hxy

private lemma cjroot_slope (φ' φ'' : ℝ → ℝ) (α β lam : ℝ)
    (hdd : ∀ v, HasDerivAt φ' (φ'' v) v)
    (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v) {x y : ℝ} (hx : x ∈ Set.Icc α β)
    (hy : y ∈ Set.Icc α β) (hxy : x ≤ y) : lam * (y - x) ≤ φ' y - φ' x := by
  have h := cjroot_mono (fun v => φ' v - lam * v) (fun v => φ'' v - lam)
    (fun v => ((hdd v).sub ((hasDerivAt_id v).const_mul lam)).congr_deriv (by simp)) hxy
    (fun v hv => by
      have := hconvex v ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
      linarith)
  linarith

private lemma cjroot_taylor_r (φ φ' φ'' : ℝ → ℝ) (α β lam : ℝ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v)
    (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v) {x y : ℝ} (hx : x ∈ Set.Icc α β)
    (hy : y ∈ Set.Icc α β) (hxy : x ≤ y) :
    φ x + φ' x * (y - x) + lam * (y - x) ^ 2 / 2 ≤ φ y := by
  have h := cjroot_mono (fun v => φ v - φ' x * v - lam * (v - x) ^ 2 / 2)
    (fun v => φ' v - φ' x - lam * (v - x))
    (fun v => by
      have h2 : HasDerivAt (fun v : ℝ => v - x) 1 v := (hasDerivAt_id v).sub_const x
      have h4 := ((hd v).sub ((hasDerivAt_id v).const_mul (φ' x))).sub
        (((h2.pow 2).const_mul lam).div_const 2)
      exact h4.congr_deriv (by simp; ring)) hxy
    (fun v hv => by
      have := cjroot_slope φ' φ'' α β lam hdd hconvex hx ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩ hv.1
      linarith)
  nlinarith [h]

private lemma cjroot_taylor_l (φ φ' φ'' : ℝ → ℝ) (α β lam : ℝ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v)
    (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v) {x y : ℝ} (hx : x ∈ Set.Icc α β)
    (hy : y ∈ Set.Icc α β) (hxy : x ≤ y) :
    φ y + φ' y * (x - y) + lam * (y - x) ^ 2 / 2 ≤ φ x := by
  have h := cjroot_mono (fun v => -φ v + φ' y * v + lam * (v - y) ^ 2 / 2)
    (fun v => -φ' v + φ' y + lam * (v - y))
    (fun v => by
      have h2 : HasDerivAt (fun v : ℝ => v - y) 1 v := (hasDerivAt_id v).sub_const y
      have h4 := ((hd v).neg.add ((hasDerivAt_id v).const_mul (φ' y))).add
        (((h2.pow 2).const_mul lam).div_const 2)
      exact h4.congr_deriv (by simp; ring)) hxy
    (fun v hv => by
      have := cjroot_slope φ' φ'' α β lam hdd hconvex ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩ hy hv.2
      linarith)
  nlinarith [h]

private lemma cjroot_right (φ φ' φ'' : ℝ → ℝ) (α β ℓ lam : ℝ) (hℓ : 0 ≤ ℓ) (hlam : 0 < lam)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (h16 : 16 ≤ lam * ℓ ^ 2) (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v)
    {a b : ℝ} (ha : a ∈ Set.Icc α β) (hb : b ∈ Set.Icc α β) (hab : a ≤ b) (hpa : 0 < φ' a) :
    ‖∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 := by
  have hv : ∀ v ∈ Set.Icc a b, v ∈ Set.Icc α β := fun v hv => ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
  refine cj_vdc_inc φ φ' φ'' a b (ℓ / 2) hab (by linarith) hd hdd hc ?_ ?_ ?_
  · intro v hv'
    have := cjroot_slope φ' φ'' α β lam hdd hconvex ha (hv v hv') hv'.1
    nlinarith [mul_nonneg hlam.le (sub_nonneg.2 hv'.1)]
  · intro v hv'
    have := hconvex v (hv v hv')
    linarith
  · by_cases h : b - a ≤ ℓ / 2
    · exact Or.inl h
    · right
      have hm : a + ℓ / 2 ≤ b := by linarith
      refine ⟨hm, ?_⟩
      have := cjroot_taylor_r φ φ' φ'' α β lam hd hdd hconvex ha
        (hv (a + ℓ / 2) ⟨by linarith, hm⟩) (by linarith)
      have e : a + ℓ / 2 - a = ℓ / 2 := by ring
      rw [e] at this
      nlinarith [mul_nonneg hpa.le hℓ]

private lemma cjroot_left (φ φ' φ'' : ℝ → ℝ) (α β ℓ lam : ℝ) (hℓ : 0 ≤ ℓ) (hlam : 0 < lam)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (h16 : 16 ≤ lam * ℓ ^ 2) (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v)
    {a b : ℝ} (ha : a ∈ Set.Icc α β) (hb : b ∈ Set.Icc α β) (hab : a ≤ b) (hpb : φ' b < 0) :
    ‖∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 := by
  have hv : ∀ v ∈ Set.Icc a b, v ∈ Set.Icc α β := fun v hv => ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
  refine cj_vdc_neg_right φ φ' φ'' a b (ℓ / 2) hab (by linarith) hd hdd hc ?_ ?_ ?_
  · intro v hv'
    have := cjroot_slope φ' φ'' α β lam hdd hconvex (hv v hv') hb hv'.2
    nlinarith [mul_nonneg hlam.le (sub_nonneg.2 hv'.2)]
  · intro v hv'
    have := hconvex v (hv v hv')
    linarith
  · by_cases h : b - a ≤ ℓ / 2
    · exact Or.inl h
    · right
      have hm : a ≤ b - ℓ / 2 := by linarith
      refine ⟨hm, ?_⟩
      have := cjroot_taylor_l φ φ' φ'' α β lam hd hdd hconvex
        (hv (b - ℓ / 2) ⟨hm, by linarith⟩) hb (by linarith)
      have e : b - (b - ℓ / 2) = ℓ / 2 := by ring
      have e2 : b - ℓ / 2 - b = -(ℓ / 2) := by ring
      rw [e] at this
      rw [e2] at this
      nlinarith [mul_nonneg (neg_nonneg.2 hpb.le) hℓ]

private lemma cjroot_convex (φ φ' φ'' : ℝ → ℝ) (α β ℓ lam : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ)
    (hlam : 0 < lam)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (h16 : 16 ≤ lam * ℓ ^ 2) (hconvex : ∀ v ∈ Set.Icc α β, lam ≤ φ'' v) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun v => (hd v).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.2 fun v => (hdd v).continuousAt
  have hα : α ∈ Set.Icc α β := ⟨le_rfl, hab⟩
  have hβ : β ∈ Set.Icc α β := ⟨hab, le_rfl⟩
  have hR : ∀ {a b : ℝ}, a ∈ Set.Icc α β → b ∈ Set.Icc α β → a ≤ b → 0 < φ' a →
      ‖∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 :=
    fun ha hb hab hp => cjroot_right φ φ' φ'' α β ℓ lam hℓ hlam hd hdd hc h16 hconvex ha hb hab hp
  have hL : ∀ {a b : ℝ}, a ∈ Set.Icc α β → b ∈ Set.Icc α β → a ≤ b → φ' b < 0 →
      ‖∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 :=
    fun ha hb hab hp => cjroot_left φ φ' φ'' α β ℓ lam hℓ hlam hd hdd hc h16 hconvex ha hb hab hp
  have hsl : ∀ {x y : ℝ}, x ∈ Set.Icc α β → y ∈ Set.Icc α β → x ≤ y →
      lam * (y - x) ≤ φ' y - φ' x := fun hx hy hxy => cjroot_slope φ' φ'' α β lam hdd hconvex hx hy hxy
  by_cases h1 : 0 < φ' α
  · exact (hR hα hβ hab h1).trans (by linarith)
  by_cases h2 : φ' β < 0
  · exact (hL hα hβ hab h2).trans (by linarith)
  push Not at h1 h2
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hab hφ'c.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (φ' α) (φ' β) from ⟨h1, h2⟩)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ : ∃ a, α ≤ a ∧ a ≤ r ∧ r - a ≤ δ ∧
      ‖∫ v in α..a, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 := by
    by_cases hrd : α ≤ r - δ
    · refine ⟨r - δ, hrd, by linarith, by linarith, ?_⟩
      have hamem : r - δ ∈ Set.Icc α β := ⟨hrd, by linarith [hr.2]⟩
      refine hL hα hamem hrd ?_
      have := hsl hamem hr (by linarith)
      rw [hr0] at this
      nlinarith
    · refine ⟨α, le_rfl, hr.1, by linarith, ?_⟩
      simp only [intervalIntegral.integral_same, norm_zero]
      linarith
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ : ∃ b, r ≤ b ∧ b ≤ β ∧ b - r ≤ δ ∧
      ‖∫ v in b..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ / 2 := by
    by_cases hrd : r + δ ≤ β
    · refine ⟨r + δ, by linarith, hrd, by linarith, ?_⟩
      have hbmem : r + δ ∈ Set.Icc α β := ⟨by linarith [hr.1], hrd⟩
      refine hR hbmem hβ hrd ?_
      have := hsl hr hbmem (by linarith)
      rw [hr0] at this
      nlinarith
    · refine ⟨β, hr.2, le_rfl, by linarith, ?_⟩
      simp only [intervalIntegral.integral_same, norm_zero]
      linarith
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun v => Complex.exp (Complex.I * (φ v : ℂ)))
      MeasureTheory.volume x y := fun x y =>
    (by fun_prop : Continuous fun v => Complex.exp (Complex.I * (φ v : ℂ))).intervalIntegrable x y
  have hsplit : ∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))
      = (∫ v in α..a, Complex.exp (Complex.I * (φ v : ℂ)))
        + (∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ)))
        + ∫ v in b..β, Complex.exp (Complex.I * (φ v : ℂ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hm := cj_vdc_trivial φ hφc a b (ha2.trans hb1)
  rw [hsplit]
  calc _ ≤ ‖(∫ v in α..a, Complex.exp (Complex.I * (φ v : ℂ)))
        + (∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ)))‖
        + ‖∫ v in b..β, Complex.exp (Complex.I * (φ v : ℂ))‖ := norm_add_le _ _
    _ ≤ ‖∫ v in α..a, Complex.exp (Complex.I * (φ v : ℂ))‖
        + ‖∫ v in a..b, Complex.exp (Complex.I * (φ v : ℂ))‖
        + ‖∫ v in b..β, Complex.exp (Complex.I * (φ v : ℂ))‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ ℓ + ε := by linarith

private lemma cjroot_conj_norm (φ : ℝ → ℝ) (α β : ℝ) (hab : α ≤ β) :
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

theorem cj_vdc_root (φ φ' φ'' : ℝ → ℝ) (α β ℓ lam : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ) (hlam : 0 < lam)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (h16 : 16 ≤ lam * ℓ ^ 2)
    (hsep : (∀ v ∈ Set.Icc α β, lam ≤ φ'' v) ∨ (∀ v ∈ Set.Icc α β, φ'' v ≤ -lam)) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  rcases hsep with h | h
  · exact cjroot_convex φ φ' φ'' α β ℓ lam hab hℓ hlam hd hdd hc h16 h
  · have := cjroot_convex (fun v => -φ v) (fun v => -φ' v) (fun v => -φ'' v) α β ℓ lam hab hℓ hlam
      (fun v => (hd v).neg) (fun v => (hdd v).neg) hc.neg h16
      (fun v hv => by have := h v hv; linarith)
    rwa [cjroot_conj_norm φ α β hab] at this

end GwPaper.Cr
