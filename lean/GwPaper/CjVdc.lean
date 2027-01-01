-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CjVdc: Lemma S(b) of U6 (sublevel van der Corput bound), increasing orientation (package)

Statement. Let `φ` be `C²` on `[α, β]` with `φ' > 0` and `φ'' ≥ 0` there (so `|φ'|` is non-decreasing), `0 ≤ ℓ`
and `2 ≤ φ(α + ℓ) - φ(α)` with `α + ℓ ≤ β`. Then `‖∫_α^β e^{iφ}‖ ≤ ℓ`.
(the U6 overlap-integral notes, §1 Lemma S(b): the bound is the length of the 2-sublevel set `{v : φ(v) - φ(α) ≤ 2} ⊆ [α, α+ℓ]`.)

Proof (no layer cake, two integrations by parts with smooth functions only).
Put `h = 1/φ'` (positive, `C¹`, non-increasing: `h' = -φ''/φ'² ≤ 0`), `E(v) = (e^{iφ(v)} - e^{iφ(α)})/i`
(so `E' = φ' e^{iφ}`, `E(α) = 0`) and `m(v) = min(φ(v) - φ(α), 2)`; `‖E(v)‖ = 2|sin((φ(v)-φ(α))/2)| ≤ m(v)`.
1. `∫_α^β e^{iφ} = ∫ h E' = h(β)E(β) - ∫_α^β h' E` (`intervalIntegral.integral_mul_deriv_eq_deriv_mul`).
2. `‖·‖ ≤ h(β) m(β) + ∫_α^β (-h') m` (`norm_integral_le_of_norm_le`, `-h' ≥ 0`).
3. Split at `γ` with `φ(γ) - φ(α) = 2` (IVT, `γ ≤ α + ℓ` because `φ(α+ℓ) - φ(α) ≥ 2` and `φ` increasing):
   on `[γ, β]`, `m = 2` and `∫_γ^β (-h') 2 = 2(h(γ) - h(β))`; on `[α, γ]`, `m = φ - φ(α)` and by parts
   `∫_α^γ (-h')(φ - φ(α)) = -h(γ)·2 + ∫_α^γ h φ' = -2h(γ) + (γ - α)` (`h φ' = 1`).
   Sum with `h(β)·2`: total `= γ - α ≤ ℓ`. (If `β ≤ γ` the same computation on `[α, β]` gives `≤ β - α ≤ ℓ`.)
The case `ℓ ≥ β - α` is the trivial bound `‖∫‖ ≤ β - α` (also proved here as `cj_vdc_trivial`).
Mathlib: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, `intervalIntegral.norm_integral_le_of_norm_le`,
`intermediate_value_Icc`, `Complex.norm_exp_ofReal_mul_I`, `intervalIntegral.integral_deriv_eq_sub`.
Hypotheses are stated with `HasDerivAt` on the closed interval (polynomial phases in our use).
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cj_vdc_trivial (f : ℝ → ℝ) (hf : Continuous f) (α β : ℝ) (hab : α ≤ β) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (f v : ℂ))‖ ≤ β - α := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := α) (b := β) (C := 1) (f := fun v => Complex.exp (Complex.I * (f v : ℂ)))
    (fun x _ => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h

theorem cj_vdc_inc (φ φ' φ'' : ℝ → ℝ) (α β ℓ : ℝ) (hab : α ≤ β) (hℓ : 0 ≤ ℓ)
    (hd : ∀ v, HasDerivAt φ (φ' v) v) (hdd : ∀ v, HasDerivAt φ' (φ'' v) v) (hc : Continuous φ'')
    (hpos : ∀ v ∈ Set.Icc α β, 0 < φ' v) (hconv : ∀ v ∈ Set.Icc α β, 0 ≤ φ'' v)
    (hlev : β - α ≤ ℓ ∨ (α + ℓ ≤ β ∧ 2 ≤ φ (α + ℓ) - φ α)) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (φ v : ℂ))‖ ≤ ℓ := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun v => (hd v).continuousAt
  have hφ'c : Continuous φ' := continuous_iff_continuousAt.2 fun v => (hdd v).continuousAt
  rcases hlev with h1 | ⟨h2, h3⟩
  · exact (cj_vdc_trivial φ hφc α β hab).trans h1
  obtain ⟨γ, ⟨hαγ, hγℓ⟩, hγ⟩ : ∃ γ ∈ Icc α (α + ℓ), φ γ = φ α + 2 :=
    intermediate_value_Icc (by linarith : α ≤ α + ℓ) hφc.continuousOn ⟨by linarith, by linarith⟩
  have hγβ : γ ≤ β := hγℓ.trans h2
  have hmono : MonotoneOn φ (Icc α β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc α β) hφc.continuousOn
    · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]; exact (hpos x (Ioo_subset_Icc_self hx)).le
  have hne : ∀ x ∈ Icc α β, φ' x ≠ 0 := fun x hx => (hpos x hx).ne'
  set u : ℝ → ℂ := fun x => (((φ' x)⁻¹ : ℝ) : ℂ) with hu_def
  set u' : ℝ → ℂ := fun x => ((-(φ'' x) / (φ' x) ^ 2 : ℝ) : ℂ) with hu'_def
  set E : ℝ → ℂ := fun x =>
    (Complex.exp (Complex.I * φ x) - Complex.exp (Complex.I * φ α)) * (-Complex.I) with hE_def
  set E' : ℝ → ℂ := fun x => Complex.exp (Complex.I * φ x) * (φ' x : ℂ) with hE'_def
  have hu : ∀ x ∈ uIcc α β, HasDerivAt u (u' x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact ((hdd x).inv (hne x hx)).ofReal_comp
  have hE : ∀ x, HasDerivAt E (E' x) x := by
    intro x
    have h1 : HasDerivAt (fun y => Complex.I * (φ y : ℂ)) (Complex.I * (φ' x : ℂ)) x :=
      (hd x).ofReal_comp.const_mul Complex.I
    have h2 := (h1.cexp.sub_const (Complex.exp (Complex.I * φ α))).mul_const (-Complex.I)
    convert h2 using 1
    simp only [E']
    ring_nf
    rw [Complex.I_sq]; ring
  have hu'c : ContinuousOn u' (uIcc α β) := by
    rw [uIcc_of_le hab]
    apply Complex.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div hc.neg.continuousOn (hφ'c.pow 2).continuousOn
    intro x hx; exact pow_ne_zero 2 (hne x hx)
  have hE'c : Continuous E' := by
    simp only [E']; fun_prop
  have hEc : Continuous E := by
    simp only [E]; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hE x)
    hu'c.intervalIntegrable (hE'c.intervalIntegrable α β)
  have hlhs : ∫ x in α..β, u x * E' x = ∫ x in α..β, Complex.exp (Complex.I * (φ x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have h0 : (φ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hne x hx)
    simp only [u, E']
    push_cast
    field_simp
  have hEα : E α = 0 := by simp [E]
  rw [hlhs, hEα, mul_zero, sub_zero] at hibp
  rw [hibp]
  have hEn2 : ∀ x, ‖E x‖ ≤ 2 := by
    intro x; simp only [E]; rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc _ ≤ ‖Complex.exp (Complex.I * φ x)‖ + ‖Complex.exp (Complex.I * φ α)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I, mul_comm, Complex.norm_exp_ofReal_mul_I]
        norm_num
  have hEnφ : ∀ x, ‖E x‖ ≤ |φ x - φ α| := by
    intro x; simp only [E]; rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    have : Complex.exp (Complex.I * φ x) - Complex.exp (Complex.I * φ α) =
        Complex.exp (Complex.I * φ α) * (Complex.exp (Complex.I * ((φ x - φ α : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast; ring
    rw [this, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hu'n : ∀ x ∈ Icc α β, ‖u' x‖ = φ'' x / (φ' x) ^ 2 := by
    intro x hx
    simp only [u', Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hconv x hx)) (sq_nonneg _))]
    ring
  have hgc : ContinuousOn (fun x => φ'' x / (φ' x) ^ 2) (Icc α β) :=
    ContinuousOn.div hc.continuousOn (hφ'c.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (hne x hx))
  have hsubA : uIcc α γ ⊆ Icc α β := by
    rw [uIcc_of_le hαγ]; exact Icc_subset_Icc le_rfl hγβ
  have hsubB : uIcc γ β ⊆ Icc α β := by
    rw [uIcc_of_le hγβ]; exact Icc_subset_Icc hαγ le_rfl
  have hw : ∀ x ∈ uIcc α γ, HasDerivAt (fun y => y - (φ' y)⁻¹ * (φ y - φ α))
      (φ'' x / (φ' x) ^ 2 * (φ x - φ α)) x := by
    intro x hx
    have hx0 := hne x (hsubA hx)
    have h3 : HasDerivAt (fun y => (φ' y)⁻¹ * (φ y - φ α))
        ((-φ'' x / φ' x ^ 2) * (φ x - φ α) + (φ' x)⁻¹ * φ' x) x :=
      ((hdd x).inv hx0).mul ((hd x).sub_const (φ α))
    refine ((hasDerivAt_id' x).sub h3).congr_deriv ?_
    field_simp
    ring
  have hw2 : ∀ x ∈ uIcc γ β, HasDerivAt (fun y => -2 * (φ' y)⁻¹) (φ'' x / (φ' x) ^ 2 * 2) x := by
    intro x hx
    have hx0 := hne x (hsubB hx)
    have := ((hdd x).inv hx0).const_mul (-2)
    convert this using 1
    ring
  have hI1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hw
    (((hgc.mono hsubA).mul (hφc.sub continuous_const).continuousOn).intervalIntegrable)
  have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hw2
    (((hgc.mono hsubB).mul continuousOn_const).intervalIntegrable)
  have hfc : ContinuousOn (fun x => u' x * E x) (Icc α β) := by
    rw [← uIcc_of_le hab]; exact hu'c.mul hEc.continuousOn
  have hA : ‖∫ x in α..γ, u' x * E x‖ ≤ ∫ x in α..γ, φ'' x / (φ' x) ^ 2 * (φ x - φ α) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hαγ
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hx' : x ∈ Icc α β := ⟨hx.1.le, hx.2.trans hγβ⟩
      rw [norm_mul, hu'n x hx']
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (hconv x hx') (sq_nonneg _))
      refine (hEnφ x).trans (le_of_eq (abs_of_nonneg ?_))
      exact sub_nonneg.2 (hmono ⟨le_rfl, hab⟩ hx' hx.1.le)
    · exact ((hgc.mono hsubA).mul (hφc.sub continuous_const).continuousOn).intervalIntegrable
  have hB : ‖∫ x in γ..β, u' x * E x‖ ≤ ∫ x in γ..β, φ'' x / (φ' x) ^ 2 * 2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hγβ
    · refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hx' : x ∈ Icc α β := ⟨hαγ.trans hx.1.le, hx.2⟩
      rw [norm_mul, hu'n x hx']
      exact mul_le_mul_of_nonneg_left (hEn2 x) (div_nonneg (hconv x hx') (sq_nonneg _))
    · exact ((hgc.mono hsubB).mul continuousOn_const).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := γ)
    ((hfc.mono hsubA).intervalIntegrable) ((hfc.mono hsubB).intervalIntegrable)]
  have huβ : ‖u β * E β‖ ≤ (φ' β)⁻¹ * 2 := by
    rw [norm_mul]
    simp only [u, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (hpos β ⟨hab, le_rfl⟩))]
    exact mul_le_mul_of_nonneg_left (hEn2 β) (inv_pos.2 (hpos β ⟨hab, le_rfl⟩)).le
  have h2' : φ γ - φ α = 2 := by linarith
  rw [h2', sub_self, mul_zero, sub_zero] at hI1
  calc _ ≤ ‖u β * E β‖ + (‖∫ x in α..γ, u' x * E x‖ + ‖∫ x in γ..β, u' x * E x‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ℓ := by linarith

end GwPaper.Cr
