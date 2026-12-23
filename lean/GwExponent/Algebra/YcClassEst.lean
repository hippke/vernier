-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDens1
import GwExponent.Algebra.YcDens2
import GwExponent.Algebra.YcL4
import GwExponent.Algebra.YcHolder
import GwExponent.Algebra.YcConst

/-!
# Yc package `YcClassEst`: the scale-invariant estimate for one class

Statement `yc_class_est` (`3 ≤ k ≤ 5`, `yeNet ε ≠ 0`, distinct `a, b, m`, `R > 0`, `0 < δ ≤ 1/2`, any `J`):
for `g ∈ L¹ ∩ L²(ℝᵏ)` vanishing off `Q = ycClass a b m R δ J`,
`∫_{ℝ³} |E_k g|^{12/k} ≤ ycKcls · (∫ |g|²)^{6/k}`, uniformly in `R`, `δ`, `J`.

Source: architect plan steps 2-3 (`L²` and `L⁴` density tests + Hölder, `θ = 2 - k/3`). Replaces EXTENSION.md B1's
Hausdorff-Young step and B2's cut-off/interpolation step.

Proof plan (`ν = volume.restrict Q`, `F = yeF ε`, `q = 12/k`, `θ = ycTheta k`, `A = ∫⁻ ‖g‖ₑ² dν`,
`D₁ = ofReal (ycN1 · ycD k R δ)`, `D₂ = ofReal (ycN2 · ycD k R δ · ycV k R δ)`):
1. `yeExt ε g = yeExtG ν F g`: `funext λ`; `unfold yeExt yeExtG`;
   `(setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hgQ x hx])).symm`.
2. `L²`: `ya_L2_of_density ν F (yc_yeF_measurable ε) D₁ ENNReal.ofReal_ne_top (yc_class_density ...) g
   hg1.restrict hg2.restrict` gives `∫⁻ ‖E‖ₑ ^ 2 ≤ D₁ A`; convert `^ 2` to `^ (2:ℝ)` (`ENNReal.rpow_two` /
   `ENNReal.rpow_natCast`).
3. `L⁴`: `yc_L4_of_density ν F (yc_yeF_measurable ε) D₂ ENNReal.ofReal_ne_top (yc_class_density2 ...) g
   hg1.restrict hg2.restrict` gives `∫⁻ ‖E‖ₑ ^ (4:ℝ) ≤ D₂ A²`.
4. `AEMeasurable`: `(yc_extG_continuous ν F (yc_yeF_measurable ε) g hg1.restrict).measurable.aemeasurable`.
5. `yc_holder_bound volume _ _ q θ` with `yc_exponents` (`0 ≤ θ ≤ 1`, `1/q = ...`):
   `∫⁻ ‖E‖ₑ^q ≤ D₁^{(1-θ)q/2} D₂^{θq/4} A^{q/2}`; then `yc_const_bound` for the constant (`mul_le_mul_right'`).
6. `A ≤ ∫⁻ ‖g‖ₑ²` (`setLIntegral_le_lintegral`) and `ENNReal.rpow_le_rpow` (`q/2 ≥ 0`); `q/2 = 6/k`
   (`(12:ℝ)/k/2 = 6/k` by `ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_class_est {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0)
    {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (J : ℕ) (g : (Fin k → ℝ) → ℂ) (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hgQ : ∀ x, x ∉ ycClass a b m R δ J → g x = 0) :
    ∫⁻ lam, ‖yeExt ε g lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal ycKcls * (∫⁻ x, ‖g x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
  set Q := ycClass a b m R δ J with hQ
  set ν : Measure (Fin k → ℝ) := volume.restrict Q with hν
  have hFm : Measurable (yeF ε) := yc_yeF_measurable ε
  have hg1' : Integrable g ν := hg1.restrict
  have hg2' : MemLp g 2 ν := hg2.restrict Q
  -- Step 1: `yeExt ε g = yeExtG ν (yeF ε) g`
  have hext : yeExt ε g = yeExtG ν (yeF ε) g := by
    funext lam
    unfold yeExt yeExtG
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [hgQ x hx])).symm
  rw [hext]
  -- Steps 2-3: the `L²` and `L⁴` tests
  have h2 := ya_L2_of_density ν (yeF ε) hFm (ENNReal.ofReal (ycN1 * ycD k R δ))
    ENNReal.ofReal_ne_top
    (fun φ hφ => yc_class_density hk3 hk5 ε hε hab ham hbm hR hδ hδ2 J φ hφ) g hg1' hg2'
  have h4 := yc_L4_of_density ν (yeF ε) hFm (ENNReal.ofReal (ycN2 * ycD k R δ * ycV k R δ))
    ENNReal.ofReal_ne_top
    (fun φ hφ => yc_class_density2 hk3 hk5 ε hε hab ham hbm hR hδ hδ2 J φ hφ) g hg1' hg2'
  have h2' : ∫⁻ lam, ‖yeExtG ν (yeF ε) g lam‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (ycN1 * ycD k R δ) * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
    simpa only [ENNReal.rpow_two] using h2
  -- Step 4: measurability
  have hmeas : AEMeasurable (yeExtG ν (yeF ε) g) volume :=
    (yc_extG_continuous ν (yeF ε) hFm g hg1').measurable.aemeasurable
  -- Step 5: Hölder
  obtain ⟨hθ0, hθ1, hq, -⟩ := yc_exponents hk3 hk5
  have hH := yc_holder_bound volume (yeExtG ν (yeF ε) g) hmeas ((12 : ℝ) / k) (ycTheta k) hθ0 hθ1
    hq _ _ _ h2' h4
  have hq2 : (12 : ℝ) / k / 2 = 6 / k := by ring
  rw [hq2] at hH
  refine hH.trans ?_
  have hA : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ ((6 : ℝ) / k) ≤ (∫⁻ x, ‖g x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact setLIntegral_le_lintegral _ _
  calc _ ≤ ENNReal.ofReal ycKcls * (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν) ^ ((6 : ℝ) / k) :=
        mul_le_mul_left (yc_const_bound hk3 hk5 hR hδ hδ2) _
    _ ≤ _ := mul_le_mul_right hA _

end GwExponent.Algebra
