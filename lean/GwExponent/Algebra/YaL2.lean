-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaTrunc

/-!
# Part Ya, package YaL2: the `L²` density test (= `ya_L2_of_density`)

Statement: if `F_*ν ≤ C · Leb` (tested on nonnegative measurable functions), then `∫ |E_F f|² ≤ C ∫ |f|² dν`
for every `f ∈ L¹(ν)`; neither `C ≠ ⊤` nor `f ∈ L²(ν)` is needed (they are hypotheses of the frozen
`ya_L2_of_density` and are simply not used).
Source: `EXTENSION.md` sect. A, first paragraph. Template: the end of the private `OneSided.core_bound`
(lines 529-554, monotone convergence over balls) and `halfResponse_sixth` (lines 561-579, measurable modification).

Proof plans.
* `yaL2_of_density_meas` (about 30 lines, `g` measurable): write
  `‖E λ‖ₑ ^ 2 = ⨆ n : ℕ, (closedBall 0 n).indicator (fun l => ‖E l‖ₑ ^ 2) λ` (`le_antisymm`; `≤` with
  `exists_nat_ge ‖λ‖`, `mem_closedBall_zero_iff`, `le_iSup _ n`; `≥` with `iSup_le` and `Set.indicator_le_self`);
  `rw [lintegral_iSup]` (measurability: `(ya_continuous_extG ..).measurable.enorm.pow_const 2 |>.indicator measurableSet_closedBall`;
  monotonicity: `Set.indicator_le_indicator_of_subset (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))`);
  `iSup_le fun n => ?_`; the integrand `(closedBall 0 n).indicator (‖E ·‖ₑ²)` equals `‖(closedBall 0 n).indicator E ·‖ₑ²`
  (`lintegral_congr`, `by_cases h : l ∈ closedBall 0 n <;> simp [h]`); conclude with `ya_trunc_bound`.
* `yaL2_of_density` (about 15 lines): `g := hf1.1.mk f`, measurable by `hf1.1.stronglyMeasurable_mk.measurable`,
  `g =ᵐ[ν] f` by `hf1.1.ae_eq_mk.symm`; `yeExtG ν F f = yeExtG ν F g` (`funext`, `integral_congr_ae`, `filter_upwards`);
  `∫⁻ ‖f‖ₑ² = ∫⁻ ‖g‖ₑ²` (`lintegral_congr_ae`); apply `yaL2_of_density_meas` with `hf1.congr`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The `L²` density test for a measurable kernel. -/
theorem yaL2_of_density_meas {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (C : ℝ≥0∞)
    (hdens : ∀ ψ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable ψ → ∫⁻ x, ψ (F x) ∂ν ≤ C * ∫⁻ y, ψ y)
    (g : X → ℂ) (hgm : Measurable g) (hg1 : Integrable g ν) :
    ∫⁻ lam, ‖yeExtG ν F g lam‖ₑ ^ 2 ≤ C * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
  -- The squared norm is the increasing limit of its restrictions to the balls `B_n`.
  set E := yeExtG ν F g with hE
  let φ : ℕ → ℝ × ℝ × ℝ → ℝ≥0∞ :=
    fun n => (Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator (fun l => ‖E l‖ₑ ^ 2)
  have hmeas : ∀ n : ℕ, Measurable (φ n) := fun n =>
    ((ya_continuous_extG ν F hF g hg1).measurable.eNorm.pow_const 2).indicator measurableSet_closedBall
  have hmono : Monotone φ := by
    intro m n hmn
    have hsub : Metric.closedBall (0 : ℝ × ℝ × ℝ) (m : ℝ) ⊆ Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ) :=
      Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
    exact fun l => Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) l
  have hsup : ∀ l, ‖E l‖ₑ ^ 2 = ⨆ n : ℕ, φ n l := by
    intro l
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖l‖
      have hl : l ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ) := by
        rw [mem_closedBall_zero_iff]
        exact hn
      exact le_iSup_of_le n (le_of_eq (by simp [φ, hl]))
    · exact iSup_le fun n => Set.indicator_le_self _ _ l
  calc ∫⁻ lam, ‖E lam‖ₑ ^ 2 = ∫⁻ lam, ⨆ n : ℕ, φ n lam :=
        lintegral_congr fun l => hsup l
    _ = ⨆ n : ℕ, ∫⁻ lam, φ n lam := lintegral_iSup hmeas hmono
    _ ≤ C * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := by
        refine iSup_le fun n => ?_
        have hpt : ∀ l, φ n l = ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator E l‖ₑ ^ 2 := by
          intro l
          by_cases h : l ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ) <;> simp [φ, h]
        calc ∫⁻ lam, φ n lam
            = ∫⁻ l, ‖(Metric.closedBall (0 : ℝ × ℝ × ℝ) (n : ℝ)).indicator E l‖ₑ ^ 2 :=
              lintegral_congr hpt
          _ ≤ C * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν := ya_trunc_bound ν F hF C hdens g hgm hg1 n

/-- The `L²` density test (`ya_L2_of_density` without the unused hypotheses `C ≠ ⊤`, `f ∈ L²`). -/
theorem yaL2_of_density {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (F : X → ℝ × ℝ × ℝ) (hF : Measurable F) (C : ℝ≥0∞)
    (hdens : ∀ φ : ℝ × ℝ × ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (F x) ∂ν ≤ C * ∫⁻ y, φ y)
    (f : X → ℂ) (hf1 : Integrable f ν) :
    ∫⁻ lam, ‖yeExtG ν F f lam‖ₑ ^ 2 ≤ C * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  -- Replace `f` by its measurable representative; the kernel and the norm integral do not change.
  have hgm : Measurable (hf1.1.mk f) := hf1.1.stronglyMeasurable_mk.measurable
  have hg1 : Integrable (hf1.1.mk f) ν := hf1.congr hf1.1.ae_eq_mk
  have hEq : yeExtG ν F f = yeExtG ν F (hf1.1.mk f) := by
    funext lam
    unfold yeExtG
    apply integral_congr_ae
    filter_upwards [hf1.1.ae_eq_mk] with x hx
    simp only [hx]
  have hnorm : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = ∫⁻ x, ‖hf1.1.mk f x‖ₑ ^ 2 ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hf1.1.ae_eq_mk] with x hx
    simp only [hx]
  rw [hEq, hnorm]
  exact yaL2_of_density_meas ν F hF C hdens (hf1.1.mk f) hgm hg1

end GwExponent.Algebra
