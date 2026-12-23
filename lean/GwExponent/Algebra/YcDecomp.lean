-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcWeights
import GwExponent.Algebra.YcMeas

/-!
# Yc package `YcDecomp`: decomposition of the kernel and of its extension

Notation: `s = ycIdx k T`, `Q = ycQ k T`, `w c = ycW s Q c`, `D = ycDisc k T = cube \ ⋃_{c∈s} Q c`.
Statements:
* `yc_decomp_pt`: if `f = 0` off `[-T,T]ᵏ` then `f x = ∑_{c∈s} w c x · f x + 1_D(x) f x` for every `x`.
* `yc_wf_integrable`, `yc_wf_memLp`: `w c · f ∈ L¹ ∩ L²` for `f ∈ L¹ ∩ L²` (generic `s`, measurable `Q`).
* `yc_wf_support`: `w c · f` vanishes off `Q c`.
* `yc_disc_integrable`, `yc_disc_memLp`: `1_D f ∈ L¹ ∩ L²`.
* `yc_ext_decomp`: `yeExt ε f λ = ∑_{c∈s} yeExt ε (w c · f) λ + yeExt ε (1_D f) λ`.

Source: architect plan step 1 (with the partition of unity of `YcWeights` instead of `disjointed`).

Proof plan:
* `yc_decomp_pt`: by cases. `x ∉ cube`: `f x = 0`, every term `0` (`mul_zero`, `Set.indicator_apply`). `x ∈ cube`,
  `x ∈ ⋃ Q`: `← Finset.sum_mul`, `← Complex.ofReal_sum`, `ycW_sum_one`, `x ∉ D` (`Set.mem_diff`), `one_mul`, `add_zero`.
  `x ∈ cube`, `x ∉ ⋃ Q`: `x ∈ D`, `ycW_sum_zero`, `zero_mul`, `zero_add`, `Set.indicator_of_mem`.
* `yc_wf_integrable`: `hf.bdd_mul` (`MeasureTheory.Integrable.bdd_mul`) with
  `(Complex.measurable_ofReal.comp (ycW_measurable s Q hQ c)).aestronglyMeasurable` and the bound
  `‖(w:ℂ)‖ ≤ 1` (`Complex.norm_real`, `abs_of_nonneg`, `ycW_nonneg`, `ycW_le_one`). (Check the argument order of
  `Integrable.bdd_mul` / `Integrable.bdd_mul'` in this Mathlib.)
* `yc_wf_memLp`: `hf.mono` (`MemLp.of_le` : `MemLp g p μ → AEStronglyMeasurable f μ → (∀ᵐ x, ‖f x‖ ≤ ‖g x‖) → MemLp f p μ`)
  with `‖w x · f x‖ ≤ ‖f x‖` (`norm_mul`, bound above, `mul_le_of_le_one_left`).
* `yc_wf_support`: `ycW_eq_zero`, `Complex.ofReal_zero`, `zero_mul`.
* `yc_disc_integrable`: `hf.indicator (yc_disc_measurableSet k T)`; `yc_disc_memLp`: `hf.indicator (yc_disc_measurableSet k T)`
  (`MemLp.indicator`).
* `yc_ext_decomp`: `unfold yeExt yeExtG`; rewrite `f x` by `yc_decomp_pt` inside the integral (`integral_congr_ae` /
  `congr` with `funext`), `add_mul`, `Finset.sum_mul`; `integral_add` (integrability of `(∑ ...) * phase` and of
  `1_D f * phase`: `Integrable.mul_of_bdd`-style, `‖yePhase‖ = 1`, or `Integrable.bdd_mul` with the phase as the
  bounded factor, measurable by `yc_yeF_measurable` and continuity of `yePhase`), `integral_finsetSum`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The phase `yePhase λ y` has modulus one. Used for the bounds of the extension integrands. -/
private lemma yc_norm_yePhase_aux (lam y : ℝ × ℝ × ℝ) : ‖yePhase lam y‖ = 1 := by
  unfold yePhase
  have h : 2 * Real.pi * Complex.I * (dot3 lam y : ℂ) =
      ((2 * Real.pi * dot3 lam y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The map `x ↦ yePhase λ (F x)` is measurable (`yePhase λ` is continuous, `yeF ε` is measurable). -/
private lemma yc_phase_comp_measurable {k : ℕ} (ε : Fin k → Bool) (lam : ℝ × ℝ × ℝ) :
    Measurable (fun x : Fin k → ℝ => yePhase lam (yeF ε x)) := by
  have hc : Continuous (fun y : ℝ × ℝ × ℝ => yePhase lam y) := by
    unfold yePhase dot3; fun_prop
  exact hc.measurable.comp (yc_yeF_measurable ε)

/-- Multiplying an integrable function by the phase `yePhase λ (yeF ε ·)` keeps integrability. -/
private lemma yc_phase_integrable {k : ℕ} (ε : Fin k → Bool) (lam : ℝ × ℝ × ℝ) {g : (Fin k → ℝ) → ℂ}
    (hg : Integrable g) : Integrable (fun x => g x * yePhase lam (yeF ε x)) :=
  hg.mul_bdd (yc_phase_comp_measurable ε lam).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (yc_norm_yePhase_aux lam (yeF ε x)).le)

theorem yc_decomp_pt {k : ℕ} {T : ℝ} (f : (Fin k → ℝ) → ℂ) (hf : ∀ x, x ∉ yeCube k T → f x = 0)
    (x : Fin k → ℝ) :
    f x = ∑ c ∈ ycIdx k T, (ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x + (ycDisc k T).indicator f x := by
  by_cases hcube : x ∈ yeCube k T
  · by_cases hU : x ∈ ⋃ c ∈ ycIdx k T, ycQ k T c
    · have hsum : ∑ c ∈ ycIdx k T, (ycW (ycIdx k T) (ycQ k T) c x : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, ycW_sum_one _ _ hU]; simp
      have hD : x ∉ ycDisc k T := fun h => h.2 hU
      rw [← Finset.sum_mul, hsum, one_mul, Set.indicator_of_notMem hD, add_zero]
    · have hsum : ∑ c ∈ ycIdx k T, (ycW (ycIdx k T) (ycQ k T) c x : ℂ) = 0 := by
        rw [← Complex.ofReal_sum, ycW_sum_zero _ _ hU]; simp
      have hD : x ∈ ycDisc k T := ⟨hcube, hU⟩
      rw [← Finset.sum_mul, hsum, zero_mul, zero_add, Set.indicator_of_mem hD]
  · have hD : x ∉ ycDisc k T := fun h => hcube h.1
    rw [Set.indicator_of_notMem hD, hf x hcube]
    simp

theorem yc_wf_integrable {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (Q : ι → Set α)
    (hQ : ∀ c, MeasurableSet (Q c)) (c : ι) {f : α → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => (ycW s Q c x : ℂ) * f x) μ := by
  refine hf.bdd_mul (c := 1) (Complex.measurable_ofReal.comp (ycW_measurable s Q hQ c)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (ycW_nonneg s Q c x)]
  exact ycW_le_one s Q c x

theorem yc_wf_memLp {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (Q : ι → Set α)
    (hQ : ∀ c, MeasurableSet (Q c)) (c : ι) {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => (ycW s Q c x : ℂ) * f x) 2 μ := by
  refine MemLp.of_le hf
    ((Complex.measurable_ofReal.comp (ycW_measurable s Q hQ c)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ycW_nonneg s Q c x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ycW_le_one s Q c x)

theorem yc_wf_support {ι α : Type*} (s : Finset ι) (Q : ι → Set α) (c : ι) (f : α → ℂ) (x : α)
    (hx : x ∉ Q c) : (ycW s Q c x : ℂ) * f x = 0 := by
  rw [ycW_eq_zero s Q c hx]; simp

theorem yc_disc_integrable {k : ℕ} {T : ℝ} {f : (Fin k → ℝ) → ℂ} (hf : Integrable f) :
    Integrable ((ycDisc k T).indicator f) := by
  exact hf.indicator (yc_disc_measurableSet k T)

theorem yc_disc_memLp {k : ℕ} {T : ℝ} {f : (Fin k → ℝ) → ℂ} (hf : MemLp f 2) :
    MemLp ((ycDisc k T).indicator f) 2 := by
  exact hf.indicator (yc_disc_measurableSet k T).nullMeasurableSet

theorem yc_ext_decomp {k : ℕ} {T : ℝ} (ε : Fin k → Bool) (f : (Fin k → ℝ) → ℂ) (hf1 : Integrable f)
    (hf : ∀ x, x ∉ yeCube k T → f x = 0) (lam : ℝ × ℝ × ℝ) :
    yeExt ε f lam = ∑ c ∈ ycIdx k T, yeExt ε (fun x => (ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x) lam +
      yeExt ε ((ycDisc k T).indicator f) lam := by
  have hfun : (fun x => f x * yePhase lam (yeF ε x)) = fun x =>
      ∑ c ∈ ycIdx k T, (ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x * yePhase lam (yeF ε x) +
        (ycDisc k T).indicator f x * yePhase lam (yeF ε x) := by
    funext x
    conv_lhs => rw [yc_decomp_pt f hf x]
    rw [add_mul, Finset.sum_mul]
  have hI1 : Integrable (fun x => ∑ c ∈ ycIdx k T,
      (ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x * yePhase lam (yeF ε x)) :=
    integrable_finsetSum _ fun c _ =>
      yc_phase_integrable ε lam (yc_wf_integrable (ycIdx k T) (ycQ k T) (yc_Q_measurableSet k T) c hf1)
  have hI2 : Integrable (fun x => (ycDisc k T).indicator f x * yePhase lam (yeF ε x)) :=
    yc_phase_integrable ε lam (yc_disc_integrable hf1)
  unfold yeExt yeExtG
  rw [hfun, integral_add hI1 hI2, integral_finsetSum _ fun c _ =>
    yc_phase_integrable ε lam (yc_wf_integrable (ycIdx k T) (ycQ k T) (yc_Q_measurableSet k T) c hf1)]

end GwExponent.Algebra
