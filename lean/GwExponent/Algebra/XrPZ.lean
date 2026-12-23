-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Paley-Zygmund through exponential moments (package `XrPZ`)

Source: design of part Xr, replacing Fact PZ of G1RC.md sect. 1 (fourth moments) and the Berry-Esseen step (Fact BE):
only closed-form exponential moments are used. Generic probability space.

* `xr_pz_mgf`: for a probability measure `Q`, measurable `W`, `λ ≥ 0` with `e^{λW}`, `e^{2λW}` integrable and
  `E e^{λW} ≥ 1`: `(E e^{λW} - 1)² / E e^{2λW} ≤ Q(0 ≤ W)`.
* `xr_window_mgf`: under the same hypotheses, for every `h`:
  `(E e^{λW} - 1)² / E e^{2λW} - e^{-λh} E e^{λW} ≤ Q(0 ≤ W ≤ h)`.

Proof plan.
* `E e^{λW} = E[e^{λW}; W < 0] + E[e^{λW}; 0 ≤ W] ≤ Q(W < 0) + E[e^{λW} 1_{0 ≤ W}] ≤ 1 + E[e^{λW} 1_{0≤W}]`
  (`integral_add_compl`/`integral_indicator`, `setIntegral_mono_on` with `e^{λW} ≤ 1` on `W < 0`, `λ ≥ 0`;
  `measureReal_le_one`/`prob_le_one`).
* Cauchy-Schwarz: `E[e^{λW} 1_{0≤W}] ≤ √(E e^{2λW}) √(Q(0 ≤ W))` (`integral_mul_le_Lp_mul_Lq_of_nonneg` with `p = q = 2`,
  `(e^{λW})² = e^{2λW}`, `1_A² = 1_A`), so `E e^{λW} - 1 ≤ √(E e^{2λW} Q(0≤W))`; square (`pow_le_pow_left`, both sides
  `≥ 0`), divide (`div_le_iff₀`, `E e^{2λW} > 0` by `integral_exp_pos`).
* Window: `Q(0 ≤ W ≤ h) ≥ Q(0 ≤ W) - Q(h < W)` (`measure_diff_le_iff_le_add`/`measure_union_le`), and
  `Q(h < W) ≤ Q(h ≤ W) ≤ e^{-λh} E e^{λW}` (`ProbabilityTheory.measure_ge_le_exp_mul_mgf`, `mgf` unfolds to the integral).
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

theorem xr_pz_mgf {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → ℝ) (hW : Measurable W) {lam : ℝ} (hlam : 0 ≤ lam)
    (hi1 : Integrable (fun ω => Real.exp (lam * W ω)) Q)
    (hi2 : Integrable (fun ω => Real.exp (2 * lam * W ω)) Q)
    (h1 : 1 ≤ ∫ ω, Real.exp (lam * W ω) ∂Q) :
    (∫ ω, Real.exp (lam * W ω) ∂Q - 1) ^ 2 / ∫ ω, Real.exp (2 * lam * W ω) ∂Q ≤
      (Q {ω | 0 ≤ W ω}).toReal := by
  set A : Set Ω := {ω | 0 ≤ W ω} with hAdef
  have hA : MeasurableSet A := measurableSet_le measurable_const hW
  set X : Ω → ℝ := fun ω => Real.exp (lam * W ω) with hX
  have hXsq : ∀ ω, X ω ^ 2 = Real.exp (2 * lam * W ω) := by
    intro ω
    simp only [hX]
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hi2' : Integrable (fun ω => X ω ^ 2) Q := by
    simpa only [hXsq] using hi2
  have hXpos : ∀ ω, 0 < X ω := fun ω => Real.exp_pos _
  set a := ∫ ω, X ω ∂Q with ha
  set b := ∫ ω, Real.exp (2 * lam * W ω) ∂Q with hb
  have hbpos : 0 < b := integral_exp_pos hi2
  set q := (Q A).toReal with hq
  -- the part of the mean on `W < 0`
  have hZ : ∫ ω, Aᶜ.indicator X ω ∂Q ≤ 1 := by
    have h1' : ∫ ω, Aᶜ.indicator X ω ∂Q ≤ ∫ ω, Aᶜ.indicator (fun _ => (1 : ℝ)) ω ∂Q := by
      refine integral_mono (hi1.indicator hA.compl) ((integrable_const (1 : ℝ)).indicator hA.compl) ?_
      intro ω
      by_cases hω : ω ∈ Aᶜ
      · simp only [Set.indicator_of_mem hω]
        have : W ω < 0 := by simpa [hAdef] using hω
        simp only [hX]
        rw [Real.exp_le_one_iff]
        nlinarith
      · simp [Set.indicator_of_notMem hω]
    refine h1'.trans ?_
    rw [integral_indicator_const _ hA.compl]
    simp only [smul_eq_mul, mul_one]
    exact measureReal_le_one
  have hsplit : a = ∫ ω, A.indicator X ω ∂Q + ∫ ω, Aᶜ.indicator X ω ∂Q := by
    rw [← integral_add (hi1.indicator hA) (hi1.indicator hA.compl)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have := congrFun (Set.indicator_self_add_compl A X) ω
    simp_all
  set I := ∫ ω, A.indicator X ω ∂Q with hI
  have hI1 : a - 1 ≤ I := by linarith
  -- Cauchy-Schwarz through a nonnegative quadratic
  set B := ∫ ω, A.indicator (fun ω => X ω ^ 2) ω ∂Q with hB
  have hBb : B ≤ b := by
    rw [hb]
    refine integral_mono (hi2'.indicator hA) hi2 ?_
    intro ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hXsq]
    · simp [Set.indicator_of_notMem hω, (Real.exp_pos _).le]
  have hquad : ∀ u : ℝ, 0 ≤ B * (u * u) + (-2 * I) * u + q := by
    intro u
    have hnn : 0 ≤ ∫ ω, A.indicator (fun ω => (u * X ω - 1) ^ 2) ω ∂Q :=
      integral_nonneg fun ω => by
        by_cases hω : ω ∈ A
        · simp [Set.indicator_of_mem hω, sq_nonneg]
        · simp [Set.indicator_of_notMem hω]
    have hexp : (fun ω => A.indicator (fun ω => (u * X ω - 1) ^ 2) ω) =
        fun ω => u ^ 2 * A.indicator (fun ω => X ω ^ 2) ω
          - 2 * u * A.indicator X ω + A.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω]; ring
      · simp [Set.indicator_of_notMem hω]
    rw [hexp] at hnn
    have e1 := (hi2'.indicator hA).const_mul (u ^ 2)
    have e2 := (hi1.indicator hA).const_mul (2 * u)
    have e12 : Integrable (fun ω => u ^ 2 * A.indicator (fun ω => X ω ^ 2) ω
        - 2 * u * A.indicator X ω) Q := e1.sub e2
    have e3 : Integrable (A.indicator (fun _ => (1 : ℝ))) Q := (integrable_const (1 : ℝ)).indicator hA
    rw [integral_add e12 e3, integral_sub e1 e2,
      integral_const_mul, integral_const_mul, integral_indicator_const _ hA] at hnn
    simp only [smul_eq_mul, mul_one] at hnn
    change 0 ≤ u ^ 2 * B - 2 * u * I + q at hnn
    nlinarith
  have hdisc := discrim_le_zero hquad
  simp only [discrim] at hdisc
  have hI2 : I ^ 2 ≤ B * q := by nlinarith
  have hBq : B * q ≤ b * q := mul_le_mul_of_nonneg_right hBb ENNReal.toReal_nonneg
  have ha1 : 0 ≤ a - 1 := by linarith
  have hsq : (a - 1) ^ 2 ≤ I ^ 2 := by
    exact pow_le_pow_left₀ ha1 hI1 2
  rw [div_le_iff₀ hbpos]
  nlinarith

theorem xr_window_mgf {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (W : Ω → ℝ) (hW : Measurable W) {lam : ℝ} (hlam : 0 ≤ lam)
    (hi1 : Integrable (fun ω => Real.exp (lam * W ω)) Q)
    (hi2 : Integrable (fun ω => Real.exp (2 * lam * W ω)) Q)
    (h1 : 1 ≤ ∫ ω, Real.exp (lam * W ω) ∂Q) (h : ℝ) :
    (∫ ω, Real.exp (lam * W ω) ∂Q - 1) ^ 2 / ∫ ω, Real.exp (2 * lam * W ω) ∂Q -
        Real.exp (-(lam * h)) * ∫ ω, Real.exp (lam * W ω) ∂Q ≤
      (Q {ω | 0 ≤ W ω ∧ W ω ≤ h}).toReal := by
  have hpz := xr_pz_mgf Q W hW hlam hi1 hi2 h1
  have hmgf := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := Q) (X := W) h hlam hi1
  have hsub : {ω | 0 ≤ W ω} ⊆ {ω | 0 ≤ W ω ∧ W ω ≤ h} ∪ {ω | h ≤ W ω} := by
    intro ω hω
    by_cases hh : W ω ≤ h
    · exact Or.inl ⟨hω, hh⟩
    · exact Or.inr (le_of_not_ge hh |> fun x => (not_le.mp hh).le)
  have hmono : Q.real {ω | 0 ≤ W ω} ≤ Q.real ({ω | 0 ≤ W ω ∧ W ω ≤ h} ∪ {ω | h ≤ W ω}) :=
    measureReal_mono hsub
  have hun := measureReal_union_le (μ := Q) {ω | 0 ≤ W ω ∧ W ω ≤ h} {ω | h ≤ W ω}
  have hm : Real.exp (-lam * h) * mgf W Q lam =
      Real.exp (-(lam * h)) * ∫ ω, Real.exp (lam * W ω) ∂Q := by
    rw [neg_mul]; rfl
  rw [hm] at hmgf
  have : Q.real {ω | 0 ≤ W ω} = (Q {ω | 0 ≤ W ω}).toReal := rfl
  have h2 : Q.real {ω | 0 ≤ W ω ∧ W ω ≤ h} = (Q {ω | 0 ≤ W ω ∧ W ω ≤ h}).toReal := rfl
  linarith

end GwExponent.Algebra
