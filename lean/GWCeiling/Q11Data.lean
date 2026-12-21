-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q10Approx
import GwQ7.Martingale

/-!
# Q11 (1): Theorem P from the full data vector, with design ignorability proved

Q10 proved Theorem P on the canonical space of read values (`μn C`), with the transcript
likelihood ratio `f` and the domination `g ≤ f` (design ignorability) as hypotheses. Here both are
removed: the algorithm is Q7's `GwQ7.Design T C` acting on the full data vector
`x : T → ℝ`, `x_t ~ N(s_t, 1)` independent (`GwQ7.dataLaw s`), and the alternative is the
template/amplitude mixture of signals `s = ⟨U θ ·, m⟩`, `θ ~ wt`, `m ~ π`.

* `GwQ7.Design.tr_hasDensity` (Q7, design ignorability) + `GwQ7.Design.lik_signal` (M1):
 the transcript law under the signal of amplitude `m` has density `exp(⟨m, X_θ⟩ - |m|²/2)`
 with respect to `N(0, I_C)`; averaging over `π` and `θ` gives the transcript likelihood
 ratio `fmix`, and `g ≤ fmix` holds whenever `h ≤ Lπ := ∫ exp(⟨m, ·⟩ - |m|²/2) dπ(m)`.
* `theoremP_data`: for every adaptive design, the `(wt, π)`-averaged power of every level-`α`
 transcript test is at most `(1 - E h) + α E h + varCoeff α √(c E|∇h|²)`.
* `theoremP_data_approx`: the same for non-smooth `h` through admissible C¹ approximations.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace GWCeiling.Q11

open GWCeiling.Q10

variable {Θ T : Type*} [Fintype Θ] [Fintype T] [DecidableEq T] [MeasurableSpace T]
  [DiscreteMeasurableSpace T] {C d : ℕ}

/-- Mixture likelihood ratio of the amplitude prior `π` against `N(0, I_d)`. -/
def Lmix (π : Measure (Fin d → ℝ)) (y : Fin d → ℝ) : ℝ := ∫ m, GwQ7.oracleLik m y ∂π

/-- The positions of Q7's design as a Q10 canonical design. -/
def canon (dd : GwQ7.Design T C) : (Fin C → ℝ) → Fin C → T := fun ω k => dd.pos k ω

/-- Template/amplitude averaged power of the transcript test `φ`. -/
def mixPower (dd : GwQ7.Design T C) (wt : Θ → ℝ) (U : Θ → T → Fin d → ℝ)
    (π : Measure (Fin d → ℝ)) (φ : (Fin C → ℝ) → ℝ) : ℝ :=
  ∑ θ, wt θ * ∫ m, (∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (U θ) m)) ∂π

/-- Transcript likelihood ratio of the mixture alternative. -/
def fmix (dd : GwQ7.Design T C) (wt : Θ → ℝ) (U : Θ → T → Fin d → ℝ)
    (π : Measure (Fin d → ℝ)) (z : Fin C → ℝ) : ℝ :=
  ∑ θ, wt θ * ∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π

section Bridge

variable (dd : GwQ7.Design T C)

lemma canon_adapted : Adapted (canon dd) := fun k ω ω' h => dd.predictable k ω ω' h

lemma canon_meas (k : Fin C) : Measurable fun ω => canon dd ω k :=
  measurable_to_countable' fun t => dd.meas k t

lemma canon_inj (ω : Fin C → ℝ) : Function.Injective (canon dd ω) := dd.distinct ω

lemma tr_canon (U : Θ → T → Fin d → ℝ) (θ : Θ) (ω : Fin C → ℝ) :
    Q10.tr U (canon dd) θ ω = dd.stat (U θ) ω := by
  funext i
  simp only [Q10.tr, canon, GwQ7.Design.stat]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma gaussC_eq : GwQ7.gaussC C = μn C := rfl

lemma oracleLik_le (m y : Fin d → ℝ) :
    GwQ7.oracleLik m y ≤ Real.exp (∑ i, y i ^ 2 / 2) := by
  unfold GwQ7.oracleLik
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ => ?_)
  nlinarith [sq_nonneg (m i - y i)]

lemma oracleLik_nonneg (m y : Fin d → ℝ) : 0 ≤ GwQ7.oracleLik m y := (Real.exp_pos _).le

lemma measurable_oracleLik_comp {α : Type*} [MeasurableSpace α] {f g : α → (Fin d → ℝ)}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => GwQ7.oracleLik (f a) (g a) := by
  unfold GwQ7.oracleLik
  refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
  exact (((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)).sub
    ((((measurable_pi_apply i).comp hf).pow_const 2).div_const 2)

lemma integrable_oracleLik (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π] (y : Fin d → ℝ) :
    Integrable (fun m => GwQ7.oracleLik m y) π := by
  refine Integrable.of_bound (C := Real.exp (∑ i, y i ^ 2 / 2))
    ((measurable_oracleLik_comp measurable_id measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (oracleLik_nonneg m y)]
  exact oracleLik_le m y

/-- The transcript likelihood of a signal integrates to one (lintegral form). -/
lemma lintegral_lik (s : T → ℝ) :
    ∫⁻ z, ENNReal.ofReal (dd.lik s z) ∂GwQ7.gaussC C = 1 := by
  have h := dd.lintegral_tr_gauss s (fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ, one_mul] at h
  exact h.symm

lemma integrable_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  exact hfin.lt_top

variable {dd}

/-- `z ↦ exp(⟨m, X_θ(z)⟩ - |m|²/2)` is the transcript density of the signal `⟨U θ ·, m⟩`. -/
lemma lik_stat_props {w : T → Fin d → ℝ} (hframe : dd.IsFrame w) (m : Fin d → ℝ) :
    Integrable (fun z => GwQ7.oracleLik m (dd.stat w z)) (μn C) ∧
      ∫ z, GwQ7.oracleLik m (dd.stat w z) ∂(μn C) = 1 := by
  have hmeas : Measurable fun z => GwQ7.oracleLik m (dd.stat w z) :=
    (GwQ7.measurable_oracleLik m).comp (dd.measurable_stat w)
  have hl : ∫⁻ z, ENNReal.ofReal (GwQ7.oracleLik m (dd.stat w z)) ∂(μn C) = 1 := by
    rw [← gaussC_eq, ← lintegral_lik dd (GwQ7.signal w m)]
    simp_rw [GwQ7.Design.lik_signal hframe m]
  have h0 : ∀ z, 0 ≤ GwQ7.oracleLik m (dd.stat w z) := fun z => (Real.exp_pos _).le
  refine ⟨integrable_of_lintegral_ofReal hmeas h0 (by rw [hl]; exact ENNReal.one_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hmeas.aestronglyMeasurable, hl]
  simp

/-- Power of a transcript test under a signal, written on the canonical space. -/
lemma power_eq {w : T → Fin d → ℝ} (hframe : dd.IsFrame w) (m : Fin d → ℝ)
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal w m) =
      ∫ z, φ z * GwQ7.oracleLik m (dd.stat w z) ∂(μn C) := by
  have hmeas : Measurable fun z => φ z * GwQ7.oracleLik m (dd.stat w z) :=
    hφ.measurable.mul ((GwQ7.measurable_oracleLik m).comp (dd.measurable_stat w))
  have h0 : ∀ z, 0 ≤ φ z * GwQ7.oracleLik m (dd.stat w z) :=
    fun z => mul_nonneg (hφ.nonneg z) (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hφ.nonneg _)
      (hφ.measurable.comp dd.measurable_tr).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hmeas.aestronglyMeasurable]
  congr 1
  rw [dd.lintegral_tr_gauss (GwQ7.signal w m) (fun z => ENNReal.ofReal (φ z))
    hφ.measurable.ennreal_ofReal, ← gaussC_eq]
  refine lintegral_congr fun z => ?_
  rw [GwQ7.Design.lik_signal hframe m, ← ENNReal.ofReal_mul (oracleLik_nonneg _ _), mul_comm]

/-- Size of a transcript test under H0 is its integral against `N(0, I_C)`. -/
lemma size_eq {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) = ∫ z, φ z ∂(μn C) := by
  rw [← integral_map dd.measurable_tr.aemeasurable hφ.measurable.aestronglyMeasurable,
    dd.map_tr_null, gaussC_eq]

variable {U : Θ → T → Fin d → ℝ} {π : Measure (Fin d → ℝ)} [IsProbabilityMeasure π]

lemma integrable_prod_lik (hframe : ∀ θ, dd.IsFrame (U θ)) (θ : Θ) (ψ : (Fin C → ℝ) → ℝ)
    (hψm : Measurable ψ) (hψ : ∀ z, |ψ z| ≤ 1) :
    Integrable (fun p : (Fin d → ℝ) × (Fin C → ℝ) =>
      ψ p.2 * GwQ7.oracleLik p.1 (dd.stat (U θ) p.2)) (π.prod (μn C)) := by
  have hmL : Measurable fun p : (Fin d → ℝ) × (Fin C → ℝ) =>
      GwQ7.oracleLik p.1 (dd.stat (U θ) p.2) :=
    measurable_oracleLik_comp measurable_fst ((dd.measurable_stat (U θ)).comp measurable_snd)
  have hL : Integrable (fun p : (Fin d → ℝ) × (Fin C → ℝ) =>
      GwQ7.oracleLik p.1 (dd.stat (U θ) p.2)) (π.prod (μn C)) := by
    rw [integrable_prod_iff hmL.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun m => (lik_stat_props (hframe θ) m).1, ?_⟩
    have : (fun m => ∫ z, ‖GwQ7.oracleLik m (dd.stat (U θ) z)‖ ∂(μn C)) = fun _ => 1 := by
      funext m
      have hn : ∀ z, ‖GwQ7.oracleLik m (dd.stat (U θ) z)‖ = GwQ7.oracleLik m (dd.stat (U θ) z) :=
        fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (oracleLik_nonneg _ _)]
      simp_rw [hn]
      exact (lik_stat_props (hframe θ) m).2
    rw [this]
    exact integrable_const _
  refine hL.mono' ((hψm.comp measurable_snd).mul hmL).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oracleLik_nonneg _ _)]
  exact mul_le_of_le_one_left (oracleLik_nonneg _ _) (hψ p.2)

lemma fmix_meas (hframe : ∀ θ, dd.IsFrame (U θ)) (wt : Θ → ℝ) : Measurable (fmix dd wt U π) := by
  unfold fmix
  refine Finset.measurable_sum _ fun θ _ => Measurable.const_mul ?_ _
  have hmL : StronglyMeasurable (Function.uncurry fun (z : Fin C → ℝ) (m : Fin d → ℝ) =>
      GwQ7.oracleLik m (dd.stat (U θ) z)) :=
    (measurable_oracleLik_comp measurable_snd
      ((dd.measurable_stat (U θ)).comp measurable_fst)).stronglyMeasurable
  exact (hmL.integral_prod_right (ν := π)).measurable

/-- Fubini: averaged power equals the integral of `φ` against the mixture likelihood ratio. -/
lemma mix_swap (hframe : ∀ θ, dd.IsFrame (U θ)) (θ : Θ) (ψ : (Fin C → ℝ) → ℝ)
    (hψm : Measurable ψ) (hψ : ∀ z, |ψ z| ≤ 1) :
    ∫ m, (∫ z, ψ z * GwQ7.oracleLik m (dd.stat (U θ) z) ∂(μn C)) ∂π =
      ∫ z, ψ z * ∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π ∂(μn C) := by
  rw [integral_integral_swap (integrable_prod_lik hframe θ ψ hψm hψ)]
  simp_rw [integral_const_mul]

lemma fmix_props (hframe : ∀ θ, dd.IsFrame (U θ)) {wt : Θ → ℝ} (hw : ∀ θ, 0 ≤ wt θ)
    (hw1 : ∑ θ, wt θ = 1) :
    (∀ z, 0 ≤ fmix dd wt U π z) ∧ Integrable (fmix dd wt U π) (μn C) ∧
      ∫ z, fmix dd wt U π z ∂(μn C) = 1 := by
  have hint : ∀ θ, Integrable (fun z => ∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π) (μn C) := by
    intro θ
    have h := (integrable_prod_lik (π := π) hframe θ (fun _ => 1) measurable_const
      (fun _ => by simp)).integral_prod_right
    simpa using h
  have hval : ∀ θ, ∫ z, (∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π) ∂(μn C) = 1 := by
    intro θ
    have h := mix_swap (π := π) hframe θ (fun _ => 1) measurable_const (fun _ => by simp)
    simp only [one_mul] at h
    rw [← h]
    simp_rw [fun m => (lik_stat_props (hframe θ) m).2]
    simp
  refine ⟨fun z => Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ)
      (integral_nonneg fun m => oracleLik_nonneg _ _), ?_, ?_⟩
  · exact integrable_finsetSum _ fun θ _ => (hint θ).const_mul _
  · unfold fmix
    rw [integral_finsetSum _ fun θ _ => (hint θ).const_mul _]
    simp_rw [integral_const_mul, hval, mul_one]
    exact hw1

lemma mixPower_eq (hframe : ∀ θ, dd.IsFrame (U θ)) {wt : Θ → ℝ} (hw : ∀ θ, 0 ≤ wt θ)
    (hw1 : ∑ θ, wt θ = 1) {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ) :
    mixPower dd wt U π φ =
      ∫ x, φ x ∂((μn C).withDensity fun x => ENNReal.ofReal (fmix dd wt U π x)) := by
  obtain ⟨h0, hint, -⟩ := fmix_props (π := π) hframe hw hw1
  have hφ1 : ∀ z, |φ z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (hφ.nonneg z)]; exact hφ.le_one z
  rw [integral_withDensity_eq_integral_toReal_smul (fmix_meas hframe wt).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h0' : ∀ x, (ENNReal.ofReal (fmix dd wt U π x)).toReal = fmix dd wt U π x :=
    fun x => ENNReal.toReal_ofReal (h0 x)
  simp_rw [h0', smul_eq_mul]
  have hint' : ∀ θ, Integrable (fun z => φ z * ∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π)
      (μn C) := by
    intro θ
    have h := (integrable_prod_lik (π := π) hframe θ φ hφ.measurable hφ1).integral_prod_right
    simpa [integral_const_mul] using h
  have key : ∀ θ, ∫ m, (∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (GwQ7.signal (U θ) m)) ∂π =
      ∫ z, φ z * ∫ m, GwQ7.oracleLik m (dd.stat (U θ) z) ∂π ∂(μn C) := by
    intro θ
    rw [← mix_swap hframe θ φ hφ.measurable hφ1]
    exact integral_congr_ae (ae_of_all _ fun m => power_eq (hframe θ) m hφ)
  have hR : ∀ x, fmix dd wt U π x * φ x =
      ∑ θ, wt θ * (φ x * ∫ m, GwQ7.oracleLik m (dd.stat (U θ) x) ∂π) := by
    intro x
    unfold fmix
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ => by ring
  unfold mixPower
  simp_rw [key, hR]
  rw [integral_finsetSum _ fun θ _ => (hint' θ).const_mul (wt θ)]
  exact Finset.sum_congr rfl fun θ _ => (integral_const_mul _ _).symm

end Bridge

section Main

variable {wt : Θ → ℝ} {U : Θ → T → Fin d → ℝ} {h : (Fin d → ℝ) → ℝ} {Bh Bd : ℝ}

/-- **Theorem P from the data (Theorem P with design ignorability, all in Lean).** Every adaptive
design `dd` reading `C` distinct samples of `x ~ ⊗ N(s_t, 1)`, every transcript test `φ` of
size `≤ α` under pure noise: the power averaged over templates `θ ~ wt` and amplitudes
`m ~ π` (signal `s = ⟨U θ ·, m⟩`) is at most `(1 - E h) + α E h + varCoeff α √(c E|∇h(ζ)|²)`,
for every C¹ bounded `0 ≤ h ≤ Lmix π`. Model: M1 (`hframe`), M2 (`hF`). -/
theorem theoremP_data (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    (hR : Reg h Bh Bd) (hh0 : ∀ x, 0 ≤ h x) (hcap : ∀ y, h y ≤ Lmix π y)
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα : 0 ≤ α) (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α) :
    mixPower dd wt U π φ ≤
      (1 - ∫ z, h z ∂(μn d)) + α * (∫ z, h z ∂(μn d)) +
        varCoeff α * Real.sqrt (c * ∫ z, ∑ i, grad h z i ^ 2 ∂(μn d)) := by
  obtain ⟨h0, hint, hone⟩ := fmix_props (π := π) hframe hw hw1
  rw [mixPower_eq hframe hw hw1 hφ]
  rw [size_eq hφ] at hlevel
  refine theoremP_power hw hw1 hc hF (canon dd) (canon_adapted dd) (canon_meas dd)
    (canon_inj dd) (fun θ ω i j => hframe θ ω i j) hR hh0 (fmix_meas hframe wt) h0 hint hone
    (fun ω => ?_) hφ hα hlevel
  unfold gfun fmix
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hw θ)
  simp only [Pi.zero_apply, zero_add, tr_canon]
  exact hcap _

/-- Non-smooth `h` (capped LR, obstacle extension): through admissible C¹ approximations. -/
theorem theoremP_data_approx (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : T → ℝ, ∑ θ, wt θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (dd : GwQ7.Design T C) (hframe : ∀ θ, dd.IsFrame (U θ))
    (π : Measure (Fin d → ℝ)) [IsProbabilityMeasure π]
    {φ : (Fin C → ℝ) → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hlevel : ∫ x, φ (dd.tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α) {H0 E : ℝ}
    (happrox : ∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
      (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix π y) ∧
      H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) :
    mixPower dd wt U π φ ≤ (1 - H0) + α * H0 + varCoeff α * Real.sqrt (c * E) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨h', Bh', Bd', hR, hh0, hcap, hmean, hgrad⟩ := happrox δ hδ
  have hP := theoremP_data hw hw1 hc hF dd hframe π hR hh0 hcap hφ hα hlevel
  have hsq : Real.sqrt (c * ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d)) ≤ Real.sqrt (c * E) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgrad hc.le)
  have hv := mul_le_mul_of_nonneg_left hsq (varCoeff_nonneg α)
  have h1 : (1 - ∫ z, h' z ∂(μn d)) + α * ∫ z, h' z ∂(μn d) ≤ (1 - H0) + α * H0 + δ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hmean), mul_nonneg hα hδ.le]
  linarith

end Main

end GWCeiling.Q11
