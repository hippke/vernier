-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ6.Garble

/-!
# Q6 (a): the best population power is non-increasing in the depth `D`

The garbling `garb` (one cell, `Garble.lean`) applied to every cell with independent noise maps
Q2's null law to itself and the population alternative at depth `D` to the one at depth `D' ≥ D`.
A test `ψ` at depth `D'` composed with this randomisation (`garbTest`: integrate the noise out) is
a test at depth `D` with the same size and the same power (`garble_experiment`). Hence the best
power at size `α` is non-increasing in `D` (`bestPower_antitone`), and Q2's certified
impossibility at `D = 145.43` extends to every `D' ≥ 145.43` (`q2_D90_lt`).
-/

open MeasureTheory ProbabilityTheory Real Finset TauCeti
open scoped ENNReal

noncomputable section

namespace GwQ6

variable {n : ℕ}

/-! ## Product lifting -/

/-- Coordinatewise garbling of the `n` cells. -/
def garbVec (a b : ℝ) (ω : Fin n → ℝ × (Fin 4 → ℝ)) : Fin n → ℝ := fun i => garb a b (ω i)

lemma measurable_garbVec (a b : ℝ) : Measurable (garbVec (n := n) a b) := by
  unfold garbVec
  exact measurable_pi_iff.mpr fun i => (measurable_garb a b).comp (measurable_pi_apply i)

/-- Garbling every cell of a product law gives the product of the garbled laws. -/
lemma pi_garb (a b : ℝ) (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi fun i => (μ i).prod eta4).map (garbVec a b) =
      Measure.pi fun i => ((μ i).prod eta4).map (garb a b) := by
  unfold garbVec
  exact Measure.pi_map_pi (f := fun _ => garb a b) (fun _ => (measurable_garb a b).aemeasurable)

/-- The randomised test: draw the noise `v`, garble, apply `ψ`; `garbTest` integrates `v` out. -/
def garbTest (a b : ℝ) (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ v, ψ (garbVec a b (fun i => (x i, v i))) ∂(Measure.pi fun _ : Fin n => eta4)

lemma measurable_pair :
    Measurable fun p : (Fin n → ℝ) × (Fin n → Fin 4 → ℝ) => fun i => (p.1 i, p.2 i) :=
  measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

lemma garbTest_isTest (a b : ℝ) {ψ : (Fin n → ℝ) → ℝ} (hψ : IsStatisticalTest ψ) :
    IsStatisticalTest (garbTest a b ψ) := by
  have hF : Measurable fun p : (Fin n → ℝ) × (Fin n → Fin 4 → ℝ) =>
      ψ (garbVec a b (fun i => (p.1 i, p.2 i))) :=
    hψ.measurable.comp ((measurable_garbVec a b).comp measurable_pair)
  refine IsStatisticalTest.mk ?_ fun x => ?_
  · exact (hF.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin n => eta4)).measurable
  · have hx : IsStatisticalTest fun v : Fin n → Fin 4 → ℝ => ψ (garbVec a b (fun i => (x i, v i))) :=
      IsStatisticalTest.mk (hψ.measurable.comp ((measurable_garbVec a b).comp
        (measurable_pi_iff.mpr fun i => measurable_const.prodMk (measurable_pi_apply i))))
        fun v => hψ.mem_Icc _
    exact hx.integral_mem_Icc _

/-- **Test transfer.** For any product law `⊗ μ_i`, the randomised test has the same expectation
under `⊗ μ_i` as `ψ` under the product of the garbled laws. -/
lemma integral_garbTest (a b : ℝ) {ψ : (Fin n → ℝ) → ℝ} (hψ : IsStatisticalTest ψ)
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ∫ x, garbTest a b ψ x ∂(Measure.pi μ) =
      ∫ y, ψ y ∂(Measure.pi fun i => ((μ i).prod eta4).map (garb a b)) := by
  set g : (Fin n → ℝ) × (Fin n → Fin 4 → ℝ) → ℝ :=
    fun p => ψ (garbVec a b (fun i => (p.1 i, p.2 i))) with hg
  have hgm : Measurable g := hψ.measurable.comp ((measurable_garbVec a b).comp measurable_pair)
  have hgi : Integrable g ((Measure.pi μ).prod (Measure.pi fun _ : Fin n => eta4)) :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun p => hψ.abs_le_one _)
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ (Fin 4 → ℝ) (Fin n) μ (fun _ => eta4)
  calc ∫ x, garbTest a b ψ x ∂(Measure.pi μ)
      = ∫ p, g p ∂((Measure.pi μ).prod (Measure.pi fun _ : Fin n => eta4)) :=
        (integral_prod g hgi).symm
    _ = ∫ ω, g (MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin 4 → ℝ) (Fin n) ω)
          ∂(Measure.pi fun i => (μ i).prod eta4) := (hmp.integral_comp' g).symm
    _ = ∫ ω, ψ (garbVec a b ω) ∂(Measure.pi fun i => (μ i).prod eta4) := rfl
    _ = ∫ y, ψ y ∂((Measure.pi fun i => (μ i).prod eta4).map (garbVec a b)) :=
        (integral_map (measurable_garbVec a b).aemeasurable
          hψ.measurable.aestronglyMeasurable).symm
    _ = _ := by rw [pi_garb]

/-! ## The experiment of Q2 -/

instance Qpop_isProb (D : ℝ) : IsProbabilityMeasure (Qpop D) :=
  ⟨by rw [Qpop, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    GwQ1.lamPop_lintegral]⟩

lemma update_isProb (u : Fin n) (D : ℝ) (i : Fin n) :
    IsProbabilityMeasure (Function.update (fun _ : Fin n => GwQ2.chi4) u (Qpop D) i) := by
  rcases eq_or_ne i u with rfl | h
  · rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

instance plantedLaw_isProb (u : Fin n) (D : ℝ) :
    IsProbabilityMeasure (GwQ2.plantedLaw n GwQ2.chi4 (Qpop D) u) := by
  haveI := update_isProb u D
  unfold GwQ2.plantedLaw; infer_instance

lemma altLaw_isProb (hn : 0 < n) (D : ℝ) :
    IsProbabilityMeasure (GwQ2.altLaw n GwQ2.chi4 (Qpop D)) := by
  constructor
  rw [GwQ2.altLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

/-- The parameters of the garbling from depth `D` to depth `D' > D`. -/
lemma garb_params {D D' : ℝ} (hD : 0 < D) (hDD : D < D') :
    (D / D') ^ 2 + (√(1 - (D / D') ^ 2)) ^ 2 = 1 ∧ √(1 - (D / D') ^ 2) ≠ 0 := by
  have hD' : 0 < D' := hD.trans hDD
  have ha0 : 0 < D / D' := div_pos hD hD'
  have ha1 : D / D' < 1 := (div_lt_one hD').2 hDD
  have h1a : 0 < 1 - (D / D') ^ 2 := by nlinarith
  exact ⟨by rw [Real.sq_sqrt h1a.le]; ring, (Real.sqrt_pos.2 h1a).ne'⟩

/-- **Garbling of the Q2 experiment.** For `0 < D ≤ D'` and every test `ψ` there is a test `ψ'`
with the same size under the null law and the same population power at depth `D` as `ψ` has at
depth `D'`. -/
theorem garble_experiment {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D') {ψ : (Fin n → ℝ) → ℝ}
    (hψ : IsStatisticalTest ψ) :
    ∃ ψ' : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ' ∧
      ∫ x, ψ' x ∂GwQ2.nullLaw n GwQ2.chi4 = ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ∧
      ∫ x, ψ' x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D) =
        ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D') := by
  rcases eq_or_lt_of_le hDD with h | hlt
  · exact ⟨ψ, hψ, rfl, by rw [h]⟩
  obtain ⟨hab, hb⟩ := garb_params hD hlt
  refine ⟨garbTest (D / D') √(1 - (D / D') ^ 2) ψ, garbTest_isTest _ _ hψ, ?_, ?_⟩
  · unfold GwQ2.nullLaw
    rw [integral_garbTest _ _ hψ (fun _ => GwQ2.chi4)]
    simp_rw [garb_chi4 _ _ hab hb]
  · unfold GwQ2.altLaw
    rw [integral_smul_measure, integral_smul_measure,
      integral_finsetSum_measure fun u _ => (garbTest_isTest _ _ hψ).integrable _,
      integral_finsetSum_measure fun u _ => hψ.integrable _]
    have hterm : ∀ u : Fin n,
        ∫ x, garbTest (D / D') √(1 - (D / D') ^ 2) ψ x ∂GwQ2.plantedLaw n GwQ2.chi4 (Qpop D) u =
          ∫ x, ψ x ∂GwQ2.plantedLaw n GwQ2.chi4 (Qpop D') u := by
      intro u
      haveI := update_isProb u D
      have hfun : (fun i => ((Function.update (fun _ : Fin n => GwQ2.chi4) u (Qpop D) i).prod
          eta4).map (garb (D / D') √(1 - (D / D') ^ 2))) =
          Function.update (fun _ : Fin n => GwQ2.chi4) u (Qpop D') := by
        funext i
        rcases eq_or_ne i u with rfl | h
        · rw [Function.update_self, Function.update_self, garb_pop hD hlt]
        · rw [Function.update_of_ne h, Function.update_of_ne h, garb_chi4 _ _ hab hb]
      unfold GwQ2.plantedLaw
      rw [integral_garbTest _ _ hψ, hfun]
    simp_rw [hterm]

/-! ## Best power -/

/-- Best population power at size `α` in Q2's model at depth `D` (`n` cells): the supremum of
`∫ ψ dP₁(D)` over tests `ψ` with `∫ ψ dP₀ ≤ α`. -/
def bestPower (n : ℕ) (D α : ℝ) : ℝ :=
  sSup {β | ∃ ψ : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ ∧
    ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α ∧ ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D) = β}

lemma bestPower_bdd (hn : 0 < n) (D α : ℝ) :
    BddAbove {β | ∃ ψ : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ ∧
      ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α ∧
        ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D) = β} := by
  haveI := altLaw_isProb hn D
  refine ⟨1, ?_⟩
  rintro β ⟨ψ, hψ, -, rfl⟩
  exact (hψ.integral_mem_Icc _).2

/-- **Monotonicity in the depth.** For `0 < D ≤ D'` and `α ≥ 0`, the best population power at
depth `D'` is at most the best population power at depth `D`. -/
theorem bestPower_antitone (hn : 0 < n) {D D' α : ℝ} (hD : 0 < D) (hDD : D ≤ D') (hα : 0 ≤ α) :
    bestPower n D' α ≤ bestPower n D α := by
  apply csSup_le
  · refine ⟨_, fun _ => 0, IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩, ?_, rfl⟩
    simpa using hα
  · rintro β ⟨ψ, hψ, hsize, rfl⟩
    obtain ⟨ψ', hψ', hs, hp⟩ := garble_experiment (n := n) hD hDD hψ
    exact le_csSup (bestPower_bdd hn D α) ⟨ψ', hψ', hs ▸ hsize, hp⟩

/-- Every test of size `≤ α` has power at most the best power. -/
lemma power_le_bestPower (hn : 0 < n) {D α : ℝ} {ψ : (Fin n → ℝ) → ℝ} (hψ : IsStatisticalTest ψ)
    (hsize : ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α) :
    ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D) ≤ bestPower n D α :=
  le_csSup (bestPower_bdd hn D α) ⟨ψ, hψ, hsize, rfl⟩

/-- If every test of size `≤ α` has power `≤ β` at depth `D`, the same holds at every `D' ≥ D`. -/
theorem power_bound_mono {D D' α β : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    (h : ∀ ψ : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ → ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
      ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D) ≤ β) :
    ∀ ψ : (Fin n → ℝ) → ℝ, IsStatisticalTest ψ → ∫ x, ψ x ∂GwQ2.nullLaw n GwQ2.chi4 ≤ α →
      ∫ x, ψ x ∂GwQ2.altLaw n GwQ2.chi4 (Qpop D') ≤ β := by
  intro ψ hψ hsize
  obtain ⟨ψ', hψ', hs, hp⟩ := garble_experiment (n := n) hD hDD hψ
  rw [← hp]
  exact h ψ' hψ' (hs ▸ hsize)

end GwQ6
