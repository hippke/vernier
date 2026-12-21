-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q7: Theorem A. Every adaptive design is no better than the known-template oracle.

* `reduction_kernel`: any test `φ` on a standard Borel probability space can be replaced by a test
 `ψ` of a statistic `X` (the conditional expectation of `φ` given `X`, through the regular
 conditional distribution `condDistrib`) such that `E[k(X) φ] = E[k(X) ψ(X)]` for every
 measurable weight `k ≥ 0`.
* `adaptive_reduction`: for every adaptive design satisfying the frame condition (model M1) and
 every test `φ` of the transcript there is a test `ψ` on `ℝ^D` with the same size under
 `N(0, I_D)` and, for EVERY amplitude `m`, the same power under `N(m, I_D)`.
* `theoremA`: hence the prior-averaged power of every level-`α` adaptive algorithm is at most
 `oraclePower D α π`, the best prior-averaged power of a level-`α` test of `N(0, I_D)` against
 the `π`-mixture of `N(m, I_D)`. With `D = 4` and the isotropic prior on the sphere
 `|m|^2 = λ` this is `Q_4(λ)` (`theoremA_iso`).
-/
import GwQ7.Martingale

noncomputable section

namespace GwQ7

open MeasureTheory ProbabilityTheory Finset TauCeti
open scoped ENNReal

/-- Reduction of a test to a test of a statistic, via the regular conditional distribution. -/
theorem reduction_kernel {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {D : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → (Fin D → ℝ)) (hX : Measurable X)
    (φ : Ω → ℝ) (hφ : IsStatisticalTest φ) :
    ∃ ψ : (Fin D → ℝ) → ℝ, IsStatisticalTest ψ ∧
      ∀ k : (Fin D → ℝ) → ℝ≥0∞, Measurable k →
        ∫⁻ ω, k (X ω) * ENNReal.ofReal (φ ω) ∂P =
          ∫⁻ y, k y * ENNReal.ofReal (ψ y) ∂(P.map X) := by
  set κ := condDistrib id X P with hκ
  have hle : ∀ y, ∫⁻ ω, ENNReal.ofReal (φ ω) ∂κ y ≤ 1 := by
    intro y
    calc ∫⁻ ω, ENNReal.ofReal (φ ω) ∂κ y ≤ ∫⁻ _, 1 ∂κ y :=
          lintegral_mono fun ω => ENNReal.ofReal_le_one.mpr (hφ.2 ω).2
      _ = 1 := by simp
  have hfin : ∀ y, ∫⁻ ω, ENNReal.ofReal (φ ω) ∂κ y ≠ ∞ :=
    fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (hle y)
  refine ⟨fun y => (∫⁻ ω, ENNReal.ofReal (φ ω) ∂κ y).toReal, ⟨?_, fun y => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (Measurable.lintegral_kernel hφ.1.ennreal_ofReal).ennreal_toReal
  · exact ENNReal.toReal_nonneg
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hle y)
  · intro k hk
    have hmeas : Measurable fun p : (Fin D → ℝ) × Ω => k p.1 * ENNReal.ofReal (φ p.2) :=
      (hk.comp measurable_fst).mul (hφ.1.ennreal_ofReal.comp measurable_snd)
    calc ∫⁻ ω, k (X ω) * ENNReal.ofReal (φ ω) ∂P
        = ∫⁻ p, k p.1 * ENNReal.ofReal (φ p.2) ∂(P.map fun ω => (X ω, id ω)) :=
          (lintegral_map hmeas (hX.prodMk measurable_id)).symm
      _ = ∫⁻ p, k p.1 * ENNReal.ofReal (φ p.2) ∂((P.map X) ⊗ₘ κ) := by
          rw [hκ, compProd_map_condDistrib hX.aemeasurable aemeasurable_id]
      _ = ∫⁻ y, ∫⁻ ω, k y * ENNReal.ofReal (φ ω) ∂κ y ∂(P.map X) :=
          Measure.lintegral_compProd hmeas
      _ = ∫⁻ y, k y * ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (φ ω) ∂κ y).toReal) ∂(P.map X) := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul _ hφ.1.ennreal_ofReal, ENNReal.ofReal_toReal (hfin y)]

variable {T : Type*} [Fintype T] [DecidableEq T] {C D : ℕ}

/-- **Reduction to the known-template oracle.** For every adaptive design satisfying the frame
condition and every test `φ` of the transcript there is ONE test `ψ` of the oracle observation
`y ∈ ℝ^D` with the same size and, for every amplitude `m`, the same power. -/
theorem adaptive_reduction (d : Design T C) (w : T → Fin D → ℝ) (hframe : d.IsFrame w)
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ) :
    ∃ ψ : (Fin D → ℝ) → ℝ, IsStatisticalTest ψ ∧
      ∫ y, ψ y ∂gaussC D = ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ∧
      ∀ m : Fin D → ℝ, ∫ y, ψ y ∂gaussVec m = ∫ x, φ (d.tr x) ∂dataLaw (signal w m) := by
  obtain ⟨ψ, hψ, hkey⟩ := reduction_kernel (gaussC C) (d.stat w) (d.measurable_stat w) φ hφ
  rw [d.stat_law_null hframe] at hkey
  refine ⟨ψ, hψ, ?_, fun m => ?_⟩
  · have e1 : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) = ∫ z, φ z ∂gaussC C := by
      rw [← d.map_tr_null, integral_map d.measurable_tr.aemeasurable
        hφ.1.aestronglyMeasurable]
    rw [e1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hψ.2 y).1)
        hψ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (hφ.2 z).1)
        hφ.1.aestronglyMeasurable]
    have h := hkey (fun _ => 1) measurable_const
    simp only [one_mul] at h
    rw [h]
  · rw [← integral_map d.measurable_tr.aemeasurable hφ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (hψ.2 y).1)
        hψ.1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => (hφ.2 z).1)
        hφ.1.aestronglyMeasurable]
    congr 1
    rw [(gaussVec_hasDensity m).lintegral_eq, (d.tr_hasDensity (signal w m)).lintegral_eq,
      ← hkey (fun y => ENNReal.ofReal (oracleLik m y)) (measurable_oracleLik m).ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    rw [d.lik_signal hframe m z]

/-- The oracle bound: the best `π`-averaged power of a level-`α` test of `N(0, I_D)` against the
amplitude mixture `∫ N(m, I_D) dπ(m)`. -/
def oraclePower (D : ℕ) (α : ℝ) (π : Measure (Fin D → ℝ)) : ℝ :=
  sSup {β | ∃ ψ : (Fin D → ℝ) → ℝ, IsStatisticalTest ψ ∧ ∫ y, ψ y ∂gaussC D ≤ α ∧
    β = ∫ m, (∫ y, ψ y ∂gaussVec m) ∂π}

theorem oracle_bddAbove (D : ℕ) (α : ℝ) (π : Measure (Fin D → ℝ)) [IsProbabilityMeasure π] :
    BddAbove {β | ∃ ψ : (Fin D → ℝ) → ℝ, IsStatisticalTest ψ ∧ ∫ y, ψ y ∂gaussC D ≤ α ∧
      β = ∫ m, (∫ y, ψ y ∂gaussVec m) ∂π} := by
  refine ⟨1, ?_⟩
  rintro β ⟨ψ, hψ, -, rfl⟩
  have hle : ∀ m : Fin D → ℝ, ∫ y, ψ y ∂gaussVec m ≤ 1 := by
    intro m
    calc ∫ y, ψ y ∂gaussVec m ≤ ∫ _, (1 : ℝ) ∂gaussVec m :=
          integral_mono_of_nonneg (ae_of_all _ fun y => (hψ.2 y).1) (integrable_const 1)
            (ae_of_all _ fun y => (hψ.2 y).2)
      _ = 1 := by simp
  by_cases hi : Integrable (fun m => ∫ y, ψ y ∂gaussVec m) π
  · calc ∫ m, (∫ y, ψ y ∂gaussVec m) ∂π ≤ ∫ _, (1 : ℝ) ∂π :=
          integral_mono hi (integrable_const 1) hle
      _ = 1 := by simp
  · rw [integral_undef hi]
    norm_num

/-- **Theorem A.** Every adaptive algorithm (adaptive positions, any order, early stopping by
ignoring later reads, randomised test, unlimited computation) of level `α` whose realised read
sets satisfy the frame condition has `π`-averaged power at most `oraclePower D α π`. -/
theorem theoremA (d : Design T C) (w : T → Fin D → ℝ) (hframe : d.IsFrame w)
    (π : Measure (Fin D → ℝ)) [IsProbabilityMeasure π] (α : ℝ)
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    ∫ m, (∫ x, φ (d.tr x) ∂dataLaw (signal w m)) ∂π ≤ oraclePower D α π := by
  obtain ⟨ψ, hψ, hs, hp⟩ := adaptive_reduction d w hframe φ hφ
  exact le_csSup (oracle_bddAbove D α π)
    ⟨ψ, hψ, hs ▸ hsize, by congr 1; funext m; exact (hp m).symm⟩

/-- Known amplitude: power at `m` is at most the oracle power against the point `m`. -/
theorem theoremA_point (d : Design T C) (w : T → Fin D → ℝ) (hframe : d.IsFrame w)
    (m : Fin D → ℝ) (α : ℝ) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    ∫ x, φ (d.tr x) ∂dataLaw (signal w m) ≤ oraclePower D α (Measure.dirac m) := by
  have h := theoremA d w hframe (Measure.dirac m) α φ hφ hsize
  rwa [MeasureTheory.integral_dirac] at h

/-- The isotropic amplitude prior on the sphere `|m|^2 = λ`: law of `√λ g / |g|`, `g ~ N(0, I_D)`. -/
def isoPrior (D : ℕ) (lam : ℝ) : Measure (Fin D → ℝ) :=
  (gaussC D).map fun g => (Real.sqrt lam / Real.sqrt (∑ i, g i ^ 2)) • g

theorem measurable_isoMap (D : ℕ) (lam : ℝ) :
    Measurable fun g : Fin D → ℝ => (Real.sqrt lam / Real.sqrt (∑ i, g i ^ 2)) • g :=
  (measurable_const.div (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2))).smul measurable_id

instance (D : ℕ) (lam : ℝ) : IsProbabilityMeasure (isoPrior D lam) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_isoMap D lam).aemeasurable).mpr inferInstance

/-- `Q_4(λ)`: power of the best level-`α` test of `N(0, I_4)` against the isotropic mixture
of `N(m, I_4)`, `|m|^2 = λ` (the level-`α` chi2_4 test, by Neyman–Pearson; not formalised). -/
def Q4 (α lam : ℝ) : ℝ := oraclePower 4 α (isoPrior 4 lam)

/-- **Theorem A, isotropic form (D = 4).** -/
theorem theoremA_iso (d : Design T C) (w : T → Fin 4 → ℝ) (hframe : d.IsFrame w)
    (α lam : ℝ) (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ α) :
    ∫ m, (∫ x, φ (d.tr x) ∂dataLaw (signal w m)) ∂isoPrior 4 lam ≤ Q4 α lam :=
  theoremA d w hframe (isoPrior 4 lam) α φ hφ hsize

end GwQ7
