-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwPaper.CaExist
import GwPaper.CaNullPop
import GwPaper.CaDensity
import GwPaper.CaTwoF
import GwPaper.CaJetLaw
import GwPaper.CaShift

/-!
# Ca: the field model M_IQ — existence, laws, likelihood ratio, jet (frozen interface)

Source: the U5 correlated-field notes, Sect. 1, U7 Lemma T1, U9 Sect. 1.1.
These statements are FROZEN (used by Cb, Cg, Ch, Ci). Proof plans are in the design notes.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Non-vacuity of the model: an M_IQ field exists (construction from white noise, e.g. a Legendre expansion
with iid normal coefficients on `ℕ → ℝ` under `Measure.infinitePi`). -/
theorem ca_field_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Θ → Ω → V4), IsMIQField P X := by
  exact ⟨_, inferInstance, caP, caX, ca_field_exists_aux⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ca_nullLaw_isProb (hX : IsMIQField P X) : IsProbabilityMeasure (nullLaw P X) := by
  exact ca_nullLaw_prob hX

/-- The population law is a genuine probability measure (guards against a junk `Measure.map`). -/
theorem ca_popLaw_isProb (hX : IsMIQField P X) (D : ℝ) : IsProbabilityMeasure (popLaw P X D) := by
  exact ca_popLaw_prob hX D

/-- Likelihood ratio of the population law (Cameron-Martin for the covariance-column shift, isotropic amplitude
average `Λ₄`, `c`-average `Λ_pop`): it has a measurable density that equals `lrPop D` almost surely under the null. -/
theorem ca_density (hX : IsMIQField P X) {D : ℝ} (hD : 0 < D) :
    ∃ f : Obs → ℝ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧ (∀ ω, f (obs0 X ω) = lrPop D (obs0 X ω)) ∧
      popLaw P X D = (nullLaw P X).withDensity (fun y => ENNReal.ofReal (f y)) := by
  exact ca_density_fix hX D

/-- At the signal template the observed 2F is noncentral chi-square(4) with noncentrality `|A|²`. -/
theorem ca_twoF_signal_law (hX : IsMIQField P X) (θ₀ : Θ) (A : V4) :
    P.map (fun ω => twoF (X θ₀ ω + sigMean θ₀ A θ₀)) = GwQ1.ncx2 (Real.toNNReal (twoF A)) := by
  exact ca_twoF_law hX θ₀ A

/-- The jet (value, gradient, Hessian) of the field at `0` is Gaussian ... -/
theorem ca_jet_gaussian (hX : IsMIQField P X) : HasGaussianLaw (jetVec X) P := by
  exact ca_jet_gaussian_aux hX

/-- ... centred ... -/
theorem ca_jet_mean (hX : IsMIQField P X) (p : JetIdx) : ∫ ω, jetVec X ω p ∂P = 0 := by
  exact ca_jet_mean_aux hX p

/-- ... with covariance given by the derivatives of `Rcov ∘ γ` at `0`. -/
theorem ca_jet_cov (hX : IsMIQField P X) (p q : JetIdx) :
    ∫ ω, jetVec X ω p * jetVec X ω q ∂P = jetCov p q := by
  exact ca_jet_cov_aux hX p q

/-- Stationarity: a translate of an M_IQ field is an M_IQ field. -/
theorem ca_shift (hX : IsMIQField P X) (θ₁ : Θ) : IsMIQField P (fun θ => X (θ + θ₁)) := by
  exact ca_shift_aux hX θ₁

end GwPaper.Cr
