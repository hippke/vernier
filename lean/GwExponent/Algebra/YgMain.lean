-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YaMain
import GwExponent.Algebra.YcMain
import GwExponent.Algebra.YhMain
import GwExponent.Algebra.YfMain
import GwExponent.Footprint.SixthMoment
import GwExponent.Theorems
import GwExponent.Algebra.YgDiscAll
import GwExponent.Algebra.YgFootprint
import GwExponent.Algebra.YgHeadline

/-!
# Part Yg: assembly — k-linear footprints of the GW family and the robust headline (interface, frozen by the Ye architect)

Paper sentence (Appendix C): "A fifth-order jet simulation extends the bound to numerically robust programs with arbitrary
control flow and signed arithmetic (`exponent_twelve_robust`), given k-linear footprints for k <= 5 that remain paper
proofs." These theorems remove that caveat for the GW family `gwSignal`. Source: `EXTENSION.md`
sect. D (eq. (2)), `THEOREM.md`. Brief: the design notes. Uses `yc_ext_nonbalanced`, `yh_ext_balanced`,
`yf_transfer`, `pairResponse_sixth` (Footprint/SixthMoment.lean), `exponent_twelve_robust` (Theorems.lean).

* `yg_disc_all`: the sampled estimate `∫_{[-L,L]³} |yeDisc ε t A|^{12/k} ≤ C (1 + log T)^a B⁶ ‖A‖_F^{12/k}` for EVERY order
  `1 ≤ k ≤ 5` and EVERY sign pattern. Plan: `k ∈ {3,4,5}`, net `≠ 0`: `yc_ext_nonbalanced` + `yf_transfer`; balanced `k = 4`:
  permute the slots (reindex `A`) to `(+,-,+,-)`, then `yh_ext_balanced` + `yf_transfer`; `k = 2`, `(+,-)`: `yeExt` of the
  pattern `(true, false)` is `pairResponse` of the kernel on `ℝ × ℝ` (`MeasureTheory.measurePreserving_finTwoArrow`), so
  `pairResponse_sixth` gives the continuous bound with `C = 32π²`, `a = 0`; then `yf_transfer`; `(-,+)` by permutation;
  `k = 2`, `(+,+)`: `|yeDisc (+,+) A|² = yeDisc (+,+,-,-) (A ⊗ Ā)`, `‖A ⊗ Ā‖_F = ‖A‖_F²`, balanced `k = 4`; `(-,-)` by
  conjugation; `k = 1`: `|yeDisc (+) a|² = yeDisc (+,-) (a ⊗ ā)`.
* `yg_footprint_gw` (EXTENSION.md (2) for `gwSignal`): with `U` a real-linear isometry `ℂⁿ → ℝ^d` and `μ ≤ M · Leb` on the box,
  `∫ |T(s,…,s)|^{12/l} dμ ≤ C (1 + log T)^a κ⁶ D^{-12} mfrob2(T)^{6/l}` for every real `l`-linear `T`, `1 ≤ l ≤ 5`.
  Plan: `s = U w`, `w_j = c e^{2πi λ·p(t_j)}`, `c = √κ/(D√B)`; expand `T(Uw, …, Uw)` in the orthonormal family
  `U eⱼ, U (i eⱼ)` and write `Re z = (z + z̄)/2`, `Im z = (z - z̄)/(2i)`: `T(s,…,s) = c^l ∑_{ε ∈ {±}^l} yeDisc ε t A^ε λ`
  with `∑_ε ‖A^ε‖_F² ≤ mfrob2 T` (Bessel in each slot, as `frob_bound` in Footprint/Discrete.lean); convexity
  `(∑_ε |x_ε|)^q ≤ 2^{l(q-1)} ∑ |x_ε|^q`; `c^{12} = κ⁶ D^{-12} B^{-6}` cancels `B⁶`.
* `yg_exponent_twelve_robust_gw` (headline): `exponent_twelve_robust` for the GW family in the growing-span regime with NO
  footprint hypothesis: `T ≤ D^b`, so `C (1 + b log D)^a κmax⁶ ≤ D^η` for `D ≥ D₀`.
Proofs (Yg designer): one-line references to the package theorems `yg_disc_all_pkg` (`YgDiscAll.lean`),
`yg_footprint_gw_pkg` (`YgFootprint.lean`), `yg_headline_pkg` (`YgHeadline.lean`); statements unchanged.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sampled k-fold estimate for every order `k ≤ 5` and every sign pattern (EXTENSION.md, (1) + sect. D). -/
theorem yg_disc_all (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (k : ℕ), 1 ≤ k → k ≤ 5 → ∀ (ε : Fin k → Bool) (n : ℕ) (t : Fin n → ℝ)
      (T B : ℝ), yeRegime L T B t → ∀ A : (Fin k → Fin n) → ℂ,
        ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a * B ^ 6) * ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) := by
  exact yg_disc_all_pkg L hL

/-- The k-linear footprints of the GW family (EXTENSION.md (2)), `1 ≤ l ≤ 5`, with a log loss. -/
theorem yg_footprint_gw (L Mμ : ℝ) (hL : 1 ≤ L) (hM : 0 ≤ Mμ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d),
      (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) → ∀ (t : Fin n → ℝ) (T B D κ : ℝ), yeRegime L T B t → 0 < D → 0 ≤ κ →
      ∀ μ : Measure (ℝ × ℝ × ℝ), μ ≤ ENNReal.ofReal Mμ • volume.restrict (yeBox L) →
      ∀ l : ℕ, 1 ≤ l → l ≤ 5 → ∀ Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
        ∫⁻ q, ENNReal.ofReal (|Tm (fun _ => gwSignal U t B D κ q)| ^ ((12 : ℝ) / l)) ∂μ ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ)) *
            ENNReal.ofReal (mfrob2 Tm ^ ((6 : ℝ) / l)) := by
  exact yg_footprint_gw_pkg L Mμ hL hM

/-- **Headline.** `exponent_twelve_robust` for the GW cubic-chirp family (`gwSignal`, uniform samples at rate `B` in `[-T, T]` (gaps allowed) with
guard `B ≥ 8L(1+T)²`, growing span `T ≤ D^b`, source law with density `≤ Mμ` on `[-L, L]³`), with no footprint
hypothesis: numerically robust programs with arbitrary control flow and signed arithmetic need expected work
`≥ D^{12-ε}`. -/
theorem yg_exponent_twelve_robust_gw (m : ℕ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε)
    (b L Mμ κmax : ℝ) (hL : 1 ≤ L) (hM : 0 ≤ Mμ) :
    ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (t : Fin n → ℝ) (T B κ : ℝ), yeRegime L T B t → T ≤ D ^ b → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal Mμ • volume.restrict (yeBox L) →
      ∀ (P : Prog m) (K τ : ℝ), 1 ≤ K → K ≤ D ^ η → D ^ (-η) ≤ τ → τ ≤ 1 →
        (∀ M, γ d {x | ¬ Regular P x M K} ≤ ENNReal.ofReal ((π - α) / 4)) →
        γ d {x | ∃ i, (run0 P x i).out = some true} ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ x, μ {q | RobustAlarm P (x + gwSignal U t B D κ q) τ} ∂(γ d) →
        ENNReal.ofReal (D ^ (12 - ε)) ≤ expWork (d := d) P := by
  exact yg_headline_pkg m hα hαπ hε b L Mμ κmax hL hM

end GwExponent.Algebra
