-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussSepThm
import GwExponent.Algebra.GaussFejerCont
import GwExponent.Algebra.GaussCor43
import GwExponent.Algebra.GaussEquiv
import GwExponent.Algebra.GaussTrunc
import GwExponent.Algebra.GaussYbar
import GwExponent.Algebra.GaussSelect
import GwExponent.Algebra.GaussScalar

/-!
# Part Gauss: headline theorems for the r27 sampled Gaussian model (GE.md Thm 2.1, Thm 3.3, Cor. 4.3)

Model (GE sect. 1): label law `μ` (probability), measurable `lam : Θ → ℝ³` whose law has density `≤ ρmax` on the box
`labelBox a1 a2 a3 l1 l2 l3` (`hdens`), `0 ≤ κ ≤ κmax`, `∑_c |a_c|² ≤ 1`, `1/B`-separated times, any phases,
`β² = κmax/(D²B)`, `C_ρ = (π²/4) ρmax l1 l2 l3`, `N = 2 cch Nt` real coordinates.

Named hypotheses left: `FejerFT l3` (Fourier transform of the Fejér density, classical) and `WeakBlockGauss`
(PIPE2 Lemma 3.1, Gaussian weak-block KL bound); for the Δ-forms the integrability `hint` of the averaged divergence;
for Cor. 4.3 additionally Thm 4.2's inequality `h42` (coupling, Poincaré, max-entropy: measure theory) and Prop. 4.1's
`η_N ≤ Δ/4` (whose arithmetic is `GaussYbar`).

Proof plans (assemblies).
* `gauss_sep_main`: `fejerDom_of_density`, then `sep_rho`, `sep_lambda`, `sep_coord`, `sep_total`.
* `gauss_streaming_main`: `gauss_sep_main` at `w = ζ/(6Bβ²)` (`hβ`), `Fintype.card (GIdx cch Nt) = cch * (Nt * 2)`
  (`Fintype.card_prod`, `Fintype.card_fin`), `gauss_streaming`.
* `gauss_streaming_delta_main`: `avgKL_ge_of_adv` (with `gaussShiftEquiv`, `accSet_meas`) gives `ζ = 2Δ² ≤ avgKL`;
  then `gauss_streaming_main`.
* `gauss_rn_to_s_main`: the amplified experiment of Thm 4.2 is the sampled model with `κ/c`, `κmax/c`
  (`√(κ/c) = √κ/√c`); `gauss_sep_main` for it (with `βA² = gaussBetaSq (κmax/c) D B`), then `gauss_rn_to_s` with
  `gaussShiftEquiv`.
-/

open MeasureTheory Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] {cch Nt : ℕ}

/-- **GE Thm 2.1 (GE) for the sampled model**, only `FejerFT` left. -/
theorem gauss_sep_main (t φ : Fin Nt → ℝ) {B D κmax w a1 a2 a3 l1 l2 l3 ρmax : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hw : 0 < w) (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 ≤ ρmax)
    (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) :
    rhoG μ (sigFam t φ B D lam κ a) (revSet t w) ≤ (2 * B * w + 1) * gaussBetaSq κmax D B ∧
    SepConst μ (sigFam t φ B D lam κ a) (revSet t w)
      (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) * gaussBetaSq κmax D B * (1 + 12 * B / (l3 * w ^ 2))) ∧
    (∀ θ j, sigFam t φ B D lam κ a θ j ^ 2 ≤ gaussBetaSq κmax D B) ∧
    (∀ θ, ∑ j, sigFam t φ B D lam κ a θ j ^ 2 ≤ Nt * gaussBetaSq κmax D B) := by
  have hC : 0 ≤ Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) :=
    mul_nonneg (mul_nonneg (by positivity) hρ) (mul_nonneg (mul_nonneg hl1.le hl2.le) hl3.le)
  exact ⟨sep_rho μ t φ hB hD hw.le lam κ a hκ ha hsep,
    sep_lambda μ t φ hB hD hw hl3 hC lam hlam κ a hκ ha hsep
      (fejerDom_of_density μ lam hlam hl1 hl2 hl3 hρ hdens hFT t φ),
    fun θ j => sep_coord t φ hB hD lam κ a hκ ha θ j,
    fun θ => sep_total t φ hB hD lam κ a hκ ha θ⟩

/-- **GE Thm 3.3 (Gaussian streaming theorem) for the sampled model**, `ζ` form. -/
theorem gauss_streaming_main (t φ : Fin Nt → ℝ) {B D κmax a1 a2 a3 l1 l2 l3 ρmax β ζ : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 < ρmax) (hNt : 0 < Nt)
    (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|)
    (hWB : WeakBlockGauss μ (sigFam t φ B D lam κ a))
    (hβ : 0 < β) (hβdef : β ^ 2 = gaussBetaSq κmax D B) (hζ : 0 < ζ) (hβζ : β ^ 2 ≤ ζ / 3)
    (h102 : 102 * Nt * β ^ 4 ≤ ζ)
    {St : Type} [Fintype St] [DecidableEq St] (M : GMachine (GIdx cch Nt) ℝ St) (hM : M.MeasSteps)
    (order : List (GIdx cch Nt)) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) (p : ℕ)
    (hζA : ζ ≤ avgKL μ (sigFam t φ B D lam κ a) (M.accSet order p)) :
    ζ ^ 2 / (16 * Real.log 2 * (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3)) * β ^ 2 *
      (1 + 432 * B ^ 3 * β ^ 4 / (l3 * ζ ^ 2)) * (ζ + 204 * (2 * cch * Nt : ℝ) * Nt * β ^ 4)) ≤
      p * Real.logb 2 (Fintype.card St) := by
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = ζ / (6 * B * β ^ 2) := ⟨_, rfl⟩
  have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
  have hw : 0 < w := by
    rw [hw_def]; exact div_pos hζ (mul_pos (mul_pos (by norm_num) hB) hβ2)
  have hsec := gauss_sep_main μ t φ hB hD hw hl1 hl2 hl3 hρ.le lam hlam hdens hFT κ a hκ ha hsep
  have hC : 0 < Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) :=
    mul_pos (mul_pos (by positivity) hρ) (mul_pos (mul_pos hl1 hl2) hl3)
  have hρ' : rhoG μ (sigFam t φ B D lam κ a) (revSet t w) ≤ (2 * B * w + 1) * β ^ 2 := by
    rw [hβdef]; exact hsec.1
  have hΛ' : SepConst μ (sigFam t φ B D lam κ a) (revSet t w)
      (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) * β ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) := by
    rw [hβdef]; exact hsec.2.1
  have hcoord' : ∀ θ j, sigFam t φ B D lam κ a θ j ^ 2 ≤ β ^ 2 := by
    rw [hβdef]; exact hsec.2.2.1
  have htot' : ∀ θ, ∑ j, sigFam t φ B D lam κ a θ j ^ 2 ≤ (Nt : ℝ) * β ^ 2 := by
    rw [hβdef]; exact hsec.2.2.2
  have key := gauss_streaming μ (sigFam t φ B D lam κ a) hWB hζ hβ hC hB hl3
    (Nat.cast_pos.mpr hNt) hw_def (revSet t w) hρ' hΛ' hcoord' htot' hβζ h102 M hM order hnd hcov p hζA
  have hcard : (Fintype.card (GIdx cch Nt) : ℝ) = 2 * cch * Nt := by
    simp only [GIdx, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at key
  exact key

/-- **GE Thm 3.2/3.3, advantage form**: an averaged advantage `Δ` gives the bound with `ζ = 2Δ²`. -/
theorem gauss_streaming_delta_main (t φ : Fin Nt → ℝ) {B D κmax a1 a2 a3 l1 l2 l3 ρmax β Δ : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 < ρmax)
    (hNt : 0 < Nt) (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|)
    (hWB : WeakBlockGauss μ (sigFam t φ B D lam κ a))
    (hβ : 0 < β) (hβdef : β ^ 2 = gaussBetaSq κmax D B) (hΔ : 0 < Δ) (hβζ : β ^ 2 ≤ 2 * Δ ^ 2 / 3)
    (h102 : 102 * Nt * β ^ 4 ≤ 2 * Δ ^ 2)
    {St : Type} [Fintype St] [DecidableEq St] (M : GMachine (GIdx cch Nt) ℝ St) (hM : M.MeasSteps)
    (order : List (GIdx cch Nt)) (hnd : order.Nodup) (hcov : ∀ j, j ∈ order) (p : ℕ)
    (hint : Integrable (fun θ => klBin (gProb (gNull (GIdx cch Nt)) (M.accSet order p))
      (gProb (gShift (sigFam t φ B D lam κ a θ)) (M.accSet order p))) μ)
    (hadv : Δ ≤ ∫ θ, (gProb (gShift (sigFam t φ B D lam κ a θ)) (M.accSet order p) -
      gProb (gNull (GIdx cch Nt)) (M.accSet order p)) ∂μ) :
    (2 * Δ ^ 2) ^ 2 / (16 * Real.log 2 * (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3)) * β ^ 2 *
      (1 + 432 * B ^ 3 * β ^ 4 / (l3 * (2 * Δ ^ 2) ^ 2)) *
      (2 * Δ ^ 2 + 204 * (2 * cch * Nt : ℝ) * Nt * β ^ 4)) ≤ p * Real.logb 2 (Fintype.card St) := by
  have hK : 2 * Δ ^ 2 ≤ avgKL μ (sigFam t φ B D lam κ a) (M.accSet order p) :=
    avgKL_ge_of_adv μ (sigFam t φ B D lam κ a) (gaussShiftEquiv (GIdx cch Nt)) (M.accSet order p)
      (accSet_meas M hM order p) hint hΔ.le hadv
  have hζpos : 0 < 2 * Δ ^ 2 := mul_pos two_pos (pow_pos hΔ 2)
  exact gauss_streaming_main μ t φ hB hD hl1 hl2 hl3 hρ hNt lam hlam hdens hFT κ a hκ ha hsep hWB
    hβ hβdef hζpos hβζ h102 M hM order hnd hcov p hK

/-- **GE Cor. 4.3 (Rn -> S) for the sampled model.** Stage 2 after Thm 4.2's replacements: for each advice value `v`
a truncated machine `M v` with `p_max` passes on the amplified model (`κ/c`, `κmax/c`), `c = Δ²/(16Q)`, `Q = R d K₂²`.
Named inputs: `hWB` (Lemma 3.1 for the amplified family), `FejerFT`, `hint`, Thm 4.2's inequality `h42`
(with `3Δ/4` from `trunc_gap`), `η_N ≤ Δ/4`. -/
theorem gauss_rn_to_s_main {V : Type*} [Fintype V] (t φ : Fin Nt → ℝ)
    {B D κmax a1 a2 a3 l1 l2 l3 ρmax Δ ηN Q c βA : ℝ} (hB : 0 < B) (hD : 0 < D) (hl1 : 0 < l1)
    (hl2 : 0 < l2) (hl3 : 0 < l3) (hρ : 0 < ρmax) (hNt : 0 < Nt) (lam : Θ → ℝ × ℝ × ℝ)
    (hlam : Measurable lam)
    (hdens : μ.map lam ≤ ENNReal.ofReal ρmax • volume.restrict (labelBox a1 a2 a3 l1 l2 l3))
    (hFT : FejerFT l3) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|)
    (hΔ : 0 < Δ) (hQ : 0 < Q) (hcQ : Δ ^ 2 ≤ 16 * Q) (hc : c = Δ ^ 2 / (16 * Q))
    (hWB : WeakBlockGauss μ (sigFam t φ B D lam (fun θ => κ θ / c) a))
    (hβA : 0 < βA) (hβAdef : βA ^ 2 = gaussBetaSq (κmax / c) D B) (hβζ : βA ^ 2 ≤ Δ ^ 2 / 8 / 3)
    (h102 : 102 * Nt * βA ^ 4 ≤ Δ ^ 2 / 8)
    (π : V → ℝ) (hπ : IsProb π) {St : Type} [Fintype St] [DecidableEq St]
    (M : V → GMachine (GIdx cch Nt) ℝ St) (hM : ∀ v, (M v).MeasSteps) (order : V → List (GIdx cch Nt))
    (hnd : ∀ v, (order v).Nodup) (hcov : ∀ v j, j ∈ order v) (pmax : ℕ)
    (hint : ∀ v, Integrable (fun θ => klBin (gProb (gNull (GIdx cch Nt)) ((M v).accSet (order v) pmax))
      (gProb (gShift (sigFam t φ B D lam (fun θ => κ θ / c) a θ)) ((M v).accSet (order v) pmax))) μ)
    (hη : ηN ≤ Δ / 4)
    (h42 : 3 * Δ / 4 ≤ ηN + Real.sqrt (c * Q) + ∑ v, π v * ∫ θ,
      (gProb (gShift (sigFam t φ B D lam (fun θ => κ θ / c) a θ)) ((M v).accSet (order v) pmax) -
        gProb (gNull (GIdx cch Nt)) ((M v).accSet (order v) pmax)) ∂μ) :
    (Δ ^ 2 / 8) ^ 2 / (16 * Real.log 2 * (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3)) * βA ^ 2 *
      (1 + 432 * B ^ 3 * βA ^ 4 / (l3 * (Δ ^ 2 / 8) ^ 2)) *
      (Δ ^ 2 / 8 + 204 * (2 * cch * Nt : ℝ) * Nt * βA ^ 4)) ≤ pmax * Real.logb 2 (Fintype.card St) := by
  have hc0 : 0 < c := by
    rw [hc]; exact div_pos (pow_pos hΔ 2) (mul_pos (by norm_num) hQ)
  have hκA : ∀ θ, 0 ≤ κ θ / c ∧ κ θ / c ≤ κmax / c := fun θ =>
    ⟨div_nonneg (hκ θ).1 hc0.le, div_le_div_of_nonneg_right (hκ θ).2 hc0.le⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = Δ ^ 2 / 8 / (6 * B * βA ^ 2) := ⟨_, rfl⟩
  have hw : 0 < w := by
    rw [hw_def]
    exact div_pos (div_pos (pow_pos hΔ 2) (by norm_num))
      (mul_pos (mul_pos (by norm_num) hB) (pow_pos hβA 2))
  have hsec := gauss_sep_main μ t φ hB hD hw hl1 hl2 hl3 hρ.le lam hlam hdens hFT
    (fun θ => κ θ / c) a hκA ha hsep
  have hρA : rhoG μ (sigFam t φ B D lam (fun θ => κ θ / c) a) (revSet t w)
      ≤ (2 * B * w + 1) * βA ^ 2 := by
    rw [hβAdef]; exact hsec.1
  have hΛA : SepConst μ (sigFam t φ B D lam (fun θ => κ θ / c) a) (revSet t w)
      (Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) * βA ^ 2 * (1 + 12 * B / (l3 * w ^ 2))) := by
    rw [hβAdef]; exact hsec.2.1
  have hcoordA : ∀ θ j, sigFam t φ B D lam (fun θ => κ θ / c) a θ j ^ 2 ≤ βA ^ 2 := by
    rw [hβAdef]; exact hsec.2.2.1
  have htotA : ∀ θ, ∑ j, sigFam t φ B D lam (fun θ => κ θ / c) a θ j ^ 2 ≤ (Nt : ℝ) * βA ^ 2 := by
    rw [hβAdef]; exact hsec.2.2.2
  have hC : 0 < Real.pi ^ 2 / 4 * ρmax * (l1 * l2 * l3) :=
    mul_pos (mul_pos (by positivity) hρ) (mul_pos (mul_pos hl1 hl2) hl3)
  have key := gauss_rn_to_s μ (sigFam t φ B D lam (fun θ => κ θ / c) a) hWB
    (gaussShiftEquiv (GIdx cch Nt)) hΔ hQ hc rfl hβA hC hB hl3 (Nat.cast_pos.mpr hNt) hw_def
    (revSet t w) hρA hΛA hcoordA htotA hβζ h102 π hπ M hM order hnd hcov pmax hint hη h42
  have hcard : (Fintype.card (GIdx cch Nt) : ℝ) = 2 * cch * Nt := by
    simp only [GIdx, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard] at key
  exact key

end GwExponent.Algebra
