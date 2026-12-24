-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChJetCalc
import GwPaper.ChLaw
import GwPaper.ChOrthInv
import GwPaper.ChU2
import GwPaper.ChReducedAlg
import GwPaper.ChGaussBox
import GwPaper.ChIndepSplit

/-!
# Ch: every Rice density is bounded by a face expectation

`ρ_J(u) ≤ c^k (2π)^{-k/2} det(UᵀU)^{-1/2} · chFaceE J v` for `0 < v < u`, `c = 1 + 10⁻⁶`. This replaces the
Gaussian-regression limit of the notes: the bound holds for every `ε < (u - v)/1500` before taking the limsup.

## Proof plan
1. `ch_riceDensity_eq`; it suffices (`Filter.limsup_le_of_le`, coboundedness is automatic in `ℝ≥0∞`;
   `eventually_nhdsWithin_iff`) to bound the term for `0 < ε < (u - v)/1500`.
2. `ch_jet_lintegral` (measurability of `ofReal ∘ chRiceInt J u ε`: indicator of a measurable set times a continuous
   function; the PSD cone is closed) and `ch_rotate` (invariance: `ch_riceInt_orth`).
3. For fixed `x` with `r = chRad x`: if `r = 0` the integrand vanishes (`u - 1500 ε > v > 0 = Σ chVal²`); else
   `ch_reduced_pt`, then `ch_indep_split` with `f η = 1{|2r (Uᵀη)_i| ≤ c ε ∀ i}` and
   `g ξ' = (2r)^k chDetPos(Uᵀ negS U)` (independent of `ξ'(1, ·)`: `chNegS` uses components 0, 2, 3 only).
4. `ch_gauss_box` with `L = Uᵀ` (`L Lᵀ = UᵀU`, `hG`), `b = c ε / (2 r)`: `(2b)^k = (c ε / r)^k`. Multiply by
   `(2ε)^{-k}` and `(2r)^k`: `c^k`. The level indicator `u - 1500 ε ≤ r²` implies `v ≤ twoF x` (`r² = twoF x`).
5. Collect constants (`ENNReal.ofReal_mul`, `lintegral_const_mul`, `lintegral_mono`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

private lemma chfr_cont_hess (J : Face) : Continuous (chHess J) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold chHess chD1 chD2 chVal
  fun_prop

private lemma chfr_cont_grad (J : Face) (i : FreeIdx J) : Continuous fun z => chGrad J z i := by
  unfold chGrad chD1 chVal
  fun_prop

private lemma chfr_meas_rice (J : Face) (u ε : ℝ) : Measurable (chRiceInt J u ε) := by
  have hH := chfr_cont_hess J
  unfold chRiceInt
  refine Measurable.ite ?_ ?_ measurable_const
  · refine IsClosed.measurableSet ?_
    have h1 : IsClosed {z : JetIdx → ℝ | ∀ i : FreeIdx J, |chGrad J z i| ≤ (1 + 1 / 10 ^ 6) * ε} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le ((chfr_cont_grad J i).abs) continuous_const
    have h2 : IsClosed {z : JetIdx → ℝ | (-(chHess J z)).PosSemidef} :=
      (isClosed_setOfPred_posSemidef).preimage (hH.neg)
    have h3 : IsClosed {z : JetIdx → ℝ | u - 1500 * ε ≤ ∑ c, chVal z c ^ 2} := by
      refine isClosed_le continuous_const ?_
      unfold chVal
      fun_prop
    exact h1.inter (h2.inter h3)
  · have : Continuous fun z => (chHess J z).det := hH.matrix_det
    exact (this.abs).measurable


private lemma chfr_cont_negS (r : ℝ) : Continuous (chNegS r) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold chNegS chBeta chQ chCc chDd chXr
  fun_prop

private lemma chfr_negS_indep (r : ℝ) (ξ' ξ'' : Noise' → ℝ) (h : ∀ m, m.1 ≠ 1 → ξ' m = ξ'' m) :
    chNegS r ξ' = chNegS r ξ'' := by
  have h0 : ∀ j, ξ' (0, j) = ξ'' (0, j) := fun j => h _ (by show (0 : Fin 4) ≠ 1; decide)
  have h2 : ∀ j, ξ' (2, j) = ξ'' (2, j) := fun j => h _ (by show (2 : Fin 4) ≠ 1; decide)
  have h3 : ∀ j, ξ' (3, j) = ξ'' (3, j) := fun j => h _ (by show (3 : Fin 4) ≠ 1; decide)
  funext a b
  unfold chNegS chBeta chQ chCc chDd chXr
  simp only [h0, h2, h3]

private lemma chfr_meas_detpos (J : Face) (r : ℝ) :
    Measurable fun ξ' : Noise' → ℝ => chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J) := by
  have hM : Continuous fun ξ' : Noise' → ℝ => (chU J)ᵀ * chNegS r ξ' * chU J :=
    (continuous_const.matrix_mul (chfr_cont_negS r)).matrix_mul continuous_const
  unfold chDetPos
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (isClosed_setOfPred_posSemidef.preimage hM).measurableSet
  · exact (hM.matrix_det).measurable

private lemma chfr_arith (k : ℕ) (c ε r P G : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    (2 * ε) ^ (-(k : ℝ)) * ((2 * (c * ε / (2 * r))) ^ k * P / G) * (2 * r) ^ k = c ^ k * P / G := by
  have hk : (2 * (c * ε / (2 * r))) ^ k * (2 * r) ^ k = c ^ k * (2 * ε) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have h2 : (2 * ε) ^ k ≠ 0 := by positivity
  have : (2 * ε) ^ (-(k : ℝ)) * ((2 * (c * ε / (2 * r))) ^ k * P / G) * (2 * r) ^ k =
      ((2 * ε) ^ k)⁻¹ * ((2 * (c * ε / (2 * r))) ^ k * (2 * r) ^ k) * P / G := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; ring
  rw [this, hk]
  field_simp

private lemma chfr_inner (J : Face) (hG : 0 < chGram J) {u v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hlev : v < u - 1500 * ε) (x : Fin 4 → ℝ) :
    ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) *
      ∫⁻ ξ', ENNReal.ofReal (chRiceInt J u ε (chModelJet (chGlue (chRad x • chE0) ξ'))) ∂(chStd Noise') ≤
    ENNReal.ofReal (chPref J) *
      ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS (chRad x) ξ' * chU J)) *
        (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') := by
  rcases (Real.sqrt_nonneg (twoF x)).eq_or_lt with h0 | hr
  · have hr0 : chRad x = 0 := h0.symm
    have hz : ∀ ξ', ENNReal.ofReal (chRiceInt J u ε (chModelJet (chGlue (chRad x • chE0) ξ'))) = 0 := by
      intro ξ'
      rw [ENNReal.ofReal_eq_zero]
      unfold chRiceInt
      split_ifs with h
      swap
      · exact le_rfl
      exfalso
      have h3 := h.2.2
      have : ∑ c, chVal (chModelJet (chGlue (chRad x • chE0) ξ')) c ^ 2 = 0 := by
        simp only [ch_red_val, hr0]
        simp
      linarith
    simp [hz]
  · have hr' : 0 < chRad x := hr
    set r := chRad x with hrdef
    have hr2 : r ^ 2 = twoF x := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    set S : Set (Fin 3 → ℝ) :=
      {η | ∀ i : FreeIdx J, |2 * r * ((chU J)ᵀ.mulVec η) i| ≤ (1 + 1 / 10 ^ 6) * ε} with hS
    have hSm : MeasurableSet S := by
      refine IsClosed.measurableSet ?_
      simp only [hS, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
      unfold Matrix.mulVec dotProduct
      fun_prop
    set g : (Noise' → ℝ) → ℝ≥0∞ := fun ξ' => ENNReal.ofReal ((2 * r) ^ faceDim J) *
      (ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J)) *
        (if v ≤ twoF x then 1 else 0)) with hg
    have hgm : Measurable g :=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp (chfr_meas_detpos J r)).mul measurable_const)
    have hgi : ∀ ξ' ξ'' : Noise' → ℝ, (∀ m, m.1 ≠ 1 → ξ' m = ξ'' m) → g ξ' = g ξ'' := by
      intro ξ' ξ'' h
      simp only [hg, chfr_negS_indep r ξ' ξ'' h]
    have hpt : ∀ ξ', ENNReal.ofReal (chRiceInt J u ε (chModelJet (chGlue (r • chE0) ξ'))) ≤
        S.indicator 1 (chEta ξ') * g ξ' := by
      intro ξ'
      have hred := ch_reduced_pt J u ε r hr' ξ'
      by_cases hb : ∀ i, |2 * r * ((chU J)ᵀ.mulVec (chEta ξ')) i| ≤ (1 + 1 / 10 ^ 6) * ε
      · by_cases hl : u - 1500 * ε ≤ r ^ 2
        · have hvl : v ≤ twoF x := by rw [← hr2]; linarith
          have hmem : chEta ξ' ∈ S := hb
          rw [Set.indicator_of_mem hmem]
          have e1 : (if ∀ i : FreeIdx J, |2 * r * ((chU J)ᵀ.mulVec (chEta ξ')) i| ≤ (1 + 1 / 10 ^ 6) * ε
              then (1 : ℝ) else 0) = 1 := by
            split_ifs
            rfl
          have e2 : (if u - 1500 * ε ≤ r ^ 2 then (1 : ℝ) else 0) = 1 := by simp [hl]
          rw [e1, e2, one_mul, mul_one] at hred
          refine (ENNReal.ofReal_le_ofReal hred).trans ?_
          simp only [hg, hvl, ite_true, mul_one, Pi.one_apply]
          rw [ENNReal.ofReal_mul (by positivity), one_mul]
        · refine (ENNReal.ofReal_le_ofReal hred).trans ?_
          simp [hl]
      · have e0 : (if ∀ i : FreeIdx J, |2 * r * ((chU J)ᵀ.mulVec (chEta ξ')) i| ≤ (1 + 1 / 10 ^ 6) * ε
            then (1 : ℝ) else 0) = 0 := by simp only [hb]; simp
        rw [e0, zero_mul] at hred
        exact (ENNReal.ofReal_le_ofReal hred).trans (by simp)
    have hint : ∫⁻ ξ', ENNReal.ofReal (chRiceInt J u ε (chModelJet (chGlue (r • chE0) ξ'))) ∂(chStd Noise') ≤
        chStd (Fin 3) S * ∫⁻ ξ', g ξ' ∂(chStd Noise') := by
      calc _ ≤ ∫⁻ ξ', S.indicator 1 (chEta ξ') * g ξ' ∂(chStd Noise') := lintegral_mono hpt
        _ = (∫⁻ η, S.indicator 1 η ∂(chStd (Fin 3))) * ∫⁻ ξ', g ξ' ∂(chStd Noise') :=
            ch_indep_split (fun η => S.indicator 1 η) g (measurable_one.indicator hSm) hgm hgi
        _ = _ := by rw [lintegral_indicator_one hSm]
    have hgint : ∫⁻ ξ', g ξ' ∂(chStd Noise') = ENNReal.ofReal ((2 * r) ^ faceDim J) *
        ∫⁻ ξ', ENNReal.ofReal (chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J)) *
          (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    set b : ℝ := (1 + 1 / 10 ^ 6) * ε / (2 * r) with hbdef
    have hb0 : 0 ≤ b := by positivity
    have hsub : S ⊆ {η | ∀ i : FreeIdx J, |((chU J)ᵀ.mulVec η) i| ≤ b} := by
      intro η hη i
      have := hη i
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)] at this
      rw [hbdef, le_div_iff₀ (by positivity)]
      linarith
    have hL : 0 < ((chU J)ᵀ * ((chU J)ᵀ)ᵀ).det := by
      rw [Matrix.transpose_transpose]; exact hG
    have hbox := (measure_mono hsub).trans (ch_gauss_box (chU J)ᵀ hL hb0)
    rw [Matrix.transpose_transpose] at hbox
    have hkey := chfr_arith (faceDim J) (1 + 1 / 10 ^ 6) ε r ((2 * π) ^ (-(faceDim J : ℝ) / 2))
      (Real.sqrt (chGram J)) hε hr'
    calc ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) *
          ∫⁻ ξ', ENNReal.ofReal (chRiceInt J u ε (chModelJet (chGlue (r • chE0) ξ'))) ∂(chStd Noise')
        ≤ ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) * (chStd (Fin 3) S * ∫⁻ ξ', g ξ' ∂(chStd Noise')) :=
          mul_le_mul' le_rfl hint
      _ ≤ ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) * (ENNReal.ofReal
            ((2 * b) ^ faceDim J * (2 * π) ^ (-(faceDim J : ℝ) / 2) / Real.sqrt (chGram J)) *
            ∫⁻ ξ', g ξ' ∂(chStd Noise')) := by
          gcongr
          exact hbox
      _ = ENNReal.ofReal ((2 * ε) ^ (-(faceDim J : ℝ))) * ENNReal.ofReal
            ((2 * b) ^ faceDim J * (2 * π) ^ (-(faceDim J : ℝ) / 2) / Real.sqrt (chGram J)) *
            ENNReal.ofReal ((2 * r) ^ faceDim J) * ∫⁻ ξ', ENNReal.ofReal
              (chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J)) * (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') := by
          rw [hgint]; ring
      _ = ENNReal.ofReal (chPref J) * ∫⁻ ξ', ENNReal.ofReal
              (chDetPos ((chU J)ᵀ * chNegS r ξ' * chU J)) * (if v ≤ twoF x then 1 else 0) ∂(chStd Noise') := by
          have hAnn : 0 ≤ (2 * b) ^ faceDim J * (2 * π) ^ (-(faceDim J : ℝ) / 2) / Real.sqrt (chGram J) := by
            positivity
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2

theorem ch_face_reduce (hX : IsMIQField P X) (J : Face) (hG : 0 < chGram J) {u v : ℝ} (hv : 0 < v)
    (hvu : v < u) : riceDensity P X J u ≤ ENNReal.ofReal (chPref J) * chFaceE J v := by
  rw [ch_riceDensity_eq hX J u]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) ((u - v) / 1500) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hev] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hlev : v < u - 1500 * ε := by linarith
  have hF : Measurable fun z => ENNReal.ofReal (chRiceInt J u ε z) :=
    ENNReal.measurable_ofReal.comp (chfr_meas_rice J u ε)
  rw [ch_jet_lintegral hX _ hF,
    ch_rotate _ hF (fun O hO z => by simp only [ch_riceInt_orth J u ε O hO z])]
  unfold chFaceE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  exact chfr_inner J hG hv hε0 hlev x

end GwPaper.Cr
