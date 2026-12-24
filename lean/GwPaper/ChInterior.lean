-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChIsserlis
import GwPaper.ChHolder
import GwPaper.ChMom30
import GwPaper.ChPEdir
import GwPaper.ChRadial
import GwPaper.ChJn

/-!
# Ch: the interior face expectation (U7 Theorem T, interior part)

`chIntE(ȳ²) ≤ ∫_{r>ȳ} (r³ + K₁ r + K₂/r) dχ₄ + PE^{9/10} ∫_{r>ȳ} (r + √sv · A₃₀ + R₃₀/ȳ)³ dχ₄`.

## Proof plan
For fixed `x` with `r = chRad x ≥ ȳ` (else the indicator vanishes):
* `ch_int_pt` under the inner integral; `ofReal` of the right side; integrability (`ch_isserlis_integrable`,
  `ch_ei_memLp`), `ofReal_integral_eq_lintegral_ofReal` (the right side of `ch_int_pt` is `≥ 0`).
* `∫ Π e_i = r³ + K₁ r + K₂/r - 27/r³ ≤ r³ + K₁ r + K₂/r` (`ch_isserlis`).
* `∫ |Π e_i| 1_E ≤ Π_i ‖e_i‖₃₀ · P(E)^{9/10}` (`ch_holder3` with `E = ∪_i {ȳ < a_i + R_i/ȳ}`),
  `‖e_i‖₃₀ ≤ r + √(chCa i i) A₃₀ + R₃₀/ȳ ≤ r + √sv A₃₀ + R₃₀/ȳ` (`ch_ei_L30`, `hsv`, `Real.sqrt_le_sqrt`),
  `P(E) ≤ Σ_i P(…) ≤ Σ_i chPeDir i ≤ PEb` (`measure_iUnion_le`/`measureReal_union_le`, `ch_pe_dir`, `hPE`),
  `Real.rpow_le_rpow` for the power `9/10`.
* Outer integral: `ch_radial` with `h r = r³ + K₁ r + K₂/r + PEb^{9/10} (r + C)³` (nonnegative on `[ȳ,∞)` by `hK1`,
  `hK2`: `r³ + K₁ r = r(r² + K₁) ≥ r(ȳ² + K₁) ≥ 0`; continuous on `[ȳ,∞)`, `ȳ > 0`; integrable by
  `ch_chiTail_integrable` after expansion), then split `chChiTail` additively (`integral_add`, `integral_const_mul`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private lemma chint_meas_E : MeasurableSet {ξ' : Noise' → ℝ | ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb} := by
  have : {ξ' : Noise' → ℝ | ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb} =
      ⋃ i, {ξ' : Noise' → ℝ | chYb < chAi i ξ' + chRi i ξ' / chYb} := by
    ext ξ'; simp
  rw [this]
  refine MeasurableSet.iUnion fun i => ?_
  have hA : Continuous (fun ξ' : Noise' → ℝ => chAi i ξ') := by unfold chAi chXr; fun_prop
  have hR : Continuous (fun ξ' : Noise' → ℝ => chRi i ξ') := by
    unfold chRi chQi chCi chDi chQ chCc chDd; fun_prop
  exact (isOpen_lt continuous_const (hA.add (hR.div_const _))).measurableSet

private lemma chint_inner {PEb sv : ℝ} (hs : ∀ i, chCaq i i ^ 2 < chCa i i) (hPE : ∑ i, chPeDir i ≤ PEb)
    (hPEb : 0 ≤ PEb) (hsv : ∀ i, chCa i i ≤ sv) {r : ℝ} (hr : chYb ≤ r) :
    ∫⁻ ξ', ENNReal.ofReal (chDetPos (chNegS r ξ')) ∂(chStd Noise') ≤
      ENNReal.ofReal (r ^ 3 + chK1 * r + chK2 / r +
        PEb ^ ((9 : ℝ) / 10) * (r + Real.sqrt sv * chA30 + chR30 / chYb) ^ 3) := by
  have hYb : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have hr0 : 0 < r := lt_of_lt_of_le hYb hr
  have hμ : IsProbabilityMeasure (chStd Noise') := by unfold chStd; infer_instance
  set μ := chStd Noise' with hμdef
  set E : Set (Noise' → ℝ) := {ξ' | ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb} with hEdef
  have hE : MeasurableSet E := chint_meas_E
  set P : (Noise' → ℝ) → ℝ := fun ξ' => ∏ i, chEi i r ξ' with hPdef
  have hPint : Integrable P μ := ch_isserlis_integrable r
  have hPabs : Integrable (fun ξ' => |P ξ'|) μ := hPint.abs
  have hind : E.indicator (fun ξ' => |P ξ'|) = fun ξ' => |P ξ'| * E.indicator 1 ξ' := by
    ext ξ'
    by_cases h : ξ' ∈ E <;> simp [Set.indicator_apply, h]
  have hI : Integrable (fun ξ' => |P ξ'| * E.indicator 1 ξ') μ := by
    rw [← hind]; exact hPabs.indicator hE
  have hpt : ∀ ξ', chDetPos (chNegS r ξ') ≤ P ξ' + |P ξ'| * E.indicator 1 ξ' := by
    intro ξ'
    have := ch_int_pt hr ξ'
    have he : (if ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb then (1 : ℝ) else 0) = E.indicator 1 ξ' := by
      by_cases h : ξ' ∈ E
      · have h' : ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb := h
        simp [Set.indicator_apply, h, h']
      · have h' : ¬ ∃ i, chYb < chAi i ξ' + chRi i ξ' / chYb := h
        simp [Set.indicator_apply, h, h']
    rw [he] at this
    exact this
  have hnn : ∀ ξ', 0 ≤ chDetPos (chNegS r ξ') := by
    intro ξ'
    unfold chDetPos
    split_ifs with h
    · exact h.det_nonneg
    · exact le_rfl
  have hfnn : ∀ ξ', 0 ≤ P ξ' + |P ξ'| * E.indicator 1 ξ' := fun ξ' => (hnn ξ').trans (hpt ξ')
  have hfint : Integrable (fun ξ' => P ξ' + |P ξ'| * E.indicator 1 ξ') μ := hPint.add hI
  -- Hölder part
  have hLp := fun i => ch_ei_memLp i r
  have hold := ch_holder3 μ (fun ξ' => chEi 0 r ξ') (fun ξ' => chEi 1 r ξ') (fun ξ' => chEi 2 r ξ') E hE
    (hLp 0) (hLp 1) (hLp 2)
  set M : ℝ := r + Real.sqrt sv * chA30 + chR30 / chYb with hM
  have hA : 0 ≤ chA30 := by
    unfold chA30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  have hR : 0 ≤ chR30 := by
    unfold chR30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  have hLi : ∀ i, (∫ ξ', |chEi i r ξ'| ^ (30 : ℝ) ∂μ) ^ ((1 : ℝ) / 30) ≤ M := by
    intro i
    refine (ch_ei_L30 i hr).trans ?_
    have := Real.sqrt_le_sqrt (hsv i)
    rw [hM]
    have h1 : Real.sqrt (chCa i i) * chA30 ≤ Real.sqrt sv * chA30 :=
      mul_le_mul_of_nonneg_right this hA
    linarith
  have hLi0 : ∀ i, 0 ≤ (∫ ξ', |chEi i r ξ'| ^ (30 : ℝ) ∂μ) ^ ((1 : ℝ) / 30) := fun i =>
    Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
  have hPEE : μ.real E ≤ PEb := by
    have h1 : E = ⋃ i, {ξ' : Noise' → ℝ | chYb < chAi i ξ' + chRi i ξ' / chYb} := by
      ext ξ'; simp [hEdef]
    rw [h1]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine le_trans ?_ hPE
    exact Finset.sum_le_sum fun i _ => ch_pe_dir i (hs i)
  have hPE9 : μ.real E ^ ((9 : ℝ) / 10) ≤ PEb ^ ((9 : ℝ) / 10) :=
    Real.rpow_le_rpow measureReal_nonneg hPEE (by norm_num)
  have hHold : ∫ ξ', |P ξ'| * E.indicator 1 ξ' ∂μ ≤ PEb ^ ((9 : ℝ) / 10) * M ^ 3 := by
    have e1 : ∀ ξ', |P ξ'| = |chEi 0 r ξ' * chEi 1 r ξ' * chEi 2 r ξ'| := by
      intro ξ'; simp [hPdef, Fin.prod_univ_three]
    simp only [e1]
    refine hold.trans ?_
    have h0 := hLi 0; have h1 := hLi 1; have h2 := hLi 2
    have g0 := hLi0 0; have g1 := hLi0 1; have g2 := hLi0 2
    have hq : 0 ≤ μ.real E ^ ((9 : ℝ) / 10) := Real.rpow_nonneg measureReal_nonneg _
    have hM0 : 0 ≤ M := g0.trans h0
    calc _ ≤ M * M * M * PEb ^ ((9 : ℝ) / 10) := by
          gcongr
      _ = _ := by ring
  have hPint_val : ∫ ξ', P ξ' ∂μ ≤ r ^ 3 + chK1 * r + chK2 / r := by
    have := ch_isserlis hr0
    have h27 : 0 ≤ 27 / r ^ 3 := by positivity
    simp only [hPdef]
    linarith
  have hint_le : ∫ ξ', (P ξ' + |P ξ'| * E.indicator 1 ξ') ∂μ ≤
      r ^ 3 + chK1 * r + chK2 / r + PEb ^ ((9 : ℝ) / 10) * M ^ 3 := by
    rw [integral_add hPint hI]
    linarith
  calc ∫⁻ ξ', ENNReal.ofReal (chDetPos (chNegS r ξ')) ∂μ
      ≤ ∫⁻ ξ', ENNReal.ofReal (P ξ' + |P ξ'| * E.indicator 1 ξ') ∂μ :=
        lintegral_mono fun ξ' => ENNReal.ofReal_le_ofReal (hpt ξ')
    _ = ENNReal.ofReal (∫ ξ', (P ξ' + |P ξ'| * E.indicator 1 ξ') ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hfnn)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hint_le

theorem ch_interior {PEb sv : ℝ} (hs : ∀ i, chCaq i i ^ 2 < chCa i i) (hPE : ∑ i, chPeDir i ≤ PEb)
    (hPEb : 0 ≤ PEb) (hsv : ∀ i, chCa i i ≤ sv) (hK1 : 0 ≤ chYb ^ 2 + chK1) (hK2 : 0 ≤ chK2) :
    chIntE (chYb ^ 2) ≤
      ENNReal.ofReal (chChiTail (fun r => r ^ 3 + chK1 * r + chK2 / r) chYb +
        PEb ^ ((9 : ℝ) / 10) *
          chChiTail (fun r => (r + Real.sqrt sv * chA30 + chR30 / chYb) ^ 3) chYb) := by
  have hYb : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have hA : 0 ≤ chA30 := by
    unfold chA30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  have hR : 0 ≤ chR30 := by
    unfold chR30; exact Real.rpow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _
  set C : ℝ := Real.sqrt sv * chA30 + chR30 / chYb with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  set p : ℝ := PEb ^ ((9 : ℝ) / 10) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hPEb _
  set F : ℝ → ℝ := fun r => r ^ 3 + chK1 * r + chK2 / r with hF
  set G : ℝ → ℝ := fun r => (r + Real.sqrt sv * chA30 + chR30 / chYb) ^ 3 with hG
  set w : ℝ → ℝ := fun r => r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2 with hw
  have i1 : IntegrableOn (fun r => F r * w r) (Ioi chYb) := by
    refine (ch_chiTail_integrable 1 0 chK1 0 chK2 hYb).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [hF, hw]; ring
  have i2 : IntegrableOn (fun r => G r * w r) (Ioi chYb) := by
    refine (ch_chiTail_integrable 1 (3 * C) (3 * C ^ 2) (C ^ 3) 0 hYb).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    simp only [hG, hw, hC]; ring
  set h : ℝ → ℝ := fun r => F r + p * G r with hh
  have hint : IntegrableOn (fun r => h r * w r) (Ioi chYb) := by
    refine (i1.add (i2.const_mul p)).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [hh, Pi.add_apply]; ring
  have hsplit : chChiTail h chYb = chChiTail F chYb + p * chChiTail G chYb := by
    unfold chChiTail
    have : ∀ r, h r * (r ^ 3 * Real.exp (-(r ^ 2) / 2) / 2) = F r * w r + p * (G r * w r) := by
      intro r; simp only [hh, hw]; ring
    simp_rw [this]
    rw [integral_add i1 (i2.const_mul p), integral_const_mul]
  have hcont : ContinuousOn h (Ici chYb) := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hYb hr).ne'
    have : ContinuousAt h r := by
      simp only [hh, hF, hG]
      fun_prop (disch := exact hr0)
    exact this.continuousWithinAt
  have hpos : ∀ r, chYb ≤ r → 0 ≤ h r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hYb hr
    have h1 : 0 ≤ r ^ 3 + chK1 * r := by
      have : r ^ 3 + chK1 * r = r * (r ^ 2 + chK1) := by ring
      rw [this]
      have : chYb ^ 2 ≤ r ^ 2 := by gcongr
      exact mul_nonneg hr0.le (by linarith)
    have h2 : 0 ≤ chK2 / r := by positivity
    have h3 : 0 ≤ G r := by simp only [hG]; positivity
    simp only [hh, hF]
    have := mul_nonneg hp0 h3
    linarith
  have hrad := ch_radial h hYb.le hcont hpos hint
  rw [← hsplit, ← hrad]
  unfold chIntE
  refine lintegral_mono fun x => ?_
  by_cases hx : chYb ^ 2 ≤ twoF x
  · simp only [hx, ite_true, mul_one]
    have hr : chYb ≤ chRad x := by
      unfold chRad
      calc chYb = Real.sqrt (chYb ^ 2) := (Real.sqrt_sq hYb.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hx
    simpa [hh, hF, hG, hp, add_assoc] using chint_inner hs hPE hPEb hsv hr
  · simp [hx]

end GwPaper.Cr
