-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.OneSided

/-!
# The sixth-moment footprint of a pair kernel: `∫ |R_K|⁶ ≤ 32 π² ‖K‖₂⁶`

This is where the exponent 12
comes from: the six-fold moment is forced by the weights `1 + 2 + 3 = 6` of the phase coordinates.

Proof. The change of variables `(t, u) ↦ (h, m) = (t - u, (t + u)/2)` has Jacobian 1 and maps
`cubicp t - cubicp u` to `cubicP (h, m)`. Split `K = K₊ + K₋` on `{t > u}` and `{t < u}` (the
diagonal is null). `R_{K₊} = halfResponse F₊` with `F₊(h, m) = K(m + h/2, m - h/2)`; for `K₋`
swap the roles of `t, u`: `R_{K₋}(λ) = halfResponse F₋ (-λ)` up to conjugation of the phase, with
`‖F₋‖₂ = ‖K₋‖₂`. Then Minkowski in `L⁶`: `‖R_K‖₆ ≤ (4π²)^{1/6} (‖K₊‖₂ + ‖K₋‖₂)` and
`(‖K₊‖₂ + ‖K₋‖₂)² ≤ 2 ‖K‖₂²`, so `∫|R_K|⁶ ≤ 4π² · 8 ‖K‖₂⁶`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

/-! ### The change of variables `(h, m) ↦ (t, u)` and its mirror image -/

/-- The inverse of the time-difference change of variables: `(h, m) ↦ (m + h/2, m - h/2)`,
that is `(t, u) = (m + h/2, m - h/2)`, so that `t - u = h` and `(t + u)/2 = m`. -/
private noncomputable def phiMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + p.1 / 2, p.2 - p.1 / 2)

/-- The mirror change of variables `(h, m) ↦ (m - h/2, m + h/2)`, i.e. `(t, u)` with `u - t = h`. -/
private noncomputable def psiMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2 - p.1 / 2, p.2 + p.1 / 2)

/-- The inverse of `phiMap`: `(t, u) ↦ (t - u, (t + u)/2)`. -/
private noncomputable def phiInv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - q.2, (q.1 + q.2) / 2)

/-- The inverse of `psiMap`: `(t, u) ↦ (u - t, (t + u)/2)`. -/
private noncomputable def psiInv (q : ℝ × ℝ) : ℝ × ℝ := (q.2 - q.1, (q.1 + q.2) / 2)

/-- `phiMap` preserves Lebesgue measure on `ℝ²` (its matrix has determinant `1`). -/
private lemma phiMap_measurePreserving :
    MeasurePreserving phiMap volume volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; -1 / 2, 1]
  have hdet : M.det = 1 := by norm_num [M, Matrix.det_fin_two]
  have hmap : Measure.map (Matrix.toLin' M) volume = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
    simp
  have hlin : MeasurePreserving (Matrix.toLin' M) volume volume :=
    ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩
  have hkey : phiMap = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ∘
      (Matrix.toLin' M) ∘ (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)) := by
    funext p
    simp [phiMap, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor <;> ring
  rw [hkey]
  exact ((volume_preserving_finTwoArrow ℝ).comp hlin).comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- `psiMap` preserves Lebesgue measure (it is `phiMap` followed by the coordinate swap). -/
private lemma psiMap_measurePreserving :
    MeasurePreserving psiMap volume volume := by
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hkey : psiMap = Prod.swap ∘ phiMap := by
    funext p
    simp [psiMap, phiMap]
  rw [hkey]
  exact hswap.comp phiMap_measurePreserving

/-- `phiMap` is a measurable embedding (with measurable inverse `phiInv`). -/
private lemma phiMap_measurableEmbedding : MeasurableEmbedding phiMap := by
  have hleft : Function.LeftInverse phiInv phiMap := fun p => by
    simp only [phiInv, phiMap]
    ext <;> simp
  have hright : Function.RightInverse phiInv phiMap := fun q => by
    simp only [phiInv, phiMap]
    ext <;> simp <;> ring
  have hrange : Set.range phiMap = Set.univ := by
    ext q
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨phiInv q, hright q⟩
  exact MeasurableEmbedding.of_measurable_inverse (by unfold phiMap; fun_prop)
    (by rw [hrange]; exact MeasurableSet.univ) (by unfold phiInv; fun_prop) hleft

/-- `psiMap` is a measurable embedding (with measurable inverse `psiInv`). -/
private lemma psiMap_measurableEmbedding : MeasurableEmbedding psiMap := by
  have hleft : Function.LeftInverse psiInv psiMap := fun p => by
    simp only [psiInv, psiMap]
    ext <;> simp
  have hright : Function.RightInverse psiInv psiMap := fun q => by
    simp only [psiInv, psiMap]
    ext <;> simp <;> ring
  have hrange : Set.range psiMap = Set.univ := by
    ext q
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨psiInv q, hright q⟩
  exact MeasurableEmbedding.of_measurable_inverse (by unfold psiMap; fun_prop)
    (by rw [hrange]; exact MeasurableSet.univ) (by unfold psiInv; fun_prop) hleft

/-- The cubic phase difference in the `(h, m)` coordinates: `cubicp t - cubicp u = cubicP (h, m)`
for `(t, u) = phiMap (h, m)`. -/
private lemma cubicp_phiMap (p : ℝ × ℝ) :
    cubicp (phiMap p).1 - cubicp (phiMap p).2 = cubicP p := by
  ext <;> simp [cubicp, cubicP, phiMap] <;> ring

/-- Mirror identity: for `(t, u) = psiMap (h, m)` the phase difference is `-cubicP (h, m)`. -/
private lemma cubicp_psiMap (p : ℝ × ℝ) :
    cubicp (psiMap p).1 - cubicp (psiMap p).2 = -cubicP p := by
  ext <;> simp [cubicp, cubicP, psiMap] <;> ring

/-! ### Pieces of the pair response -/

/-- The integrand of `pairResponse` at a fixed frequency `lam`. -/
private noncomputable def pairIntegrand (K : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℂ :=
  K q * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp q.1 - cubicp q.2) : ℂ))

/-- The set `{t > u}`. -/
private def upperSet : Set (ℝ × ℝ) := {q | q.2 < q.1}

/-- The set `{t < u}`. -/
private def lowerSet : Set (ℝ × ℝ) := {q | q.1 < q.2}

/-- The half-plane `{h > 0}` on which `halfResponse` integrates. -/
private def halfPlane : Set (ℝ × ℝ) := {q | 0 < q.1}

private lemma measurableSet_halfPlane : MeasurableSet halfPlane :=
  measurableSet_lt measurable_const measurable_fst

/-- The diagonal `{t = u}` is Lebesgue null, so almost every `(t, u)` has `t ≠ u`. -/
private lemma ae_ne_diag : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q.1 ≠ q.2 := by
  have h0 : (volume : Measure (ℝ × ℝ)) {q | q.1 = q.2} = 0 := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hfib : ∀ x : ℝ, (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} : Set ℝ) = {x} := by
      intro x
      ext y
      simp [eq_comm]
    simp [hfib]
  rw [ae_iff]
  simpa using h0

/-- The modulus of the phase factor is one. -/
private lemma norm_phase (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Reflection of the frequency: the half response at `-lam` is the conjugate of the half response
of the conjugate kernel at `lam`. -/
private lemma halfResponse_neg (F : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    halfResponse F (-lam) = star (halfResponse (fun q => star (F q)) lam) := by
  unfold halfResponse
  change _ = starRingEnd ℂ (∫ q in {q : ℝ × ℝ | 0 < q.1},
    star (F q) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP q) : ℂ)))
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_halfPlane ?_
  intro q _
  have hd : dot3 (-lam) (cubicP q) = -dot3 lam (cubicP q) := by
    unfold dot3
    simp; ring
  have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (dot3 lam (cubicP q) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (dot3 (-lam) (cubicP q) : ℂ) := by
    rw [hd]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring
  simp only [map_mul, Complex.conj_conj, Complex.star_def]
  rw [← Complex.exp_conj, hc]

/-- The half response is continuous in the frequency for an integrable kernel. -/
private lemma halfResponse_continuous {F : ℝ × ℝ → ℂ} (hF : Integrable F) :
    Continuous (halfResponse F) := by
  unfold halfResponse
  refine continuous_of_dominated (bound := fun q => ‖F q‖) ?_ ?_ hF.norm.integrableOn ?_
  · intro lam
    have hg : AEStronglyMeasurable (fun q : ℝ × ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicP q) : ℂ))) volume :=
      Continuous.aestronglyMeasurable (by unfold dot3 cubicP; fun_prop)
    exact (hF.aestronglyMeasurable.mul hg).restrict
  · intro lam
    refine Filter.Eventually.of_forall (fun q => ?_)
    rw [norm_mul, norm_phase, mul_one]
  · refine Filter.Eventually.of_forall (fun q => ?_)
    unfold dot3 cubicP
    fun_prop

/-- Integrability of the pair integrand. -/
private lemma pairIntegrand_integrable {K : ℝ × ℝ → ℂ} (hK : Integrable K) (lam : ℝ × ℝ × ℝ) :
    Integrable (pairIntegrand K lam) := by
  refine hK.norm.mono' ?_ ?_
  · refine hK.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
    unfold dot3 cubicp
    fun_prop
  · refine Filter.Eventually.of_forall (fun q => ?_)
    unfold pairIntegrand
    rw [norm_mul, norm_phase, mul_one]

/-- Replacing a kernel by its restriction to `{h > 0}` does not change `halfResponse`. -/
private lemma halfResponse_indicator (F : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    halfResponse (halfPlane.indicator F) lam = halfResponse F lam := by
  unfold halfResponse
  refine setIntegral_congr_fun measurableSet_halfPlane ?_
  intro q hq
  simp [halfPlane, Set.indicator, hq]

/-- The upper piece `{t > u}` of the pair response is the half response of `K ∘ phiMap`. -/
private lemma upper_piece (K : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    ∫ q in upperSet, pairIntegrand K lam q = halfResponse (fun p => K (phiMap p)) lam := by
  have hpre : phiMap ⁻¹' upperSet = halfPlane := by
    ext p
    simp [upperSet, halfPlane, phiMap]
    constructor <;> intro h <;> linarith
  rw [← phiMap_measurePreserving.setIntegral_preimage_emb phiMap_measurableEmbedding
    (pairIntegrand K lam) upperSet, hpre]
  unfold halfResponse
  refine setIntegral_congr_fun measurableSet_halfPlane ?_
  intro p _
  simp only [pairIntegrand, cubicp_phiMap]

/-- The lower piece `{t < u}` of the pair response is the conjugate of the half response of the
conjugate of `K ∘ psiMap`. -/
private lemma lower_piece (K : ℝ × ℝ → ℂ) (lam : ℝ × ℝ × ℝ) :
    ∫ q in lowerSet, pairIntegrand K lam q =
      star (halfResponse (fun p => star (K (psiMap p))) lam) := by
  have hpre : psiMap ⁻¹' lowerSet = halfPlane := by
    ext p
    simp [lowerSet, halfPlane, psiMap]
    constructor <;> intro h <;> linarith
  rw [← psiMap_measurePreserving.setIntegral_preimage_emb psiMap_measurableEmbedding
    (pairIntegrand K lam) lowerSet, hpre, ← halfResponse_neg]
  unfold halfResponse
  refine setIntegral_congr_fun measurableSet_halfPlane ?_
  intro p _
  have hd' : dot3 lam (-cubicP p) = dot3 (-lam) (cubicP p) := by
    unfold dot3; simp
  simp only [pairIntegrand, cubicp_psiMap]
  rw [hd']

/-- Splitting the pair integral into the two off-diagonal pieces. -/
private lemma pairResponse_split {K : ℝ × ℝ → ℂ} (hK : Integrable K) (lam : ℝ × ℝ × ℝ) :
    pairResponse K lam = (∫ q in upperSet, pairIntegrand K lam q) +
      ∫ q in lowerSet, pairIntegrand K lam q := by
  have hint := pairIntegrand_integrable hK lam
  have hup : MeasurableSet upperSet := measurableSet_lt measurable_snd measurable_fst
  show ∫ q, pairIntegrand K lam q = _
  rw [← integral_add_compl hup hint]
  congr 1
  apply setIntegral_congr_set
  filter_upwards [ae_ne_diag] with q hq
  simp only [upperSet, lowerSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  constructor
  · intro h
    exact lt_of_le_of_ne h hq
  · intro h
    exact le_of_lt h

/-! ### Lebesgue masses of the pieces -/

/-- The `L²` mass of the upper half-plane piece of `F₊`, in the original `(t, u)` variables. -/
private lemma lintegral_upper_comp (K : ℝ × ℝ → ℂ) :
    ∫⁻ p, ‖halfPlane.indicator (fun p => K (phiMap p)) p‖ₑ ^ 2 =
      ∫⁻ q, upperSet.indicator (fun q => ‖K q‖ₑ ^ 2) q := by
  rw [← phiMap_measurePreserving.lintegral_comp_emb phiMap_measurableEmbedding
    (upperSet.indicator (fun q => ‖K q‖ₑ ^ 2))]
  refine lintegral_congr (fun p => ?_)
  have hiff : phiMap p ∈ upperSet ↔ p ∈ halfPlane := by
    simp only [upperSet, halfPlane, phiMap, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  by_cases h : p ∈ halfPlane
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.1 h'))]
    simp

/-- The `L²` mass of the lower half-plane piece of `G₋`, in the original `(t, u)` variables. -/
private lemma lintegral_lower_comp (K : ℝ × ℝ → ℂ) :
    ∫⁻ p, ‖halfPlane.indicator (fun p => star (K (psiMap p))) p‖ₑ ^ 2 =
      ∫⁻ q, lowerSet.indicator (fun q => ‖K q‖ₑ ^ 2) q := by
  rw [← psiMap_measurePreserving.lintegral_comp_emb psiMap_measurableEmbedding
    (lowerSet.indicator (fun q => ‖K q‖ₑ ^ 2))]
  refine lintegral_congr (fun p => ?_)
  have hiff : psiMap p ∈ lowerSet ↔ p ∈ halfPlane := by
    simp only [lowerSet, halfPlane, psiMap, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  by_cases h : p ∈ halfPlane
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h)]
    simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.1 h'))]
    simp

/-- The upper and lower masses add up to at most the total mass of `‖K‖²`. -/
private lemma mass_split (K : ℝ × ℝ → ℂ) :
    (∫⁻ q, upperSet.indicator (fun q => ‖K q‖ₑ ^ 2) q) +
        (∫⁻ q, lowerSet.indicator (fun q => ‖K q‖ₑ ^ 2) q) ≤
      ∫⁻ q, ‖K q‖ₑ ^ 2 := by
  refine (le_lintegral_add _ _).trans (lintegral_mono (fun q => ?_))
  rcases lt_trichotomy q.1 q.2 with h | h | h
  · have hu : q ∉ upperSet := fun h' => by
      simp only [upperSet, Set.mem_ofPred_eq] at h'
      linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_mem (show q ∈ lowerSet from h)]
    simp
  · have hu : q ∉ upperSet := fun h' => by
      simp only [upperSet, Set.mem_ofPred_eq] at h'
      linarith
    have hl : q ∉ lowerSet := fun h' => by
      simp only [lowerSet, Set.mem_ofPred_eq] at h'
      linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hl]
    simp
  · have hl : q ∉ lowerSet := fun h' => by
      simp only [lowerSet, Set.mem_ofPred_eq] at h'
      linarith
    rw [Set.indicator_of_mem (show q ∈ upperSet from h), Set.indicator_of_notMem hl]
    simp

/-! ### Passing from the `L⁶` norm to the lintegral -/

/-- For an a.e. strongly measurable function, the `L⁶` norm to the sixth power is the lintegral of
the sixth power of the modulus. -/
private lemma eLpNorm_six_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 6 μ ^ 6 = ∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have h6 : ((6 : ℝ≥0∞)).toReal = 6 := by norm_num
  rw [h6, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### The algebra of the final estimate -/

/-- Monotone inverse of the sixth power in `ℝ≥0∞`, via the real power `1/6`. -/
private lemma le_of_pow_six {x y : ℝ≥0∞} (h : x ^ 6 ≤ y ^ 6) : x ≤ y := by
  have hx : (x ^ 6) ^ (1 / 6 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hy : (y ^ 6) ^ (1 / 6 : ℝ) = y := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc x = (x ^ 6) ^ (1 / 6 : ℝ) := hx.symm
    _ ≤ (y ^ 6) ^ (1 / 6 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = y := hy

/-- Minkowski in `L⁶` combined with the two sixth-moment bounds, in `ℝ≥0∞`. -/
private lemma alg_six {P Q A B Z c : ℝ≥0∞} (hP : P ^ 6 ≤ c * A ^ 3) (hQ : Q ^ 6 ≤ c * B ^ 3)
    (hAB : A + B ≤ Z) (hZ : Z ≠ ⊤) : (P + Q) ^ 6 ≤ c * (8 * Z ^ 3) := by
  set κ : ℝ≥0∞ := c ^ (1 / 6 : ℝ) with hκdef
  have hκ : κ ^ 6 = c := by
    rw [hκdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hP' : P ≤ κ * A ^ (1 / 2 : ℝ) := by
    refine le_of_pow_six ?_
    calc P ^ 6 ≤ c * A ^ 3 := hP
      _ = κ ^ 6 * ((A ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by rw [hκ, hsq]
      _ = (κ * A ^ (1 / 2 : ℝ)) ^ 6 := by ring
  have hQ' : Q ≤ κ * B ^ (1 / 2 : ℝ) := by
    refine le_of_pow_six ?_
    calc Q ^ 6 ≤ c * B ^ 3 := hQ
      _ = κ ^ 6 * ((B ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by rw [hκ, hsq]
      _ = (κ * B ^ (1 / 2 : ℝ)) ^ 6 := by ring
  have hsum : P + Q ≤ κ * (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) := by
    rw [mul_add]
    exact add_le_add hP' hQ'
  have hAZ : A ≠ ⊤ := ne_top_of_le_ne_top hZ (le_trans le_self_add hAB)
  have hBZ : B ≠ ⊤ := ne_top_of_le_ne_top hZ (le_trans le_add_self hAB)
  have hsq2 : (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 * Z := by
    have hs : A ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAZ
    have ht : B ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBZ
    have hA2 := hsq A
    have hB2 := hsq B
    generalize A ^ (1 / 2 : ℝ) = s at hs hA2 ⊢
    generalize B ^ (1 / 2 : ℝ) = t at ht hB2 ⊢
    lift s to NNReal using hs
    lift t to NNReal using ht
    have key : ((s : ℝ) + t) ^ 2 ≤ 2 * ((s : ℝ) ^ 2 + (t : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((s : ℝ) - t)]
    have key' : ((s : ℝ≥0∞) + t) ^ 2 ≤ 2 * ((s : ℝ≥0∞) ^ 2 + (t : ℝ≥0∞) ^ 2) := by
      exact_mod_cast key
    refine key'.trans ?_
    rw [hA2, hB2]
    gcongr
  calc (P + Q) ^ 6 ≤ (κ * (A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ))) ^ 6 :=
        pow_le_pow_left₀ zero_le hsum 6
    _ = c * ((A ^ (1 / 2 : ℝ) + B ^ (1 / 2 : ℝ)) ^ 2) ^ 3 := by
        rw [mul_pow, hκ]
        ring
    _ ≤ c * (2 * Z) ^ 3 := by
        gcongr
    _ = c * (8 * Z ^ 3) := by ring

/-! ### The main estimate -/

theorem pairResponse_sixth (K : ℝ × ℝ → ℂ) (hK1 : Integrable K) (hK2 : MemLp K 2) :
    ∫⁻ lam, ‖pairResponse K lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (32 * Real.pi ^ 2) * (∫⁻ q, ‖K q‖ₑ ^ 2) ^ 3 := by
  -- integrability and `L²` membership of the two one-sided kernels
  have hstarK : Integrable (fun q => star (K q)) := by
    refine hK1.norm.mono' hK1.aestronglyMeasurable.star (Filter.Eventually.of_forall (fun q => ?_))
    simp
  have hF1 : Integrable (halfPlane.indicator (fun p => K (phiMap p))) :=
    ((phiMap_measurePreserving.integrable_comp_emb phiMap_measurableEmbedding).2 hK1).indicator
      measurableSet_halfPlane
  have hF2 : MemLp (halfPlane.indicator (fun p => K (phiMap p))) 2 :=
    (hK2.comp_measurePreserving phiMap_measurePreserving).indicator
      measurableSet_halfPlane.nullMeasurableSet
  have hG1 : Integrable (halfPlane.indicator (fun p => star (K (psiMap p)))) :=
    ((psiMap_measurePreserving.integrable_comp_emb psiMap_measurableEmbedding).2 hstarK).indicator
      measurableSet_halfPlane
  have hG2 : MemLp (halfPlane.indicator (fun p => star (K (psiMap p)))) 2 :=
    ((hK2.star).comp_measurePreserving psiMap_measurePreserving).indicator
      measurableSet_halfPlane.nullMeasurableSet
  -- the decomposition of the pair response into the two one-sided responses
  have hsplit : ∀ lam, pairResponse K lam =
      halfResponse (halfPlane.indicator (fun p => K (phiMap p))) lam +
        star (halfResponse (halfPlane.indicator (fun p => star (K (psiMap p)))) lam) := by
    intro lam
    rw [pairResponse_split hK1 lam, upper_piece, lower_piece, halfResponse_indicator,
      halfResponse_indicator]
  have hR : pairResponse K = fun lam =>
      halfResponse (halfPlane.indicator (fun p => K (phiMap p))) lam +
        star (halfResponse (halfPlane.indicator (fun p => star (K (psiMap p)))) lam) :=
    funext hsplit
  have hca := halfResponse_continuous hF1
  have hcb : Continuous (fun lam =>
      star (halfResponse (halfPlane.indicator (fun p => star (K (psiMap p)))) lam)) :=
    (halfResponse_continuous hG1).star
  have hcR : Continuous (pairResponse K) := by
    rw [hR]
    exact hca.add hcb
  -- the sixth-moment bounds of the two pieces
  have hA := halfResponse_sixth (halfPlane.indicator (fun p => K (phiMap p))) hF1 hF2
  rw [lintegral_upper_comp K] at hA
  have hB := halfResponse_sixth (halfPlane.indicator (fun p => star (K (psiMap p)))) hG1 hG2
  rw [lintegral_lower_comp K] at hB
  have hst : ∀ z : ℂ, ‖star z‖ₑ = ‖z‖ₑ := fun z => by simp
  have hB' : ∫⁻ lam, ‖star (halfResponse (halfPlane.indicator
      (fun p => star (K (psiMap p)))) lam)‖ₑ ^ 6 ≤ ENNReal.ofReal (4 * Real.pi ^ 2) *
      (∫⁻ q, lowerSet.indicator (fun q => ‖K q‖ₑ ^ 2) q) ^ 3 := by
    simp only [hst]
    exact hB
  -- finiteness of the total mass
  have hZ : (∫⁻ q, ‖K q‖ₑ ^ 2) ≠ ⊤ := by
    have h := hK2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hK2.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    exact h.ne
  -- Minkowski in `L⁶` and the final algebra
  have hPa := eLpNorm_six_pow (μ := (volume : Measure (ℝ × ℝ × ℝ))) hca.aestronglyMeasurable
  have hQb := eLpNorm_six_pow (μ := (volume : Measure (ℝ × ℝ × ℝ))) hcb.aestronglyMeasurable
  have hmink : eLpNorm (pairResponse K) 6 volume ≤
      eLpNorm (halfResponse (halfPlane.indicator (fun p => K (phiMap p)))) 6 volume +
        eLpNorm (fun lam => star (halfResponse (halfPlane.indicator
          (fun p => star (K (psiMap p)))) lam)) 6 volume := by
    rw [hR]
    exact eLpNorm_add_le (by norm_num)
  have hfin := alg_six (c := ENNReal.ofReal (4 * Real.pi ^ 2))
    (P := eLpNorm (halfResponse (halfPlane.indicator (fun p => K (phiMap p)))) 6 volume)
    (Q := eLpNorm (fun lam => star (halfResponse (halfPlane.indicator
      (fun p => star (K (psiMap p)))) lam)) 6 volume)
    (by rw [hPa]; exact hA) (by rw [hQb]; exact hB') (mass_split K) hZ
  have hc8 : ENNReal.ofReal (32 * Real.pi ^ 2) = ENNReal.ofReal (4 * Real.pi ^ 2) * 8 := by
    rw [show (32 : ℝ) * Real.pi ^ 2 = (4 * Real.pi ^ 2) * 8 by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  calc ∫⁻ lam, ‖pairResponse K lam‖ₑ ^ 6
      = eLpNorm (pairResponse K) 6 volume ^ 6 :=
        (eLpNorm_six_pow (μ := (volume : Measure (ℝ × ℝ × ℝ))) hcR.aestronglyMeasurable).symm
    _ ≤ (eLpNorm (halfResponse (halfPlane.indicator (fun p => K (phiMap p)))) 6 volume +
        eLpNorm (fun lam => star (halfResponse (halfPlane.indicator
          (fun p => star (K (psiMap p)))) lam)) 6 volume) ^ 6 :=
        pow_le_pow_left₀ zero_le hmink 6
    _ ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * (8 * (∫⁻ q, ‖K q‖ₑ ^ 2) ^ 3) := hfin
    _ = ENNReal.ofReal (32 * Real.pi ^ 2) * (∫⁻ q, ‖K q‖ₑ ^ 2) ^ 3 := by
        rw [hc8]
        ring

end GwExponent
