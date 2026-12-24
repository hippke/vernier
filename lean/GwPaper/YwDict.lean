-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: dictionary between the GW signal model and the chirp problem (package)

At span `T = m`, rate `B = m²` (times `t_l = m · ctime m l`), depth `D > 0`: the complex GW samples of
`gwSignal` (Footprint/Defs) at the physical parameter `λ` are exactly the chirp means at the real label
`θ = thetaOf m λ = (16 m λ₁, 8 m² λ₂, (8/3) m³ λ₃)` with Gaussian amplitude `hG = √κ √m / D` (real part on quadrature
`0`, imaginary part on quadrature `1`); `thetaOf m` maps the fixed physical box `[0,1/16) × [0,1/8) × [0,3/8)` onto
the label box `boxM m`, and uniform averages correspond.

Proof plan. `yw_gw_identity`: `Complex.ext`; `Complex.exp_mul_I`/`Complex.exp_re`, `Complex.exp_im` with a real
argument (`Complex.ofReal_*`), `dot3`, `cubicp`; the phases agree: `2π(λ₁ t + λ₂ t²/2 + λ₃ t³/6)` at `t = m x` equals
`cphaseR m (thetaOf m λ) l` (`ring`); amplitudes: `√κ/(D √(m²)) = (√κ √m / D)/√(m³)` (`Real.sqrt_sq`,
`Real.sqrt_mul_self`, `m ≥ 1`; `Real.sqrt (m^3) = m √m`). `yw_gwSignal_eq`: `congrArg U` and `funext` with
`yw_gw_identity`. `yw_thetaOf_box`: coordinatewise `16 m λ₁ ∈ [0, m) ↔ λ₁ ∈ [0, 1/16)` (`m > 0`;
`mul_lt_mul_left`, `div_le_iff`). `yw_box_avg_phys`: `thetaOf m` is the linear map `diag(16m, 8m², 8m³/3)`; the image
of `volume` restricted to `physBox` is `c · volume` restricted to `boxM m` (`Measure.map` of a product of
one-dimensional scalings: `Real.map_volume_mul_left` per coordinate, `Measure.map_prod_map`,
`Measure.volume_eq_prod`); `setAverage` is invariant under a constant factor (`MeasureTheory.setAverage_eq`,
`integral_map`, `smul` cancels in `⨍`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma yw_exp_cis (a : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) =
      ⟨Real.cos (2 * Real.pi * a), Real.sin (2 * Real.pi * a)⟩ := by
  have : (2 * Real.pi * Complex.I * (a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re _
  · exact Complex.exp_ofReal_mul_I_im _

private lemma yw_amp (m : ℕ) (hm : 1 ≤ m) (D κ : ℝ) :
    Real.sqrt κ / (D * Real.sqrt ((m : ℝ) ^ 2)) = gwAmp m D κ / Real.sqrt ((m : ℝ) ^ 3) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : Real.sqrt ((m : ℝ) ^ 2) = m := Real.sqrt_sq hm'.le
  have h3 : Real.sqrt ((m : ℝ) ^ 3) = m * Real.sqrt m := by
    rw [show ((m : ℝ) ^ 3) = (m : ℝ) ^ 2 * m by ring, Real.sqrt_mul (by positivity), h2]
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  rw [h2, h3]
  unfold gwAmp
  by_cases hD : D = 0
  · simp [hD]
  field_simp

private lemma yw_phase (m : ℕ) (lam : ℝ × ℝ × ℝ) (l : Fin (m ^ 3)) :
    2 * Real.pi * GwExponent.dot3 lam (GwExponent.cubicp (gwTimes m l)) = cphaseR m (thetaOf m lam) l := by
  unfold GwExponent.dot3 GwExponent.cubicp gwTimes cphaseR thetaOf
  simp only
  field_simp
  ring

theorem yw_gw_identity (m : ℕ) (hm : 1 ≤ m) {D κ : ℝ} (hD : 0 < D) (hκ : 0 ≤ κ) (lam : ℝ × ℝ × ℝ)
    (l : Fin (m ^ 3)) :
    gwVec (gwTimes m) ((m : ℝ) ^ 2) D κ lam l =
      ⟨chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 0), chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 1)⟩ := by
  unfold gwVec
  rw [yw_exp_cis, yw_phase, yw_amp m hm]
  apply Complex.ext <;> simp [chirpMeanR]

theorem yw_gwSignal_eq (m : ℕ) (hm : 1 ≤ m) {D κ : ℝ} (hD : 0 < D) (hκ : 0 ≤ κ) {d : ℕ}
    (U : (Fin (m ^ 3) → ℂ) →ₗ[ℝ] GwExponent.Sp d) (lam : ℝ × ℝ × ℝ) :
    GwExponent.gwSignal U (gwTimes m) ((m : ℝ) ^ 2) D κ lam =
      U (fun l => ⟨chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 0),
        chirpMeanR m (gwAmp m D κ) (thetaOf m lam) (l, 1)⟩) := by
  unfold GwExponent.gwSignal
  congr 1
  funext l
  exact yw_gw_identity m hm hD hκ lam l

theorem yw_gwTimes_step (m : ℕ) (hm : 1 ≤ m) (l l' : Fin (m ^ 3)) :
    gwTimes m l' - gwTimes m l = ((l' : ℝ) - (l : ℝ)) / (m : ℝ) ^ 2 ∧ |gwTimes m l| < (m : ℝ) / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · unfold gwTimes ctime
    field_simp
    ring
  · unfold gwTimes ctime
    have h1 : (l : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by exact_mod_cast l.2
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hp : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have hc : |((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 - 1 / 2| < 1 / 2 := by
      rw [abs_lt]
      constructor
      · have : 0 < ((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 := by positivity
        linarith
      · have : ((l : ℝ) + 1 / 2) / (m : ℝ) ^ 3 < 1 := by
          rw [div_lt_one hp]; linarith
        linarith
    rw [abs_mul, abs_of_pos hm']
    nlinarith

theorem yw_thetaOf_box (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ × ℝ) : lam ∈ physBox ↔ thetaOf m lam ∈ boxM m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h3 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  simp only [physBox, boxM, thetaOf, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

theorem yw_thetaOf_surj (m : ℕ) (hm : 1 ≤ m) (θ : ℝ × ℝ × ℝ) (hθ : θ ∈ boxM m) :
    ∃ lam ∈ physBox, thetaOf m lam = θ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(θ.1 / (16 * m), θ.2.1 / (8 * (m : ℝ) ^ 2), θ.2.2 / (8 / 3 * (m : ℝ) ^ 3)), ?_, ?_⟩
  · rw [yw_thetaOf_box m hm]
    convert hθ using 1
    simp only [thetaOf]
    ext <;> simp <;> field_simp
  · simp only [thetaOf]
    ext <;> simp <;> field_simp

private lemma yw_thetaOf_eq (m : ℕ) :
    thetaOf m = Prod.map (fun x : ℝ => (16 * (m : ℝ)) * x)
      (Prod.map (fun x : ℝ => (8 * (m : ℝ) ^ 2) * x) (fun x : ℝ => (8 / 3 * (m : ℝ) ^ 3) * x)) := by
  funext lam; rfl

private lemma yw_thetaOf_map (m : ℕ) (hm : 1 ≤ m) :
    Measure.map (thetaOf m) (volume : Measure (ℝ × ℝ × ℝ)) =
      (ENNReal.ofReal |(16 * (m : ℝ))⁻¹| * (ENNReal.ofReal |(8 * (m : ℝ) ^ 2)⁻¹| *
        ENNReal.ofReal |(8 / 3 * (m : ℝ) ^ 3)⁻¹|)) • (volume : Measure (ℝ × ℝ × ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmul : ∀ c : ℝ, Measurable (fun x : ℝ => c * x) := fun c => measurable_const.mul measurable_id
  have e1 : Measure.map (Prod.map (fun x : ℝ => (8 * (m : ℝ) ^ 2) * x) (fun x : ℝ => (8 / 3 * (m : ℝ) ^ 3) * x))
      (volume : Measure (ℝ × ℝ)) =
      (ENNReal.ofReal |(8 * (m : ℝ) ^ 2)⁻¹| * ENNReal.ofReal |(8 / 3 * (m : ℝ) ^ 3)⁻¹|) •
        (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod,
      ← Measure.map_prod_map _ _ (hmul _) (hmul _),
      Real.map_volume_mul_left (by positivity), Real.map_volume_mul_left (by positivity),
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [yw_thetaOf_eq, Measure.volume_eq_prod (α := ℝ) (β := ℝ × ℝ),
    ← Measure.map_prod_map _ _ (hmul _)
      ((hmul _).prodMap (hmul _)),
    Real.map_volume_mul_left (by positivity), ← Measure.volume_eq_prod, e1,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rfl

theorem yw_box_avg_phys (m : ℕ) (hm : 1 ≤ m) (F : ℝ × ℝ × ℝ → ℝ) (hF : Measurable F)
    (hb : ∃ C, ∀ θ, |F θ| ≤ C) :
    ⨍ lam in physBox, F (thetaOf m lam) = ⨍ θ in boxM m, F θ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hinj : Function.Injective (thetaOf m) := by
    intro a b h
    simp only [thetaOf, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := mul_left_cancel₀ (by positivity) h1
    have := mul_left_cancel₀ (by positivity) h2
    have := mul_left_cancel₀ (by positivity) h3
    ext <;> simp_all
  have hcont : Continuous (thetaOf m) := by
    unfold thetaOf; fun_prop
  have hE : MeasurableEmbedding (thetaOf m) := hcont.measurableEmbedding hinj
  have hpre : thetaOf m ⁻¹' boxM m = physBox := by
    ext lam; exact (yw_thetaOf_box m hm lam).symm
  have hmap := yw_thetaOf_map m hm
  generalize hc : (ENNReal.ofReal |(16 * (m : ℝ))⁻¹| * (ENNReal.ofReal |(8 * (m : ℝ) ^ 2)⁻¹| *
        ENNReal.ofReal |(8 / 3 * (m : ℝ) ^ 3)⁻¹|)) = c at hmap
  have hc0 : c ≠ 0 := by
    rw [← hc]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_) <;>
      exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (by positivity)))).ne'
  have hct : c ≠ ⊤ := by
    rw [← hc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hcr : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hct⟩
  have hI : ∫ lam in physBox, F (thetaOf m lam) = c.toReal • ∫ θ in boxM m, F θ := by
    rw [← hpre, ← hE.setIntegral_map, hmap, Measure.restrict_smul, integral_smul_measure]
  have hV : (volume : Measure (ℝ × ℝ × ℝ)).real physBox = c.toReal * (volume : Measure (ℝ × ℝ × ℝ)).real (boxM m) := by
    rw [← hpre]
    simp only [Measure.real]
    rw [← hE.map_apply, hmap]
    simp [ENNReal.toReal_mul]
  rw [setAverage_eq, setAverage_eq, hI, hV, mul_inv, smul_smul]
  congr 1
  field_simp

end GwPaper.Yw
