-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxLatPower
import GwPaper.YwBoxAvg
import GwPaper.YwDigitLaw

/-!
# Yx: box-prior power of the digital GW test (package)

If `Bc` has lattice gap `Δ = boolAlt m h Bc - boolNull Bc > 0`, `τ ≤ α₀ + Δ/2 - yoLabelErr h (1/S)`, `T < R τ` and
`c = R/(4(Rτ - T)²) ≤ 1`, then the digital test accepts under the uniform BOX prior (Gaussian amplitude `√π 2^q h`) with
probability at least `(Δ/2)(1 - c) - yxErr`.

Proof plan. `F = dAcc m b hG (yxTest ..)` is continuous (`yw_dAcc_continuous`), hence measurable, and `|F| ≤ 1`
(`0 ≤ accR ≤ 1`: `yw_accR_mem`; `gShift` is a probability measure: `integral_nonneg`, `integral_mono` against the
constant `1`, `integral_const`, `measureReal_univ_eq_one`). `yw_box_cells`: `dAltBox = ⨍_{δ ∈ cell} G δ`,
`G δ = (1/N) ∑_θ F (labelR θ + δ)`. Pointwise bound for `δ ∈ cell`: good labels
`Θ_g = {θ | α₀ + Δ/2 ≤ P_lat θ}` (`P_lat θ = expect (prodLaw (chirpMean m h θ)) (accR Bc ∘ bBits)`); on `Θ_g`:
`F ≥ 1 - c - yxErr` (`yx_lat_power`: `τ ≤ P_lat θ - yoLabelErr`), elsewhere `F ≥ -yxErr` (`yx_dAcc_lower`).
`#Θ_g ≥ (Δ/2) N` by `yo_main_good_fraction` with `G θ = P_lat θ - α₀ ≤ 1` and `∑_θ G θ = N Δ`
(`boolAlt = mixExpect = (∑_θ P_lat θ)/N`: `boolAlt`, `mixExpect`; `boolNull = expect nullLaw ..`; `N = card (Label m) > 0`
for `m ≥ 1`). So `G δ ≥ (#Θ_g/N)(1 - c) - yxErr ≥ (Δ/2)(1 - c) - yxErr` (`Finset.sum_filter_add_sum_filter_not`,
`1 - c ≥ 0`). Average over `cell`: `G` is continuous (finite sum of continuous), bounded, so integrable on `cell`
(finite measure: `volume cell = 1`); `MeasureTheory.setAverage_eq`, `setIntegral_mono_on`/`setIntegral_ge_of_const_le`
with `measurableSet` of the product of `Ico`s; `setAverage_const`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private instance yxbp_prob {ι : Type*} [Fintype ι] (v : ι → ℝ) : IsProbabilityMeasure (gShift v) := by
  unfold gShift gNull; infer_instance

private lemma yxbp_cell_meas : MeasurableSet cell := by
  unfold cell
  exact measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)

private lemma yxbp_cell_vol : volume cell = 1 := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ico]

private theorem yxbp_expect_mem {m : ℕ} (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2) (f : (CIdx m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ expect (prodLaw a) f ∧ expect (prodLaw a) f ≤ 1 := by
  have hpos : ∀ x, 0 < prodLaw a x := fun x =>
    yo_prodLaw_pos a (fun j => lt_of_le_of_lt (ha j) (by norm_num)) x
  unfold expect
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hpos x).le (hf x).1
  · calc ∑ x, prodLaw a x * f x ≤ ∑ x, prodLaw a x :=
          Finset.sum_le_sum fun x _ => by nlinarith [hpos x, (hf x).2]
      _ = 1 := yo_prodLaw_sum a

theorem yx_box_power (m b q S R T r : ℕ) (hm : 1 ≤ m) (hS : 1 ≤ S) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) {h : ℝ} (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (hΔ : 0 < boolAlt m h Bc - boolNull (m := m) Bc) {τ : ℝ}
    (hτ : τ ≤ boolNull (m := m) Bc + (boolAlt m h Bc - boolNull (m := m) Bc) / 2 - yoLabelErr h (1 / (S : ℝ)))
    (hT : (T : ℝ) < R * τ) (hc : yxCheb R (R * τ - T) ≤ 1) :
    (boolAlt m h Bc - boolNull (m := m) Bc) / 2 * (1 - yxCheb R (R * τ - T)) - yxErr m q S R r h ≤
      dAltBox m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc) := by
  classical
  have hh' : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 * 2 ^ q := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  set f : (CIdx m → Bool) → ℝ := fun w => accR Bc (bBits w) with hf
  have hf01 : ∀ w, 0 ≤ f w ∧ f w ≤ 1 := fun w => yw_accR_mem Bc _
  set P : Label m → ℝ := fun θ => expect (prodLaw (chirpMean m h θ)) f with hP
  set α₀ : ℝ := boolNull (m := m) Bc with hα
  set Δ : ℝ := boolAlt m h Bc - α₀ with hΔdef
  set c : ℝ := yxCheb R (R * τ - T) with hcdef
  set E : ℝ := yxErr m q S R r h with hE
  set N : ℝ := (Fintype.card (Label m) : ℝ) with hN
  have : Nonempty (Label m) := ⟨(⟨0, hm⟩, ⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hc0 : 0 ≤ c := by
    rw [hcdef]; unfold yxCheb; positivity
  have hPmem : ∀ θ, 0 ≤ P θ ∧ P θ ≤ 1 := fun θ =>
    yxbp_expect_mem _ (fun j => yo_chirp_abs_le_half m h0 hh' θ j) f hf01
  have hα0 : 0 ≤ α₀ := by
    have := (yxbp_expect_mem (m := m) (fun _ => (0 : ℝ)) (fun j => by simp) f hf01).1
    exact this
  have hsum : Δ * N = ∑ θ, (P θ - α₀) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : boolAlt m h Bc = (∑ θ, P θ) / N := rfl
    rw [hΔdef, this]
    field_simp
    ring
  have hgood := yo_main_good_fraction (fun θ => P θ - α₀) (fun θ => by linarith [(hPmem θ).2]) hΔ
    (by rw [← hN]; linarith)
  set Gd : Finset (Label m) := Finset.univ.filter (fun θ => Δ / 2 ≤ P θ - α₀) with hGd
  -- pointwise bound on the cell
  set F : ℝ × ℝ × ℝ → ℝ := dAcc m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc) with hF
  have hFc : Continuous F := yw_dAcc_continuous _ _ _ _
  have hFb : ∀ θ, |F θ| ≤ 1 := by
    intro θ
    have := norm_integral_le_of_norm_le_const
      (μ := gShift (chirpMeanR m (Real.sqrt Real.pi * 2 ^ q * h) θ))
      (f := fun y => accR (yxTest m b q S R T r Bc) (dBits (digitVec b y))) (C := 1)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (yw_accR_mem _ _).1]; exact (yw_accR_mem _ _).2)
    simpa [hF, dAcc, Measure.real] using this
  have hpt : ∀ δ ∈ cell, Δ / 2 * (1 - c) - E ≤ (∑ θ : Label m, F (labelR θ + δ)) / N := by
    intro δ hδ
    have hlow : ∀ θ : Label m, -E + (if θ ∈ Gd then (1 - c) else 0) ≤ F (labelR θ + δ) := by
      intro θ
      by_cases hg : θ ∈ Gd
      · rw [if_pos hg]
        have hg' : Δ / 2 ≤ P θ - α₀ := (Finset.mem_filter.mp hg).2
        have := yx_lat_power m b q S R T r hm hS hK Bc hB h0 hh θ δ hδ (τ := τ) (by
          have : τ ≤ P θ - yoLabelErr h (1 / (S : ℝ)) := by linarith
          exact this) hT
        linarith
      · rw [if_neg hg]
        have := yx_dAcc_lower m b q S R T r hm hK Bc hB h0 hh (labelR θ + δ)
        linarith
    have h1 : ∑ θ : Label m, (-E + (if θ ∈ Gd then (1 - c) else 0)) ≤ ∑ θ : Label m, F (labelR θ + δ) :=
      Finset.sum_le_sum fun θ _ => hlow θ
    have h2 : ∑ θ : Label m, (-E + (if θ ∈ Gd then (1 - c) else 0)) = -E * N + (Gd.card : ℝ) * (1 - c) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp [hN]
        ring
    have h3 : Δ / 2 * N * (1 - c) ≤ (Gd.card : ℝ) * (1 - c) :=
      mul_le_mul_of_nonneg_right hgood (by linarith)
    rw [le_div_iff₀ hNpos]
    have hgood' : Δ / 2 * N ≤ (Gd.card : ℝ) := hgood
    nlinarith
  -- average over the cell
  have hv : volume cell ≠ ⊤ := by rw [yxbp_cell_vol]; exact ENNReal.one_ne_top
  have hvr : volume.real cell = 1 := by simp [Measure.real, yxbp_cell_vol]
  have hint : IntegrableOn (fun δ => (∑ θ : Label m, F (labelR θ + δ)) / (Fintype.card (Label m) : ℝ)) cell := by
    refine Integrable.div_const ?_ _
    refine integrable_finsetSum _ fun θ _ => ?_
    exact Measure.integrableOn_of_bounded hv
      (hFc.measurable.comp (measurable_const_add _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hFb _)
  unfold dAltBox
  rw [← hF, yw_box_cells m hm F hFc.measurable ⟨1, hFb⟩, setAverage_eq, hvr, inv_one, one_smul]
  have := setIntegral_mono_on (integrableOn_const hv) hint yxbp_cell_meas hpt
  rw [setIntegral_const, hvr] at this
  simpa using this

end GwPaper.Yw
