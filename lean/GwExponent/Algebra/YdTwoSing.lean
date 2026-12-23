-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YdWbasic

/-!
# Part Yd, package YdTwoSing: two square-root singularities give a logarithm

Statement (`yd_two_sing`): for `R > 0` and `b ≠ c`,
`∫_{[b-R, b+R]} |v - b|^{-1/2} |v - c|^{-1/2} dv ≤ 8 + 4 log(1 + 2R/|c - b|)`.
Source: none in the note (replaces Young's inequality `L^{4/3} * L^{4/3} ⊂ L²` of EXTENSION.md sect. C by a
pointwise logarithmic bound; brief option "bound `W` near its two log singularities"). Checked numerically
(`yd_check.py`, last block: e.g. `b = 0, c = 10⁻³, R = 4`: integral `22.5 ≤ 43.9`).

Proof plan. Put `δ = |c - b| > 0`.
1. Pointwise on `Icc (b - R) (b + R)`, the integrand `ofReal (1/√|v-b|) * ofReal (1/√|v-c|)` is at most
   `A v + B v + C v` with
   `A = indicator {v | |v - b| < δ/2} (ofReal (√(2/δ)) * ofReal (1/√|v - b|))`,
   `B = indicator {v | |v - c| < δ/2} (ofReal (√(2/δ)) * ofReal (1/√|v - c|))`,
   `C = indicator {v | δ/2 ≤ |v - b| ∧ |v - b| ≤ R} (ofReal (√3) * ofReal (1/|v - b|))`.
   Case analysis: if `|v - b| < δ/2` then `|v - c| ≥ δ/2` (triangle inequality), so `1/√|v-c| ≤ √(2/δ)`
   (`Real.sqrt_le_sqrt`, `one_div_le_one_div_of_le`); symmetric if `|v - c| < δ/2`; otherwise both `≥ δ/2`,
   `|v - b| ≤ |v - c| + δ ≤ 3 |v - c|`, so `1/√|v - c| ≤ √3/√|v - b|` and the product is `≤ √3/|v - b|`
   (`Real.mul_self_sqrt`). Combine with `← ENNReal.ofReal_mul` and `ENNReal.ofReal_le_ofReal`.
2. Integrate (`lintegral_mono`, `lintegral_add_left`/`lintegral_add_le`, `lintegral_indicator` with measurable
   sets, `lintegral_const_mul'`):
   `∫ A ≤ √(2/δ) · 4√(δ/2) = 4` (`yd_inv_sqrt_sym b (δ/2)`, `{|v-b| < δ/2} ⊆ Icc (b - δ/2) (b + δ/2)`,
   `setLIntegral_mono_set`/`lintegral_mono_set`); `∫ B ≤ 4` likewise with centre `c`;
   `∫ C ≤ √3 · 2 log(2R/δ)` by `yd_log_annulus b (δ/2) R` if `δ/2 ≤ R`, and `C = 0` otherwise.
3. Arithmetic: `√3 · 2 ≤ 4` (`√3 ≤ 2`), `log (2R/δ) ≤ log (1 + 2R/δ)` (`Real.log_le_log`), `log (1 + 2R/δ) ≥ 0`;
   sum `≤ 8 + 4 log(1 + 2R/δ)`; `ENNReal.ofReal_add`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwExponent.Algebra

/-- `1/√x ≤ √(2/δ)` once `x ≥ δ/2`. -/
private lemma yd_ts_inv_sqrt_le {x δ : ℝ} (hδ : 0 < δ) (hx : δ / 2 ≤ x) :
    1 / Real.sqrt x ≤ Real.sqrt (2 / δ) := by
  have h1 : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (δ / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  calc 1 / Real.sqrt x ≤ 1 / Real.sqrt (δ / 2) := one_div_le_one_div_of_le h1 h2
    _ = Real.sqrt (2 / δ) := by
      rw [one_div, ← Real.sqrt_inv, inv_div]

/-- Product bound in the far region: `1/√x * 1/√y ≤ √3 / x` when `x ≤ 3 y`, `0 < x`, `0 < y`. -/
private lemma yd_ts_far {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ 3 * y) :
    1 / Real.sqrt x * (1 / Real.sqrt y) ≤ Real.sqrt 3 * (1 / x) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hle : Real.sqrt x ≤ Real.sqrt 3 * Real.sqrt y := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hxy
  rw [div_mul_div_comm, one_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hle hsx.le]

/-- Near region: an integrand bounded by `√(2/δ) / √|v - m|` on a set inside `|v - m| < δ/2`
has integral `≤ 4`. -/
private lemma yd_ts_near (m δ : ℝ) (hδ : 0 < δ) (S : Set ℝ) (hsub : ∀ v ∈ S, |v - m| < δ / 2)
    (g : ℝ → ℝ≥0∞) (hS : MeasurableSet S)
    (hg : ∀ v ∈ S, g v ≤ ENNReal.ofReal (Real.sqrt (2 / δ)) *
      ENNReal.ofReal (1 / Real.sqrt |v - m|)) :
    ∫⁻ v in S, g v ≤ ENNReal.ofReal 4 := by
  calc ∫⁻ v in S, g v
      ≤ ∫⁻ v in S, ENNReal.ofReal (Real.sqrt (2 / δ)) *
          ENNReal.ofReal (1 / Real.sqrt |v - m|) := setLIntegral_mono' hS hg
    _ = ENNReal.ofReal (Real.sqrt (2 / δ)) * ∫⁻ v in S, ENNReal.ofReal (1 / Real.sqrt |v - m|) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt (2 / δ)) * ENNReal.ofReal (4 * Real.sqrt (δ / 2)) := by
        gcongr
        calc ∫⁻ v in S, ENNReal.ofReal (1 / Real.sqrt |v - m|)
            ≤ ∫⁻ v in Icc (m - δ / 2) (m + δ / 2), ENNReal.ofReal (1 / Real.sqrt |v - m|) :=
              lintegral_mono_set (fun v hv => by
                obtain ⟨h1, h2⟩ := abs_le.1 (hsub v hv).le
                exact mem_Icc.2 ⟨by linarith, by linarith⟩)
          _ ≤ _ := yd_inv_sqrt_sym m (δ / 2) (by positivity)
    _ = ENNReal.ofReal 4 := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        have : Real.sqrt (2 / δ) * Real.sqrt (δ / 2) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show 2 / δ * (δ / 2) = 1 by field_simp]; simp
        calc Real.sqrt (2 / δ) * (4 * Real.sqrt (δ / 2))
            = 4 * (Real.sqrt (2 / δ) * Real.sqrt (δ / 2)) := by ring
          _ = 4 := by rw [this]; ring

/-- Far region: the integral over `{δ/2 ≤ |v-b|, |v-b| ≤ R, δ/2 ≤ |v-c|}` is `≤ √3 · 2 log(2R/δ)`. -/
private lemma yd_ts_far_int (b c R : ℝ) (hbc : b ≠ c) :
    ∫⁻ v in {v : ℝ | |c - b| / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ |c - b| / 2 ≤ |v - c|},
        ENNReal.ofReal (1 / Real.sqrt |v - b|) * ENNReal.ofReal (1 / Real.sqrt |v - c|) ≤
      ENNReal.ofReal (Real.sqrt 3 * (2 * Real.log (2 * R / |c - b|))) := by
  have hδ : 0 < |c - b| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hbc))
  set δ : ℝ := |c - b| with hδdef
  have hmb : Measurable (fun v : ℝ => |v - b|) := by fun_prop
  have hmc : Measurable (fun v : ℝ => |v - c|) := by fun_prop
  have hm3 : MeasurableSet {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|} :=
    (measurableSet_le measurable_const hmb).inter
      ((measurableSet_le hmb measurable_const).inter
        (measurableSet_le measurable_const hmc))
  by_cases hRδ : δ / 2 ≤ R
  · calc _ ≤ ∫⁻ v in {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|},
          ENNReal.ofReal (Real.sqrt 3) * ENNReal.ofReal (1 / |v - b|) := by
          refine setLIntegral_mono' hm3 (fun v hv => ?_)
          obtain ⟨h1, _, h3⟩ := hv
          have hb : 0 < |v - b| := lt_of_lt_of_le (by positivity) h1
          have hc : 0 < |v - c| := lt_of_lt_of_le (by positivity) h3
          have hle : |v - b| ≤ 3 * |v - c| := by
            have : |v - b| ≤ |v - c| + |c - b| := by
              calc |v - b| = |(v - c) + (c - b)| := by ring_nf
                _ ≤ _ := abs_add_le _ _
            linarith
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (yd_ts_far hb hc hle)
      _ = ENNReal.ofReal (Real.sqrt 3) *
            ∫⁻ v in {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|},
              ENNReal.ofReal (1 / |v - b|) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.sqrt 3) * ENNReal.ofReal (2 * Real.log (R / (δ / 2))) := by
          gcongr
          refine le_trans (lintegral_mono_set (fun v hv => ?_))
            (yd_log_annulus b (δ / 2) R (by positivity) hRδ)
          exact ⟨hv.1, hv.2.1⟩
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            show R / (δ / 2) = 2 * R / δ by field_simp]
  · have : {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact absurd (h1.trans h2) hRδ
    rw [this]; simp

/-- Two square-root singularities at distance `δ = |c - b|`: the integral is `≤ 8 + 4 log(1 + 2R/δ)`. -/
theorem yd_two_sing (b c R : ℝ) (hR : 0 < R) (hbc : b ≠ c) :
    ∫⁻ v in Icc (b - R) (b + R),
        ENNReal.ofReal (1 / Real.sqrt |v - b|) * ENNReal.ofReal (1 / Real.sqrt |v - c|) ≤
      ENNReal.ofReal (8 + 4 * Real.log (1 + 2 * R / |c - b|)) := by
  have hδ : 0 < |c - b| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hbc))
  have hC := yd_ts_far_int b c R hbc
  set δ : ℝ := |c - b| with hδdef
  set f : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (1 / Real.sqrt |v - b|) * ENNReal.ofReal (1 / Real.sqrt |v - c|) with hf
  have hmb : Measurable (fun v : ℝ => |v - b|) := by fun_prop
  have hmc : Measurable (fun v : ℝ => |v - c|) := by fun_prop
  have hm1 : MeasurableSet {v : ℝ | |v - b| < δ / 2} := measurableSet_lt hmb measurable_const
  have hm2 : MeasurableSet {v : ℝ | |v - c| < δ / 2} := measurableSet_lt hmc measurable_const
  have hcover : Icc (b - R) (b + R) ⊆ {v : ℝ | |v - b| < δ / 2} ∪ {v : ℝ | |v - c| < δ / 2} ∪
      {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|} := by
    intro v hv
    rw [mem_Icc] at hv
    have hvR : |v - b| ≤ R := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    by_cases h1 : |v - b| < δ / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : |v - c| < δ / 2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_lt.1 h1, hvR, not_lt.1 h2⟩
  have htri : ∀ v : ℝ, δ ≤ |v - b| + |v - c| := fun v => by
    calc δ = |(v - b) - (v - c)| := by rw [hδdef]; ring_nf
      _ ≤ |v - b| + |v - c| := abs_sub _ _
  have hA : ∫⁻ v in {v : ℝ | |v - b| < δ / 2}, f v ≤ ENNReal.ofReal 4 := by
    refine yd_ts_near b δ hδ _ (fun v hv => hv) f hm1 (fun v hv => ?_)
    have hv' : δ / 2 ≤ |v - c| := by have := htri v; have : |v - b| < δ / 2 := hv; linarith
    simp only [hf]
    rw [mul_comm]
    gcongr
    exact yd_ts_inv_sqrt_le hδ hv'
  have hB : ∫⁻ v in {v : ℝ | |v - c| < δ / 2}, f v ≤ ENNReal.ofReal 4 := by
    refine yd_ts_near c δ hδ _ (fun v hv => hv) f hm2 (fun v hv => ?_)
    have hv' : δ / 2 ≤ |v - b| := by have := htri v; have : |v - c| < δ / 2 := hv; linarith
    simp only [hf]
    gcongr
    exact yd_ts_inv_sqrt_le hδ hv'
  have hsplit : ∫⁻ v in Icc (b - R) (b + R), f v ≤
      ((∫⁻ v in {v : ℝ | |v - b| < δ / 2}, f v) + ∫⁻ v in {v : ℝ | |v - c| < δ / 2}, f v) +
        ∫⁻ v in {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|}, f v := by
    refine (lintegral_mono_set hcover).trans ?_
    refine (lintegral_union_le (μ := volume) f _ _).trans ?_
    exact add_le_add_left (lintegral_union_le (μ := volume) f _ _) _
  -- arithmetic
  have h2R : 0 < 2 * R / δ := by positivity
  have hlogle : Real.log (2 * R / δ) ≤ Real.log (1 + 2 * R / δ) :=
    Real.log_le_log h2R (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + 2 * R / δ) := Real.log_nonneg (by linarith)
  have hs3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hC' : ∫⁻ v in {v : ℝ | δ / 2 ≤ |v - b| ∧ |v - b| ≤ R ∧ δ / 2 ≤ |v - c|}, f v ≤
      ENNReal.ofReal (4 * Real.log (1 + 2 * R / δ)) := by
    refine hC.trans (ENNReal.ofReal_le_ofReal ?_)
    by_cases hneg : Real.log (2 * R / δ) < 0
    · nlinarith [Real.sqrt_nonneg 3]
    · push Not at hneg
      nlinarith [Real.sqrt_nonneg 3]
  calc ∫⁻ v in Icc (b - R) (b + R), f v
      ≤ _ := hsplit
    _ ≤ (ENNReal.ofReal 4 + ENNReal.ofReal 4) + ENNReal.ofReal (4 * Real.log (1 + 2 * R / δ)) := by
        gcongr
    _ = ENNReal.ofReal (8 + 4 * Real.log (1 + 2 * R / δ)) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        norm_num

end GwExponent.Algebra
