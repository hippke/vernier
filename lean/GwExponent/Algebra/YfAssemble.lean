-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic

/-!
# Part Yf, package `YfAssemble`: from a pointwise comparison to the `L^{12/k}(yeBox L)` bound (generic)

Source: brief step 5 (Minkowski in the form `(x + y)^q ≤ 2^{q-1}(x^q + y^q)`); `YfMain` docstring.

Statement. `yf_assemble`: for any `D, M : ℝ³ → ℂ`, `1 ≤ k ≤ 5`, `q = 12/k`, if
`‖D λ‖ ≤ ‖M λ‖ + √F (√B)^k c₃` on `yeBox L` and `∫⁻_{yeBox L} ‖M‖ₑ^q ≤ ofReal (B⁶ Mt) ofReal(F)^{6/k}`, then
`∫⁻_{yeBox L} ‖D‖ₑ^q ≤ ofReal (2^{q-1} (Mt + 8 L³ c₃^q) B⁶) · ofReal(F)^{6/k}`.
No measurability of `D` or `M` is needed (`lintegral_mono_ae`, `lintegral_const_mul'`, `lintegral_add_right` with a constant).

Plan. Put `q = 12/k` (`1 ≤ q`: `le_div_iff₀`, `k ≤ 5`), `E = √F ((√B)^k c₃) ≥ 0`.
1. `lintegral_mono_ae` + `(ae_restrict_iff' (measurableSet_yeBox L)).2 (ae_of_all _ ...)`: for `λ ∈ box`,
   `‖D λ‖ₑ^q ≤ (‖M λ‖ₑ + ofReal E)^q` (`← ofReal_norm`, `← ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`,
   `ENNReal.rpow_le_rpow _ (by positivity)`).
2. `ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq` pointwise, `lintegral_mono`.
3. `lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)`,
   `lintegral_add_right _ measurable_const`, `setLIntegral_const`, `volume_yeBox (by linarith)`.
4. `ofReal E ^ q = ofReal (B⁶ c₃^q) · ofReal F ^ (6/k)`: `ENNReal.ofReal_rpow_of_nonneg`, `Real.mul_rpow`,
   `Real.sqrt_eq_rpow`, `← Real.rpow_mul`, `(1/2) (12/k) = 6/k`, `(√B^k)^{12/k} = B⁶` (`← Real.rpow_natCast`,
   `← Real.rpow_mul`, `field_simp`, `Real.rpow_natCast`, `pow_mul`, `Real.sq_sqrt`), `ENNReal.ofReal_mul`,
   `ENNReal.ofReal_rpow_of_nonneg`.
5. Collect: `(2 : ℝ≥0∞)^(q-1) = ofReal (2^(q-1))` (`ENNReal.ofReal_rpow_of_pos two_pos`, `ENNReal.ofReal_ofNat`);
   `← ENNReal.ofReal_mul`, `← ENNReal.ofReal_add`, `mul_add`, `add_mul`, `ring_nf`; finish with `le_of_eq` or `gcongr`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The constant summand to the power `12/k`: `(√F (√B^k c₃))^{12/k} = B⁶ c₃^{12/k} F^{6/k}`. -/
private lemma yf_const_rpow {k : ℕ} (hk1 : 1 ≤ k) {B F c₃ : ℝ} (hB : 0 < B) (hF : 0 ≤ F)
    (hc : 0 ≤ c₃) :
    (Real.sqrt F * (Real.sqrt B ^ k * c₃)) ^ ((12 : ℝ) / k) =
      B ^ 6 * c₃ ^ ((12 : ℝ) / k) * F ^ ((6 : ℝ) / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have h1 : (Real.sqrt F) ^ ((12 : ℝ) / k) = F ^ ((6 : ℝ) / k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hF]
    congr 1; ring
  have h2 : (Real.sqrt B ^ k) ^ ((12 : ℝ) / k) = B ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsB]
    have : (k : ℝ) * (12 / k) = ((2 : ℕ) : ℝ) * ((6 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, Real.rpow_mul hsB]
    simp only [Real.rpow_natCast]
    rw [Real.sq_sqrt hB.le]
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.mul_rpow (by positivity) hc, h1, h2]
  ring

theorem yf_assemble {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) {L B F c₃ Mt : ℝ} (hL : 1 ≤ L) (hB : 0 < B)
    (hF : 0 ≤ F) (hc : 0 ≤ c₃) (hMt : 0 ≤ Mt) (D M : ℝ × ℝ × ℝ → ℂ)
    (hpt : ∀ lam ∈ yeBox L, ‖D lam‖ ≤ ‖M lam‖ + Real.sqrt F * (Real.sqrt B ^ k * c₃))
    (hmain : ∫⁻ lam in yeBox L, ‖M lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal (B ^ 6 * Mt) * ENNReal.ofReal F ^ ((6 : ℝ) / k)) :
    ∫⁻ lam in yeBox L, ‖D lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal (2 ^ ((12 : ℝ) / k - 1) * (Mt + 8 * L ^ 3 * c₃ ^ ((12 : ℝ) / k)) * B ^ 6) *
        ENNReal.ofReal F ^ ((6 : ℝ) / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  set q : ℝ := (12 : ℝ) / k with hqdef
  have hq : 1 ≤ q := by rw [hqdef, le_div_iff₀ hk]; linarith
  have hq0 : 0 ≤ q := by linarith
  set E : ℝ := Real.sqrt F * (Real.sqrt B ^ k * c₃) with hE
  have hE0 : 0 ≤ E := by positivity
  have hEq : ENNReal.ofReal E ^ q =
      ENNReal.ofReal (B ^ 6 * c₃ ^ q) * ENNReal.ofReal F ^ ((6 : ℝ) / k) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hE0 hq0, hE, yf_const_rpow hk1 hB hF hc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hF (by positivity)]
  -- step 1 and 2: pointwise bound
  have step : ∫⁻ lam in yeBox L, ‖D lam‖ₑ ^ q ≤
      ∫⁻ lam in yeBox L, (2 : ℝ≥0∞) ^ (q - 1) * (‖M lam‖ₑ ^ q + ENNReal.ofReal E ^ q) := by
    apply lintegral_mono_ae
    refine (ae_restrict_iff' (measurableSet_yeBox L)).2 (ae_of_all _ fun lam hlam => ?_)
    have h1 : ‖D lam‖ₑ ≤ ‖M lam‖ₑ + ENNReal.ofReal E := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hE0]
      exact ENNReal.ofReal_le_ofReal (hpt lam hlam)
    calc ‖D lam‖ₑ ^ q ≤ (‖M lam‖ₑ + ENNReal.ofReal E) ^ q := ENNReal.rpow_le_rpow h1 hq0
      _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
  refine step.trans ?_
  have h2ne : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  rw [lintegral_const_mul' _ _ h2ne, lintegral_add_right _ measurable_const, setLIntegral_const,
    volume_yeBox (by linarith), hEq]
  have h2 : (2 : ℝ≥0∞) ^ (q - 1) = ENNReal.ofReal (2 ^ (q - 1)) := by
    have := ENNReal.ofReal_rpow_of_pos (p := q - 1) (two_pos (α := ℝ))
    rwa [ENNReal.ofReal_ofNat] at this
  have hL3 : 0 ≤ 8 * L ^ 3 := by positivity
  have hc3 : 0 ≤ c₃ ^ q := Real.rpow_nonneg hc _
  calc (2 : ℝ≥0∞) ^ (q - 1) * ((∫⁻ lam in yeBox L, ‖M lam‖ₑ ^ q) +
        ENNReal.ofReal (B ^ 6 * c₃ ^ q) * ENNReal.ofReal F ^ ((6 : ℝ) / k) *
          ENNReal.ofReal (8 * L ^ 3))
      ≤ (2 : ℝ≥0∞) ^ (q - 1) * (ENNReal.ofReal (B ^ 6 * Mt) * ENNReal.ofReal F ^ ((6 : ℝ) / k) +
        ENNReal.ofReal (B ^ 6 * c₃ ^ q) * ENNReal.ofReal F ^ ((6 : ℝ) / k) *
          ENNReal.ofReal (8 * L ^ 3)) := by gcongr
    _ = ENNReal.ofReal (2 ^ (q - 1) * (Mt + 8 * L ^ 3 * c₃ ^ q) * B ^ 6) *
          ENNReal.ofReal F ^ ((6 : ℝ) / k) := by
        rw [h2]
        have e : ENNReal.ofReal (2 ^ (q - 1) * (Mt + 8 * L ^ 3 * c₃ ^ q) * B ^ 6) =
            ENNReal.ofReal (2 ^ (q - 1)) * (ENNReal.ofReal (B ^ 6 * Mt) +
              ENNReal.ofReal (B ^ 6 * c₃ ^ q) * ENNReal.ofReal (8 * L ^ 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [e]; ring

end GwExponent.Algebra
