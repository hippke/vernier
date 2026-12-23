-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: the Hoelder step for a [0,1]-valued test (package `XpHolder`)

Source: `TREESHARED.md` Lemma TIL proof ("Hoelder, independence"), `CROSSCORR.md` sect. 2 Step 2
(`E₀[L G] ≤ (E₀ G)^(1-1/λ) (E₀ L^λ)^(1/λ)` for `0 ≤ G ≤ 1`).

* `xp_holder_bound`: for a probability measure `ν`, measurable `0 ≤ G ≤ 1`, measurable `Φ ≥ 0` with
  `Φ^lam` integrable and `lam > 1`:  `∫ G Φ ≤ (∫ G)^(1 - 1/lam) (∫ Φ^lam)^(1/lam)`.
  Plan: `p := lam/(lam-1)`, `q := lam`, `Real.HolderConjugate p q` (`Real.HolderConjugate.conjExponent` or by
  `constructor`/`field_simp`). `integral_mul_le_Lp_mul_Lq_of_nonneg` (Integral/Bochner/Basic.lean) with
  `MemLp G (ofReal p)` (bounded measurable on a finite measure: `MemLp.of_bound`) and `MemLp Φ (ofReal lam)`
  (from integrability of `Φ^lam`: `integrable_norm_rpow_iff` / `memLp_of_integrable_rpow`-type lemma; `‖Φ‖ = Φ`).
  Then `(∫ G^p)^(1/p) ≤ (∫ G)^(1/p)`: pointwise `G^p ≤ G` for `G ∈ [0,1]`, `p ≥ 1`
  (`Real.rpow_le_self_of_le_one`-type lemma, or `Real.rpow_le_rpow_of_exponent_ge`), `integral_mono`,
  `Real.rpow_le_rpow` (exponent `1/p ≥ 0`); finally `1/p = 1 - 1/lam` (`field_simp`).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem xp_holder_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (G Φ : Ω → ℝ) (hG : Measurable G) (hG0 : ∀ y, 0 ≤ G y) (hG1 : ∀ y, G y ≤ 1)
    (hΦ : Measurable Φ) (hΦ0 : ∀ y, 0 ≤ Φ y) {lam : ℝ} (hlam : 1 < lam)
    (hΦi : Integrable (fun y => Φ y ^ lam) ν) :
    ∫ y, G y * Φ y ∂ν ≤ (∫ y, G y ∂ν) ^ (1 - 1 / lam) * (∫ y, Φ y ^ lam ∂ν) ^ (1 / lam) := by
  have hl0 : 0 < lam := by linarith
  have hl1 : 0 < lam - 1 := by linarith
  have hpq : (lam / (lam - 1)).HolderConjugate lam :=
    Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hl1]; linarith, by field_simp; ring⟩
  set p : ℝ := lam / (lam - 1) with hp
  have hp1 : 1 ≤ p := (Real.holderConjugate_iff.mp hpq).1.le
  have hGp : MemLp G (ENNReal.ofReal p) ν :=
    MemLp.of_bound hG.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (hG0 y)]; exact hG1 y)
  have hΦp : MemLp Φ (ENNReal.ofReal lam) ν := by
    rw [← integrable_norm_rpow_iff hΦ.aestronglyMeasurable
      (by simpa using hl0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hl0.le]
    simpa [Real.norm_of_nonneg (hΦ0 _)] using hΦi
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Filter.Eventually.of_forall hG0)
    (Filter.Eventually.of_forall hΦ0) hGp hΦp
  refine h.trans ?_
  have hGint : Integrable G ν := hGp |> fun _ => Integrable.of_bound hG.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hG0 y)]; exact hG1 y)
  have hle : ∫ y, G y ^ p ∂ν ≤ ∫ y, G y ∂ν := by
    refine integral_mono ?_ hGint fun y => ?_
    · exact Integrable.of_bound (hG.pow_const p).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG0 y) _)]
          exact Real.rpow_le_one (hG0 y) (hG1 y) (by linarith))
    · exact Real.rpow_le_self_of_le_one (hG0 y) (hG1 y) hp1
  have hexp : 1 / p = 1 - 1 / lam := by rw [hp]; field_simp
  rw [← hexp]
  gcongr
  · exact Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hΦ0 y) _) _
  · exact integral_nonneg fun y => Real.rpow_nonneg (hG0 y) _

end GwExponent.Algebra
