-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDuality
import GwExponent.Algebra.YaMain
import GwExponent.Algebra.YdMain

/-!
# Yh package: the fixed-`s` surface estimate `L²(yhQ) → L⁶`

Source: EXTENSION.md sect. C: "At fixed s the surface estimate in A with `g_surface(H) = sH³` gives a uniform `L² → L⁶`
bound." Statement: `∫ |yhExtS s g|⁶ ≤ 4π² (∫_{yhQ} |g|²)³`, uniformly in `s`.

Plan (about 120 lines):
1. Products: with `ν = volume.restrict yhQ`, `ya_ext_mul` twice gives
   `yhExtS s g λ ^ 3 = yeExtG (ν.prod (ν.prod ν)) Fs gs λ` with `Fs x = yhSurf s x.1 + (yhSurf s x.2.1 + yhSurf s x.2.2)`
   and `gs x = g x.1 * (g x.2.1 * g x.2.2)` (first the inner product `ℰg · ℰg = yeExtG (ν.prod ν) ...`, then `ℰg · that`;
   `pow_three`, integrability of the inner product: `hg1.mul_prod hg1`).
2. `‖z‖ₑ ^ 6 = ‖z ^ 3‖ₑ ^ 2` (`enorm_pow`, `← pow_mul`).
3. `ya_L2_of_density (ν.prod (ν.prod ν)) Fs _ (ENNReal.ofReal (4 * π²))` with `hdens`: `lintegral_prod` twice
   (`Measure.prod` of restricted measures, measurability of `φ ∘ Fs`) turns `∫ φ ∘ Fs` into the nested set lintegrals
   over `yhQ`; enlarge each `yhQ ⊆ {q | 0 < q.1}` (`lintegral_mono_set`, three times, inner first, with
   `lintegral_mono`); `add_assoc` to match `yeSurf g q₁ + yeSurf g q₂ + yeSurf g q₃`; `yd_surface_triple (fun h => s * h ^ 3)`
   (`measurable` by `fun_prop`).
4. Hypotheses of `ya_L2_of_density`: `Integrable gs` (`hg1.mul_prod (hg1.mul_prod hg1)`), `MemLp gs 2`: its lintegral of
   `‖·‖ₑ²` equals `(∫_{yhQ} ‖g‖ₑ²)³ < ⊤` (`lintegral_prod_mul` twice, `eNorm_mul`, `mul_pow`;
   `hg2.eLpNorm_lt_top` / `MemLp` via `memLp_two_iff_integrable_sq_norm` or `eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top`).
5. The right side `∫ ‖gs‖ₑ² = (∫_{yhQ} ‖g‖ₑ²)³` (the same computation).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The triple product measure on `yhQ³`. -/
private noncomputable abbrev nu3 : Measure ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (volume.restrict yhQ).prod ((volume.restrict yhQ).prod (volume.restrict yhQ))

/-- The triple sum map. -/
private noncomputable def F3 (s : ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  yhSurf s x.1 + (yhSurf s x.2.1 + yhSurf s x.2.2)

/-- The triple product function. -/
private def g3 (g : ℝ × ℝ → ℂ) (x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  g x.1 * (g x.2.1 * g x.2.2)

private lemma F3_meas (s : ℝ) : Measurable (F3 s) := by
  have h := (yh_surf_continuous s).measurable
  unfold F3
  fun_prop

private lemma g3_integrable (g : ℝ × ℝ → ℂ) (hg1 : Integrable g (volume.restrict yhQ)) :
    Integrable (g3 g) nu3 :=
  hg1.mul_prod (hg1.mul_prod hg1)

/-- The cube of the extension is the extension of the triple product. -/
private lemma ext_cube (s : ℝ) (g : ℝ × ℝ → ℂ) (hg1 : Integrable g (volume.restrict yhQ)) (lam : ℝ × ℝ × ℝ) :
    yhExtS s g lam ^ 3 = yeExtG nu3 (F3 s) (g3 g) lam := by
  have hF := (yh_surf_continuous s).measurable
  have h1 := ya_ext_mul (volume.restrict yhQ) (volume.restrict yhQ) (yhSurf s) (yhSurf s) hF hF g g hg1 hg1 lam
  have h2 := ya_ext_mul (volume.restrict yhQ) ((volume.restrict yhQ).prod (volume.restrict yhQ)) (yhSurf s)
    (fun p => yhSurf s p.1 + yhSurf s p.2) hF (by fun_prop) g (fun p => g p.1 * g p.2) hg1
    (hg1.mul_prod hg1) lam
  unfold yhExtS
  rw [pow_three]
  rw [← h1] at h2
  exact h2

/-- The integral of `‖g₃‖ₑ²` is the cube of the integral of `‖g‖ₑ²`. -/
private lemma lint_g3 (g : ℝ × ℝ → ℂ) (hg1 : Integrable g (volume.restrict yhQ)) :
    ∫⁻ x, ‖g3 g x‖ₑ ^ 2 ∂nu3 = (∫⁻ q in yhQ, ‖g q‖ₑ ^ 2) ^ 3 := by
  have hm : AEMeasurable (fun q => ‖g q‖ₑ ^ 2) (volume.restrict yhQ) :=
    (hg1.aestronglyMeasurable.eNorm).pow_const 2
  have hm2 : AEMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖g p.1‖ₑ ^ 2 * ‖g p.2‖ₑ ^ 2)
      ((volume.restrict yhQ).prod (volume.restrict yhQ)) :=
    (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have e1 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), ‖g3 g x‖ₑ ^ 2 =
      ‖g x.1‖ₑ ^ 2 * (‖g x.2.1‖ₑ ^ 2 * ‖g x.2.2‖ₑ ^ 2) := by
    intro x
    simp only [g3, eNorm_mul, mul_pow]
  simp_rw [e1]
  rw [lintegral_prod_mul hm hm2 (μ := volume.restrict yhQ) (ν := (volume.restrict yhQ).prod (volume.restrict yhQ))
    (f := fun q => ‖g q‖ₑ ^ 2) (g := fun p => ‖g p.1‖ₑ ^ 2 * ‖g p.2‖ₑ ^ 2)]
  rw [lintegral_prod_mul hm hm]
  ring

/-- The density hypothesis for `F3 s` with constant `4π²`. -/
private lemma hdens3 (s : ℝ) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ (F3 s x) ∂nu3 ≤ ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ y, φ y := by
  have hsub : yhQ ⊆ {q : ℝ × ℝ | 0 < q.1} := fun q hq => lt_of_lt_of_le one_pos hq.1
  have hm : Measurable fun x => φ (F3 s x) := hφ.comp (F3_meas s)
  rw [lintegral_prod _ hm.aemeasurable]
  have hin : ∀ q₁, ∫⁻ y, φ (F3 s (q₁, y)) ∂(volume.restrict yhQ).prod (volume.restrict yhQ) =
      ∫⁻ q₂ in yhQ, ∫⁻ q₃ in yhQ, φ (F3 s (q₁, q₂, q₃)) :=
    fun q₁ => lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable
  simp_rw [hin]
  calc ∫⁻ q₁ in yhQ, ∫⁻ q₂ in yhQ, ∫⁻ q₃ in yhQ, φ (F3 s (q₁, q₂, q₃))
      ≤ ∫⁻ q₁ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₂ in {q : ℝ × ℝ | 0 < q.1},
          ∫⁻ q₃ in {q : ℝ × ℝ | 0 < q.1}, φ (F3 s (q₁, q₂, q₃)) := by
        refine (lintegral_mono fun q₁ => (lintegral_mono fun q₂ => lintegral_mono_set hsub).trans
          (lintegral_mono_set hsub)).trans (lintegral_mono_set hsub)
    _ = ∫⁻ q₁ in {q : ℝ × ℝ | 0 < q.1}, ∫⁻ q₂ in {q : ℝ × ℝ | 0 < q.1},
          ∫⁻ q₃ in {q : ℝ × ℝ | 0 < q.1}, φ (yeSurf (fun h => s * h ^ 3) q₁ + yeSurf (fun h => s * h ^ 3) q₂
            + yeSurf (fun h => s * h ^ 3) q₃) := by
        simp only [F3, yhSurf, add_assoc]
    _ ≤ _ := yd_surface_triple (fun h => s * h ^ 3) (by fun_prop) φ hφ

theorem yh_surf_L6 (s : ℝ) (g : ℝ × ℝ → ℂ) (hg1 : Integrable g (volume.restrict yhQ))
    (hg2 : MemLp g 2 (volume.restrict yhQ)) :
    ∫⁻ lam, ‖yhExtS s g lam‖ₑ ^ 6 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2) * (∫⁻ q in yhQ, ‖g q‖ₑ ^ 2) ^ 3 := by
  have hfin : ∫⁻ q in yhQ, ‖g q‖ₑ ^ 2 < ⊤ := by
    have := hg2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hg1.1] at this
    simpa using this
  have hg3 : MemLp (g3 g) 2 nu3 := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) (g3_integrable g hg1).1]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    rw [lint_g3 g hg1]
    exact ENNReal.pow_lt_top hfin
  have key := ya_L2_of_density nu3 (F3 s) (F3_meas s) (ENNReal.ofReal (4 * Real.pi ^ 2)) ENNReal.ofReal_ne_top
    (hdens3 s) (g3 g) (g3_integrable g hg1) hg3
  rw [lint_g3 g hg1] at key
  convert key using 2
  funext lam
  rw [← ext_cube s g hg1 lam, eNorm_pow, ← pow_mul]

end GwExponent.Algebra
