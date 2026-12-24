-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhSerRead
import GwPaper.PhJensen

/-!
# Ph: serial light-travel floor in expectation

Statement: let runs `ω` (data and internal randomness) be distributed by a probability measure `μ`; run `ω` reads
`M ω` distinct stored values serially (it is a `SerRead` instance with time `≤ T ω`). If `M` and `T` are integrable,
then `a ((E M)^{4/3}/6 - 5 E M / 4) ≤ c E T`. Theorem S2 bounds `E₀ M` from below; this is the form that combines with it.

Source: the physical-limits notes sect. 2.2 item 4 combined with the expected read count of Theorem S2
(paper Sect. 4.2, `GWCeiling.Q11.theoremS2_expected_cost`).

Proof plan (~150 lines):
* Pointwise: `ser_read_floor` on the instance of `hrun ω` and `R.T ≤ T ω`:
  `a (M ω^{4/3}/6 - 5 M ω/4) ≤ c T ω`, i.e. `0 ≤ M ω^{4/3} ≤ (6/a) (c T ω + 5 a M ω / 4)`.
* Integrability of `M^{4/3}`: `Integrable.mono'` with the integrable bound `(6/a) (c T + 5a M/4)`
  (`hT.const_mul`, `hM.const_mul`, `.add`), measurability from `hM.aestronglyMeasurable` composed with
  `Real.continuous_rpow_const` (`Continuous.comp_aestronglyMeasurable`), norm bound via `Real.norm_eq_abs`,
  `abs_of_nonneg (Real.rpow_nonneg ..)`.
* `jensen_rpow43 μ (fun ω => (M ω : ℝ))` gives `(E M)^{4/3} ≤ E M^{4/3}`.
* Integrate the pointwise inequality (`integral_mono`, `integral_sub`, `integral_mul_left`, `integral_div`), then
  `linarith` with `P.ha`.
-/

noncomputable section

open MeasureTheory

namespace GwPaper.Ph

theorem ser_read_floor_expected (P : Phys) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Ω → ℕ) (T : Ω → ℝ) (hM : Integrable (fun ω => (M ω : ℝ)) μ)
    (hT : Integrable T μ) (hrun : ∀ ω, ∃ R : SerRead P (M ω), R.T ≤ T ω) :
    P.a * ((∫ ω, (M ω : ℝ) ∂μ) ^ ((4 : ℝ) / 3) / 6 - 5 * (∫ ω, (M ω : ℝ) ∂μ) / 4) ≤
      P.c * ∫ ω, T ω ∂μ := by
  classical
  choose R hR using hrun
  have hpt : ∀ ω, P.a * (((M ω : ℝ)) ^ ((4 : ℝ) / 3) / 6 - 5 * (M ω : ℝ) / 4) ≤ P.c * T ω := fun ω =>
    (ser_read_floor P (R ω)).trans (mul_le_mul_of_nonneg_left (hR ω) P.hc.le)
  have hnn : ∀ ω, 0 ≤ ((M ω : ℝ)) ^ ((4 : ℝ) / 3) := fun ω =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdom : Integrable (fun ω => 6 / P.a * (P.c * T ω) + 15 / 2 * (M ω : ℝ)) μ :=
    ((hT.const_mul P.c).const_mul (6 / P.a)).add (hM.const_mul (15 / 2))
  have hmeas : AEStronglyMeasurable (fun ω => ((M ω : ℝ)) ^ ((4 : ℝ) / 3)) μ :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      hM.aestronglyMeasurable
  have hi43 : Integrable (fun ω => ((M ω : ℝ)) ^ ((4 : ℝ) / 3)) μ := by
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    have h1 := hpt ω
    have ha := P.ha
    have h2 : ((M ω : ℝ)) ^ ((4 : ℝ) / 3) / 6 - 5 * (M ω : ℝ) / 4 ≤ P.c * T ω / P.a := by
      rw [le_div_iff₀ ha]; linarith
    have h3 : 6 / P.a * (P.c * T ω) = 6 * (P.c * T ω / P.a) := by ring
    rw [h3]; linarith
  have hjen := jensen_rpow43 μ (fun ω => (M ω : ℝ)) (fun ω => Nat.cast_nonneg _) hM hi43
  have hint : ∫ ω, P.a * (((M ω : ℝ)) ^ ((4 : ℝ) / 3) / 6 - 5 * (M ω : ℝ) / 4) ∂μ ≤
      ∫ ω, P.c * T ω ∂μ := by
    refine integral_mono ?_ (hT.const_mul P.c) hpt
    exact (((hi43.div_const 6).sub ((hM.const_mul 5).div_const 4))).const_mul P.a
  have heq : ∫ ω, P.a * (((M ω : ℝ)) ^ ((4 : ℝ) / 3) / 6 - 5 * (M ω : ℝ) / 4) ∂μ =
      P.a * ((∫ ω, ((M ω : ℝ)) ^ ((4 : ℝ) / 3) ∂μ) / 6 - 5 * (∫ ω, (M ω : ℝ) ∂μ) / 4) := by
    rw [integral_const_mul, integral_sub (hi43.div_const 6) ((hM.const_mul 5).div_const 4),
      integral_div, integral_div, integral_const_mul]
  rw [heq, integral_const_mul] at hint
  have ha := P.ha
  have : P.a * ((∫ ω, (M ω : ℝ) ∂μ) ^ ((4 : ℝ) / 3) / 6 - 5 * (∫ ω, (M ω : ℝ) ∂μ) / 4) ≤
      P.a * ((∫ ω, ((M ω : ℝ)) ^ ((4 : ℝ) / 3) ∂μ) / 6 - 5 * (∫ ω, (M ω : ℝ) ∂μ) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  linarith

end GwPaper.Ph
