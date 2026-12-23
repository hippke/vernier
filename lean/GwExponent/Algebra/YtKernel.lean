-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtPhiInt

/-!
# Part Yt, package `YtKernel`: the synthesised kernel is continuous, integrable and in `L²`

Source: THEOREM.md sect. 2 ("Apply its tensor square to a complex matrix K"; `pairResponse_sixth` needs
`Integrable K` and `MemLp K 2`, so no truncation is needed for the pair response).

Statements: `ytKernel_continuous`, `ytKernel_integrable`, `ytKernel_memLp` (`B > 0`, any times `t`, any `Kc`).

Plan. `ytKernel B t Kc q = ∑ⱼ ∑ₖ Kc j k * (φⱼ(q.1) * conj φₖ(q.2))` (`mul_assoc`).
Volume on `ℝ × ℝ` is `volume.prod volume` (`Measure.volume_eq_prod`).
* continuity: `continuous_finsetSum`, `ytPhi_continuous`, `Complex.continuous_conj`, `continuous_fst/snd`;
  `fun_prop` after unfolding.
* integrability: `integrable_finsetSum` (twice), `Integrable.const_mul`, and
  `Integrable.mul_prod (ytPhi_integrable hB _) ((ytPhi_integrable hB _).conj)` (`MeasureTheory.Integrable.mul_prod`,
  `Mathlib/MeasureTheory/Integral/Prod.lean` line ~300; `Integrable.conj` or `RCLike.conj` lemmas).
* `L²`: `memLp_finsetSum` (twice), `MemLp.const_mul`; for one product term use
  `(memLp_two_iff_integrable_sq_norm (by fun_prop/continuity).aestronglyMeasurable).2`, with
  `‖f q.1 * conj g q.2‖² = ‖f q.1‖² * ‖g q.2‖²` (`norm_mul`, `RCLike.norm_conj`, `mul_pow`) and
  `Integrable.mul_prod` applied to the real functions `‖φ‖²` (integrable by
  `(ytPhi_memLp hB _).integrable_norm_pow two_ne_zero`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

/-- One tensor term `φ_τ(q.1) * conj φ_σ(q.2)`. -/
private lemma term_integrable {B : ℝ} (hB : 0 < B) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ => ytPhi B a q.1 * (starRingEnd ℂ) (ytPhi B b q.2)) := by
  have hconj : Integrable (fun x : ℝ => (starRingEnd ℂ) (ytPhi B b x)) :=
    (ytPhi_integrable hB b).mono
      (Complex.continuous_conj.comp (ytPhi_continuous B b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp)
  have h := Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (ytPhi_integrable hB a) hconj
  simpa [Measure.volume_eq_prod] using h

/-- One tensor term is in `L²`. -/
private lemma term_memLp {B : ℝ} (hB : 0 < B) (a b : ℝ) :
    MemLp (fun q : ℝ × ℝ => ytPhi B a q.1 * (starRingEnd ℂ) (ytPhi B b q.2)) 2 := by
  have hc : Continuous (fun q : ℝ × ℝ => ytPhi B a q.1 * (starRingEnd ℂ) (ytPhi B b q.2)) := by
    exact ((ytPhi_continuous B a).comp continuous_fst).mul
      (Complex.continuous_conj.comp ((ytPhi_continuous B b).comp continuous_snd))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h1 : Integrable (fun x : ℝ => ‖ytPhi B a x‖ ^ 2) :=
    (ytPhi_memLp hB a).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun x : ℝ => ‖ytPhi B b x‖ ^ 2) :=
    (ytPhi_memLp hB b).integrable_norm_pow two_ne_zero
  have h := Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) h1 h2
  rw [Measure.volume_eq_prod]
  refine h.congr (Filter.Eventually.of_forall fun q => ?_)
  simp [mul_pow]

theorem ytKernel_continuous {n : ℕ} (B : ℝ) (t : Fin n → ℝ) (Kc : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (ytKernel B t Kc) := by
  unfold ytKernel
  refine continuous_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
    continuous_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => ?_
  exact ((continuous_const.mul ((ytPhi_continuous B (t j)).comp continuous_fst))).mul
    (Complex.continuous_conj.comp ((ytPhi_continuous B (t k)).comp continuous_snd))

theorem ytKernel_integrable {n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (Kc : Matrix (Fin n) (Fin n) ℂ) : Integrable (ytKernel B t Kc) := by
  unfold ytKernel
  refine integrable_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
    integrable_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => ?_
  simpa [mul_assoc] using (term_integrable hB (t j) (t k)).const_mul (Kc j k)

theorem ytKernel_memLp {n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (Kc : Matrix (Fin n) (Fin n) ℂ) : MemLp (ytKernel B t Kc) 2 := by
  unfold ytKernel
  refine memLp_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
    memLp_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => ?_
  simpa [mul_assoc] using (term_memLp hB (t j) (t k)).const_mul (Kc j k)

end GwExponent.Algebra
