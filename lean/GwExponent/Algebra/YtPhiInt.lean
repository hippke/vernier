-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YtBasic

/-!
# Part Yt, package `YtPhiInt`: the synthesis functions are continuous, integrable and square integrable

Source: THEOREM.md sect. 2 (synthesis by `√B w(B(t - t_j))` with Schwartz `w`).

Statements.
* `ytPhi_lattice`: `φ` at the lattice time `t₀ + m/B` is `√B w(B (t - t₀) - m)`.
* `ytPhi_continuous`, `ytPhi_integrable`, `ytPhi_memLp` (`L²`).
* `ytPhase_mul_integrable`: `t ↦ φ(t) e(λ·p(t))` and `t ↦ conj φ(t) conj e(λ·p(t))` are integrable.

Plan.
* `ytPhi_lattice`: unfold `ytPhi`; `congr 2`; `field_simp; ring` (uses `hB : B ≠ 0`).
* `ytPhi_continuous`: `continuous_const.mul (ytW_continuous.comp (by fun_prop))`.
* `ytPhi_integrable`: `ytW_integrable.comp_mul_left' hB.ne'` gives `x ↦ w (B * x)` integrable
  (`MeasureTheory.Integrable.comp_mul_left'`); then `.comp_sub_right τ` (`Integrable.comp_sub_right`), and
  `.const_mul`. (Shape: `fun t => w (B * (t - τ))`.)
* `ytPhi_memLp`: `(memLp_two_iff_integrable_sq_norm ytPhi_continuous.aestronglyMeasurable).2`; the function
  `‖φ t‖² = B ‖w (B (t-τ))‖²`; `x ↦ ‖w x‖²` is integrable (`(ytW.memLp 2).integrable_norm_pow two_ne_zero` or
  `SchwartzMap.integrable` of a product); compose as in `ytPhi_integrable`.
* `ytPhase_mul_integrable`: `Integrable.mul_bdd`/`Integrable.bdd_mul` with `‖ytPhase‖ = 1` (`norm_ytPhase`) and
  continuity (`continuous_ytPhase`) for measurability; the conjugate version by `Integrable.conj`/norm equality
  (`Integrable.mono` with `RCLike.norm_conj`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem ytPhi_lattice {B : ℝ} (hB : B ≠ 0) (t₀ : ℝ) (m : ℤ) (t : ℝ) :
    ytPhi B (t₀ + (m : ℝ) / B) t = (Real.sqrt B : ℂ) * ytW (B * (t - t₀) - m) := by
  unfold ytPhi
  congr 2
  field_simp
  ring

theorem ytPhi_continuous (B τ : ℝ) : Continuous (ytPhi B τ) := by
  unfold ytPhi
  exact continuous_const.mul (ytW_continuous.comp (by fun_prop))

/-- `x ↦ w (B (x - τ))` is integrable for `B > 0`. -/
private theorem ytW_comp_integrable {B : ℝ} (hB : 0 < B) (τ : ℝ) :
    Integrable (fun t : ℝ => ytW (B * (t - τ))) := by
  have h := (ytW_integrable.comp_mul_left' hB.ne')
  exact h.comp_sub_right τ

theorem ytPhi_integrable {B : ℝ} (hB : 0 < B) (τ : ℝ) : Integrable (ytPhi B τ) := by
  unfold ytPhi
  exact (ytW_comp_integrable hB τ).const_mul _

theorem ytPhi_memLp {B : ℝ} (hB : 0 < B) (τ : ℝ) : MemLp (ytPhi B τ) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (ytPhi_continuous B τ).aestronglyMeasurable).2 ?_
  have h0 : Integrable (fun x : ℝ => ‖ytW x‖ ^ 2) := (ytW.memLp 2).integrable_norm_pow two_ne_zero
  have h1 : Integrable (fun t : ℝ => ‖ytW (B * (t - τ))‖ ^ 2) :=
    (h0.comp_mul_left' hB.ne').comp_sub_right τ
  have h2 := h1.const_mul B
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [ytPhi, norm_mul, Complex.norm_real, mul_pow]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hB.le]

theorem ytPhase_mul_integrable {B : ℝ} (hB : 0 < B) (τ : ℝ) (lam : ℝ × ℝ × ℝ) :
    Integrable (fun t => ytPhi B τ t * ytPhase lam t) ∧
      Integrable (fun t => (starRingEnd ℂ) (ytPhi B τ t) * (starRingEnd ℂ) (ytPhase lam t)) := by
  have hi := ytPhi_integrable hB τ
  have hc := continuous_ytPhase lam
  refine ⟨hi.mul_bdd (c := 1) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_), ?_⟩
  · simp [norm_ytPhase]
  · refine hi.norm.mono ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((Complex.continuous_conj.comp (ytPhi_continuous B τ)).mul
        (Complex.continuous_conj.comp hc)).aestronglyMeasurable
    · simp [norm_ytPhase]

end GwExponent.Algebra
