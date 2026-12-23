-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs

/-!
# Part Yf, package `YfPhase`: the signed k-fold phase factorises over the slots

Source: EXTENSION.md sect. D (the sampled sum `∑_J A_J e(λ·∑ᵢ εᵢ p(t_{Jᵢ}))` and the product structure used in the
Fubini step).

Statements.
* `yf_dot3_sum`: `dot3 λ (∑_{i ∈ s} g i) = ∑_{i ∈ s} dot3 λ (g i)`.
* `yf_dot3_smul`: `dot3 λ (c • y) = c * dot3 λ y`.
* `yePhase_yeF`: `yePhase λ (yeF ε x) = ∏ᵢ yfPh (εᵢ) λ (xᵢ)`.
* `yeDisc_eq`: `yeDisc ε t A λ = ∑_J A_J ∏ᵢ yfPh (εᵢ) λ (t_{Jᵢ})`.

Plan.
* `yf_dot3_sum`: `simp only [dot3, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, ← Finset.sum_add_distrib]`
  (or `Finset.induction_on s` with `Finset.sum_insert`, `Prod.fst_add`, `Prod.snd_add`, `ring`).
* `yf_dot3_smul`: `simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring`.
* `yePhase_yeF`: unfold `yePhase`, `yeF`; `yf_dot3_sum`, `yf_dot3_smul`; `push_cast [Complex.ofReal_sum]`,
  `Finset.mul_sum`, `Complex.exp_sum`; then `Finset.prod_congr rfl` and for each `i` `cases ε i`:
  `true`: `yeSgn true = 1` (`simp [yeSgn]`), `one_mul`, `ytPhase` (unfold); `false`: `yeSgn false = -1`, and
  `conj (exp (2π I x)) = exp (-(2π I x))` (`← Complex.exp_conj`, `map_mul`, `Complex.conj_I`, `Complex.conj_ofReal`,
  `map_ofNat`), `congr 1; push_cast; ring`.
* `yeDisc_eq`: unfold `yeDisc`; `Finset.sum_congr rfl`, `yePhase_yeF`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sign-twisted chirp phasor as an exponential: `yfPh b λ t = exp (2πi · (sgn b · λ·p(t)))`. -/
theorem yf_term (b : Bool) (lam : ℝ × ℝ × ℝ) (t : ℝ) :
    yfPh b lam t = Complex.exp (2 * Real.pi * Complex.I * ((yeSgn b * dot3 lam (cubicp t) : ℝ) : ℂ)) := by
  cases b with
  | true => simp [yfPh, ytPhase, yeSgn]
  | false =>
    simp only [yfPh, ytPhase, yeSgn, Bool.false_eq_true, ite_false]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    push_cast
    ring

theorem yf_dot3_sum {ι : Type*} (s : Finset ι) (lam : ℝ × ℝ × ℝ) (g : ι → ℝ × ℝ × ℝ) :
    dot3 lam (∑ i ∈ s, g i) = ∑ i ∈ s, dot3 lam (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot3]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [dot3, Prod.fst_add, Prod.snd_add]
    ring

theorem yf_dot3_smul (lam : ℝ × ℝ × ℝ) (c : ℝ) (y : ℝ × ℝ × ℝ) : dot3 lam (c • y) = c * dot3 lam y := by
  simp only [dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem yePhase_yeF {k : ℕ} (ε : Fin k → Bool) (lam : ℝ × ℝ × ℝ) (x : Fin k → ℝ) :
    yePhase lam (yeF ε x) = ∏ i, yfPh (ε i) lam (x i) := by
  have hsum : dot3 lam (yeF ε x) = ∑ i, yeSgn (ε i) * dot3 lam (cubicp (x i)) := by
    unfold yeF
    rw [yf_dot3_sum]
    simp only [yf_dot3_smul]
  unfold yePhase
  rw [hsum]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [yf_term]
  simp only [Complex.ofReal_mul]

theorem yeDisc_eq {k n : ℕ} (ε : Fin k → Bool) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ)
    (lam : ℝ × ℝ × ℝ) :
    yeDisc ε t A lam = ∑ J : Fin k → Fin n, A J * ∏ i, yfPh (ε i) lam (t (J i)) := by
  unfold yeDisc
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [yePhase_yeF]

end GwExponent.Algebra
