-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# Cubic-phase rotations of the complex samples (package `YoRot`, part Yo)

Statements (`rotC m s` rotates every complex sample `(y_{l,0}, y_{l,1})` by the angle `cphaseR m s l`).
* phases add: `cphaseR m θ l + cphaseR m s l = cphaseR m (θ + s) l`;
* covariance of the chirp: `rotC m s (chirpMeanR m h θ) = chirpMeanR m h (θ + s)` (BOOLEAN.md: "adding a common known
  random cubic phase");
* linearity: `rotC m s (y + z) = rotC m s y + rotC m s z`, `rotC m s (c • y) = c • rotC m s y`;
* isometry: `∑ⱼ (rotC m s y)ⱼ² = ∑ⱼ yⱼ²`; inverse: `rotC m (-s) (rotC m s y) = y`, `rotC m s (rotC m (-s) y) = y`;
* joint continuity of `(s, y) ↦ rotC m s y`.

Proof plan.
* Phases: `unfold cphaseR`, `Prod.fst_add`, `Prod.snd_add`, `ring`.
* Covariance: `funext j`; `unfold rotC chirpMeanR`; split on `j.2 = 0` (`Fin 2` cases: `fin_cases`/`Fin.forall_fin_two`);
  `simp` the `if`s at `(j.1, 0)`, `(j.1, 1)`; `Real.cos_add`, `Real.sin_add`, phases add; `ring`.
* Linearity: `funext j; unfold rotC; split_ifs; simp [Pi.add_apply, Pi.smul_apply]; ring`.
* Isometry: `Fintype.sum_prod_type`, `Fin.sum_univ_two`, per time `(c a - s b)² + (s a + c b)² = a² + b²`
  (`Real.cos_sq_add_sin_sq`, `nlinarith`/`linear_combination`).
* Inverse: `cphaseR m (-s) l = -cphaseR m s l` (`unfold cphaseR`, `Prod.fst_neg`, `ring`), `Real.cos_neg`,
  `Real.sin_neg`, then `linear_combination` with `cos² + sin² = 1`.
* Continuity: `continuous_pi`; each coordinate is a polynomial in `cos(cphaseR m s l)`, `sin(...)` and coordinates of
  `y` (`fun_prop` after `unfold rotC cphaseR`; the `if` on `j.2` does not depend on `(s, y)`: `split_ifs`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

/-- Phase of the negated shift: `cphaseR m (-s) l = -cphaseR m s l` (used for the inverse). -/
theorem yo_cphaseR_neg (m : ℕ) (s : ℝ × ℝ × ℝ) (l : Fin (m ^ 3)) :
    cphaseR m (-s) l = -cphaseR m s l := by
  unfold cphaseR
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem yo_cphaseR_add (m : ℕ) (θ s : ℝ × ℝ × ℝ) (l : Fin (m ^ 3)) :
    cphaseR m θ l + cphaseR m s l = cphaseR m (θ + s) l := by
  unfold cphaseR
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem yo_rotC_chirp (m : ℕ) (h : ℝ) (θ s : ℝ × ℝ × ℝ) :
    rotC m s (chirpMeanR m h θ) = chirpMeanR m h (θ + s) := by
  funext j
  obtain ⟨l, k⟩ := j
  have hφ : cphaseR m (θ + s) l = cphaseR m θ l + cphaseR m s l := (yo_cphaseR_add m θ s l).symm
  have hc := Real.cos_sq_add_sin_sq (cphaseR m s l)
  fin_cases k <;> simp [rotC, chirpMeanR, hφ, Real.cos_add, Real.sin_add] <;> ring

theorem yo_rotC_add (m : ℕ) (s : ℝ × ℝ × ℝ) (y z : CIdx m → ℝ) :
    rotC m s (y + z) = rotC m s y + rotC m s z := by
  funext j
  simp only [rotC, Pi.add_apply]
  split_ifs <;> ring

theorem yo_rotC_smul (m : ℕ) (s : ℝ × ℝ × ℝ) (c : ℝ) (y : CIdx m → ℝ) :
    rotC m s (c • y) = c • rotC m s y := by
  funext j
  simp only [rotC, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem yo_rotC_sum_sq (m : ℕ) (s : ℝ × ℝ × ℝ) (y : CIdx m → ℝ) :
    ∑ j, rotC m s y j ^ 2 = ∑ j, y j ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hc := Real.cos_sq_add_sin_sq (cphaseR m s l)
  simp only [Fin.sum_univ_two, rotC]
  simp
  linear_combination (y (l, 0) ^ 2 + y (l, 1) ^ 2) * hc

theorem yo_rotC_neg_left (m : ℕ) (s : ℝ × ℝ × ℝ) (y : CIdx m → ℝ) : rotC m (-s) (rotC m s y) = y := by
  funext j
  obtain ⟨l, k⟩ := j
  have hc := Real.cos_sq_add_sin_sq (cphaseR m s l)
  fin_cases k <;> simp [rotC, yo_cphaseR_neg, Real.cos_neg, Real.sin_neg] <;> first
    | linear_combination (y (l, 0)) * hc
    | linear_combination (y (l, 1)) * hc

theorem yo_rotC_neg_right (m : ℕ) (s : ℝ × ℝ × ℝ) (y : CIdx m → ℝ) : rotC m s (rotC m (-s) y) = y := by
  funext j
  obtain ⟨l, k⟩ := j
  have hc := Real.cos_sq_add_sin_sq (cphaseR m s l)
  fin_cases k <;> simp [rotC, yo_cphaseR_neg, Real.cos_neg, Real.sin_neg] <;> first
    | linear_combination (y (l, 0)) * hc
    | linear_combination (y (l, 1)) * hc

theorem yo_rotC_continuous (m : ℕ) :
    Continuous (fun p : (ℝ × ℝ × ℝ) × (CIdx m → ℝ) => rotC m p.1 p.2) := by
  refine continuous_pi fun j => ?_
  by_cases hk : j.2 = 0
  · simp only [rotC, hk, ite_true, cphaseR]
    fun_prop
  · simp only [rotC, hk, ite_false, cphaseR]
    fun_prop

end GwExponent.Algebra
