-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmDefs

/-!
# PmPhase: elementary facts about the polynomial phase

Source: paper Sect. 2.1 (phase `φ_λ(t) = 2π(f t + ḟ t²/2 + f̈ t³/6)`), Sect. 3.1 Eq. (local).

Statements:
* `phaseGrad_eq`: `∂φ/∂λ_i (t) = 2π (t-t0)^(i+1)/(i+1)!`.
* `phase_eq_sum_grad`, `phase_add`, `phase_smul`: the phase is linear in `λ` (so `φ_{λ+Δ} - φ_λ = φ_Δ`).
* `hasDerivAt_phase`: `phaseGrad` is the partial derivative of the phase in `λ_i` (justifies the definition).
* `phaseGrad_shift`: moving the reference time is a time shift.
* `phase_cubic`: the case `s = 2`, `t0 = 0` is the paper's cubic phase.
* `phase_local`: `φ_λ(c + u) = φ_λ(c) + φ_{λ_c}(u)` with the local kinematics `λ_c` of Eq. (local).
* `continuous_phase`, `continuous_phaseGrad`.

Proof plan:
* `phaseGrad_eq`: `unfold phaseGrad phase`; `Finset.sum_eq_single i` (other terms have `Pi.single i 1 j = 0`,
  `Pi.single_eq_of_ne`); `Pi.single_eq_same`; `ring`.
* `phase_eq_sum_grad`: rewrite each `phaseGrad` by `phaseGrad_eq`; `unfold phase`; `Finset.mul_sum`; `Finset.sum_congr rfl`; `ring`.
* `phase_add`, `phase_smul`: `unfold phase; simp [Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring`.
* `hasDerivAt_phase`: write `phase s t0 (Function.update lam i x) t = phase s t0 lam t + (x - lam i) * phaseGrad s t0 i t`
  (from `phase_eq_sum_grad`, `Function.update_apply`, `Finset.sum_update_of_mem` or `Finset.sum_eq_add_sum_diff_singleton`); then
  the map is affine in `x`: `((hasDerivAt_id _).sub_const _).mul_const _ |>.const_add _`, simplify the derivative `1 * g = g`.
* `phaseGrad_shift`: `simp [phaseGrad_eq]`.
* `phase_cubic`: `unfold phase; simp [Fin.sum_univ_three, Nat.factorial]; ring`.
* `phase_local`: `rw [phase_cubic, phase_cubic, phase_cubic]; simp [localKin]; ring` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`,
  `Matrix.head_cons`, `Matrix.cons_val_two`).
* continuity: `unfold phase; fun_prop` (or `continuity`); `phaseGrad` is `phase` of a fixed vector.

Helper lemmas: make them `private` or prefix them with `pmPhase_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

theorem phaseGrad_eq (s : ℕ) (t0 : ℝ) (i : Fin (s + 1)) (t : ℝ) :
    phaseGrad s t0 i t = 2 * π * (t - t0) ^ (i.val + 1) / ((i.val + 1).factorial : ℝ) := by
  unfold phaseGrad phase
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    ring
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem phase_eq_sum_grad (s : ℕ) (t0 : ℝ) (lam : Fin (s + 1) → ℝ) (t : ℝ) :
    phase s t0 lam t = ∑ i, lam i * phaseGrad s t0 i t := by
  simp only [phaseGrad_eq, phase]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem phase_add (s : ℕ) (t0 : ℝ) (lam mu : Fin (s + 1) → ℝ) (t : ℝ) :
    phase s t0 (lam + mu) t = phase s t0 lam t + phase s t0 mu t := by
  unfold phase
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Pi.add_apply]
  ring

theorem phase_smul (s : ℕ) (t0 : ℝ) (r : ℝ) (lam : Fin (s + 1) → ℝ) (t : ℝ) :
    phase s t0 (r • lam) t = r * phase s t0 lam t := by
  unfold phase
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem hasDerivAt_phase (s : ℕ) (t0 : ℝ) (lam : Fin (s + 1) → ℝ) (i : Fin (s + 1)) (t : ℝ) :
    HasDerivAt (fun x : ℝ => phase s t0 (Function.update lam i x) t) (phaseGrad s t0 i t) (lam i) := by
  have hupd : ∀ x : ℝ, Function.update lam i x = lam + (x - lam i) • Pi.single i 1 := by
    intro x
    funext j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    · simp only [Function.update_of_ne h, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_eq_mul, mul_zero,
        add_zero]
  have hfun : (fun x : ℝ => phase s t0 (Function.update lam i x) t)
      = fun x => phase s t0 lam t + (x - lam i) * phaseGrad s t0 i t := by
    funext x
    rw [hupd x, phase_add, phase_smul]
    rfl
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => x - lam i) 1 (lam i) := (hasDerivAt_id' (lam i)).sub_const (lam i)
  have h2 := (h1.mul_const (phaseGrad s t0 i t)).const_add (phase s t0 lam t)
  simpa using h2

theorem phaseGrad_shift (s : ℕ) (t0 : ℝ) (i : Fin (s + 1)) (t : ℝ) :
    phaseGrad s t0 i t = phaseGrad s 0 i (t - t0) := by
  rw [phaseGrad_eq, phaseGrad_eq, sub_zero]

theorem phase_cubic (lam : Fin 3 → ℝ) (t : ℝ) :
    phase 2 0 lam t = 2 * π * (lam 0 * t + lam 1 * t ^ 2 / 2 + lam 2 * t ^ 3 / 6) := by
  unfold phase
  simp [Fin.sum_univ_three, Nat.factorial]
  ring

theorem phase_local (lam : Fin 3 → ℝ) (c u : ℝ) :
    phase 2 0 lam (c + u) = phase 2 0 lam c + phase 2 0 (localKin lam c) u := by
  rw [phase_cubic, phase_cubic, phase_cubic]
  simp [localKin]
  ring

theorem continuous_phase (s : ℕ) (t0 : ℝ) (lam : Fin (s + 1) → ℝ) : Continuous (phase s t0 lam) := by
  unfold phase
  fun_prop

theorem continuous_phaseGrad (s : ℕ) (t0 : ℝ) (i : Fin (s + 1)) : Continuous (phaseGrad s t0 i) := by
  exact continuous_phase s t0 _

end GwPaper.Pm
