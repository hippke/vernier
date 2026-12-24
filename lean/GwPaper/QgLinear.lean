-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgCGate

/-!
# Gates and circuits are linear and unitary (package `QgLinear`)

Statements. For every gate `g` and circuit `C` on a finite wire type `W`:
* `g.apply` and `C.run` are additive and `ℂ`-homogeneous;
* they preserve inner products (hence norms): every gate of the model is unitary;
* `run` of a concatenation is the composition; `ket x` has norm one.

Source: standard (definition of the gate model in `QgDefs`).

Proof plan.
1. Linearity: `cases g`; ext on `WithLp`: `PiLp.ext`/`WithLp.ofLp_injective`, then `simp [Gate.apply, mul_add, mul_left_comm]`.
2. Inner product of a classical gate: `PiLp.inner_apply`, then reindex the sum by the involution `g.act`
   (`Function.Involutive.toPerm`, `Equiv.sum_comp`, `CGate.act_act`).
3. Hadamard on wire `a`: split `∑_y` according to `y a` via the involution `y ↦ Function.update y a (!y a)`;
   more concretely pair `y0 = update y a false`, `y1 = update y a true` (`Fintype.sum_equiv` with
   `(W → Bool) ≃ Bool × {y // y a = false}`, or `Finset.sum_involution`-free: write `∑_y F y = ∑_y [y a = false](F y + F (update y a true))`).
   With `u = ψ y0`, `v = ψ y1` (and `u', v'` for `φ`), the identity is
   `conj((u+v)/√2)·(u'+v')/√2 + conj((u-v)/√2)·(u'-v')/√2 = conj u·u' + conj v·v'` (`ring_nf`, `Complex.ofReal`,
   `Real.mul_self_sqrt`, `(√2)⁻¹^2 = 1/2`).
4. Norm from inner: `norm_eq_sqrt_re_inner` or `@norm_sq_eq_re_inner`.
5. Circuits: `List.foldl` induction (`Circuit.run`, `List.foldl_append`, `List.foldl_cons`).
6. `norm_ket`: `EuclideanSpace.norm_single`.
-/

open scoped BigOperators ComplexConjugate
namespace GwPaper.Qg
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem Gate.apply_add (g : Gate W) (ψ φ : Qstate W) : g.apply (ψ + φ) = g.apply ψ + g.apply φ := by
  cases g with
  | cl g => ext y; simp [Gate.apply]
  | had a =>
    ext y
    by_cases h : y a = true <;> simp [Gate.apply, h] <;> ring

theorem Gate.apply_smul (g : Gate W) (c : ℂ) (ψ : Qstate W) : g.apply (c • ψ) = c • g.apply ψ := by
  cases g with
  | cl g => ext y; simp [Gate.apply]
  | had a =>
    ext y
    by_cases h : y a = true <;> simp [Gate.apply, h] <;> ring

private theorem qglin_split (a : W) (F : (W → Bool) → ℂ) :
    ∑ y, F y = ∑ y ∈ Finset.univ.filter (fun y : W → Bool => y a = false),
      (F y + F (Function.update y a true)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : W → Bool => y a = false) F,
    Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_nbij' (fun y => Function.update y a true) (fun y => Function.update y a false) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp
  · intro y hy; simp_all
  · intro y hy; simp_all
  · intro y hy; simp_all
  · intro y hy; rfl

private theorem qglin_c : (((Real.sqrt 2)⁻¹ : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt 2) ≠ 0 := by positivity
    exact_mod_cast this
  field_simp
  rw [sq, h]

private theorem qglin_cc : conj (((Real.sqrt 2)⁻¹ : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  simp [Complex.conj_ofReal]

theorem Gate.inner_apply (g : Gate W) (ψ φ : Qstate W) :
    inner ℂ (g.apply ψ) (g.apply φ) = inner ℂ ψ φ := by
  cases g with
  | cl g =>
    simp only [PiLp.inner_apply, Gate.apply]
    let e : (W → Bool) ≃ (W → Bool) := Function.Involutive.toPerm g.act (CGate.act_act g)
    exact Equiv.sum_comp e (fun y => inner ℂ (ψ y) (φ y))
  | had a =>
    simp only [PiLp.inner_apply, Gate.apply]
    rw [qglin_split a, qglin_split a (fun y => inner ℂ (ψ y) (φ y))]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y a = false := by simpa using hy
    have h1 : Function.update y a false = y := by simp [hy']
    simp [hy', h1, RCLike.inner_apply]
    linear_combination (2 * (φ.ofLp y * (starRingEnd ℂ) (ψ.ofLp y) +
      φ.ofLp (Function.update y a true) * (starRingEnd ℂ) (ψ.ofLp (Function.update y a true)))) * qglin_c

theorem Gate.norm_apply (g : Gate W) (ψ : Qstate W) : ‖g.apply ψ‖ = ‖ψ‖ := by
  have h := Gate.inner_apply g ψ ψ
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, h]

theorem Circuit.run_nil (ψ : Qstate W) : Circuit.run ([] : Circuit W) ψ = ψ := by
  rfl

theorem Circuit.run_append (C D : Circuit W) (ψ : Qstate W) :
    Circuit.run (C ++ D) ψ = D.run (C.run ψ) := by
  simp [Circuit.run, List.foldl_append]

theorem Circuit.run_add (C : Circuit W) (ψ φ : Qstate W) : C.run (ψ + φ) = C.run ψ + C.run φ := by
  induction C generalizing ψ φ with
  | nil => rfl
  | cons g C ih => simp only [Circuit.run, List.foldl_cons] at ih ⊢; rw [Gate.apply_add, ih]

theorem Circuit.run_smul (C : Circuit W) (c : ℂ) (ψ : Qstate W) : C.run (c • ψ) = c • C.run ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons g C ih => simp only [Circuit.run, List.foldl_cons] at ih ⊢; rw [Gate.apply_smul, ih]

theorem Circuit.inner_run (C : Circuit W) (ψ φ : Qstate W) :
    inner ℂ (C.run ψ) (C.run φ) = inner ℂ ψ φ := by
  induction C generalizing ψ φ with
  | nil => rfl
  | cons g C ih =>
    simp only [Circuit.run, List.foldl_cons] at ih ⊢
    rw [ih, Gate.inner_apply]

theorem Circuit.norm_run (C : Circuit W) (ψ : Qstate W) : ‖C.run ψ‖ = ‖ψ‖ := by
  have h := Circuit.inner_run C ψ ψ
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, h]

theorem norm_ket (x : W → Bool) : ‖(ket x : Qstate W)‖ = 1 := by
  simp [ket]

end GwPaper.Qg
