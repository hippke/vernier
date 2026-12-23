-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenTensor

/-!
# DETQ Theorem T: projected chi-square tensorises (package `TenThmT`)

Rows `r ∈ s` with pairwise disjoint classes `C r`, row spaces `W r` of functions of `x_{C r}` containing the constants,
row bounds `RowBound (W r) y (e r)`, `e r ≥ 0`. For every tensor piece `Φ ∈ tenSpan s W` and every real `y`:
  `(E_y Φ - E₀ Φ)² ≤ Var₀ Φ · (∏_{r ∈ s} (1 + e r) - 1)`.
No hypothesis on how `Φ` is computed: not its tensor rank, degree or circuit. Degenerate cases: `Var₀ Φ = 0` gives
response `0`; `s = ∅` gives the factor `0` (constants); empty classes are allowed (then `W r` = constants and
`e r = 0` is admissible); one row is the row bound itself. Equality case: `TenEqual`.
`tensor_chi2_shift` is the same at a label (`y = μ θ`), `tensor_chi2_abs` the square-root form of the notes.
Source: DETQ.md sect. 1, Thm T (b); sect. 6 (`tensor_chi2`). Checked numerically (`check_tensor`: worst excess
`-1e-9` over 400 random pieces, also for `|y| > 1`).

Proof plan.
* `tensor_chi2`: put `a = mlExt Φ 0`, `u = mlExt Φ y - a`, `v = nullVar Φ ≥ 0` (`nullVar_nonneg`),
  `P = ∏ (1 + e r) ≥ 1` (`ten_one_le_prod`). For every real `t`, `Φ_t := Φ - (a - t) • 1 ∈ tenSpan s W`
  (`one_mem_tenSpan`, `Submodule.sub_mem`, `Submodule.smul_mem`), and `ten_moment` gives
  `(mlExt Φ_t y)² ≤ P · mlExt (Φ_t²) 0`. Compute `mlExt Φ_t y = u + t` and `mlExt (Φ_t²) 0 = v + t²`
  (`ten_mlExt_add`, `ten_mlExt_smul`, `ten_mlExt_const`; expand `(Φ x - c)² = Φ x² - 2cΦ x + c²`;
  `v = mlExt (Φ²) 0 - a²` by `rfl`-unfolding of `nullVar`; `ring`). Then `ten_var_of_moment`.
* `tensor_chi2_shift`: `shift μ Φ θ = mlExt Φ (μ θ) - mlExt Φ 0` (`rfl`), `tensor_chi2` at `y = μ θ`.
* `tensor_chi2_abs`: `Real.abs_le_sqrt` and `Real.sqrt_mul (nullVar_nonneg Φ)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- The null expectation `mlExt f 0` is the expectation under the fair product law `nullLaw`. -/
private theorem mlExt_zero_eq_nullLaw (f : (ι → Bool) → ℝ) :
    mlExt f 0 = expect nullLaw f := rfl

/-- Null variance written through the first two null moments: `nullVar f = E₀ f² - (E₀ f)²`. -/
private theorem nullVar_eq_moments (f : (ι → Bool) → ℝ) :
    nullVar f = mlExt (fun x => f x ^ 2) 0 - (mlExt f 0) ^ 2 := rfl

/-- Adding a constant `c` shifts the multilinear extension by `c` (`E_y 1 = 1`). -/
private theorem mlExt_add_const (f : (ι → Bool) → ℝ) (c : ℝ) (y : ι → ℝ) :
    mlExt (fun x => f x + c) y = mlExt f y + c := by
  have h := ten_mlExt_add f (fun _ => c) y
  rw [ten_mlExt_const] at h
  exact h

/-- Second moment of a shifted function at the origin: `E₀ (f + c)² = E₀ f² + 2c E₀ f + c²`. -/
private theorem mlExt_sq_shift (f : (ι → Bool) → ℝ) (c : ℝ) :
    mlExt (fun x => (f x + c) ^ 2) 0 = mlExt (fun x => f x ^ 2) 0 + 2 * c * mlExt f 0 + c ^ 2 := by
  have hfun : (fun x => (f x + c) ^ 2) = fun x => (f x ^ 2 + (2 * c) * f x) + c ^ 2 := by
    funext x; ring
  rw [hfun, ten_mlExt_add, ten_mlExt_add, ten_mlExt_smul, ten_mlExt_const]

/-- `tensor_chi2` in moment form: for every real `t`, the shift `Φ + (t - a)` (with `a = E₀ Φ`) is again a
tensor piece, and `ten_moment` gives `(E_y Φ + (t - a))² ≤ P (Var₀ Φ + t²)`, after the moment identities above. -/
private theorem tensor_chi2_shifted_moment (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) (t : ℝ) :
    (mlExt Φ y - mlExt Φ 0 + t) ^ 2 ≤ (∏ r ∈ s, (1 + e r)) * (nullVar Φ + t ^ 2) := by
  have hmem : (fun x => Φ x + (t - mlExt Φ 0)) ∈ tenSpan s W := by
    have h1 := Submodule.add_mem _ hΦ (Submodule.smul_mem _ (t - mlExt Φ 0) (one_mem_tenSpan s W hone))
    convert h1 using 1
    funext x
    simp [smul_eq_mul]
  have h : mlExt (fun x => Φ x + (t - mlExt Φ 0)) y ^ 2
      ≤ (∏ r ∈ s, (1 + e r)) * mlExt (fun x => (Φ x + (t - mlExt Φ 0)) ^ 2) 0 :=
    ten_moment s C hdisj W hdep y e he0 hrow hmem
  have e1 : mlExt (fun x => Φ x + (t - mlExt Φ 0)) y = mlExt Φ y - mlExt Φ 0 + t := by
    rw [mlExt_add_const]; ring
  rw [e1, mlExt_sq_shift] at h
  have hid : mlExt (fun x => Φ x ^ 2) 0 + 2 * (t - mlExt Φ 0) * mlExt Φ 0 + (t - mlExt Φ 0) ^ 2
      = nullVar Φ + t ^ 2 := by
    rw [nullVar_eq_moments]; ring
  rw [hid] at h
  exact h

theorem tensor_chi2 (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    (mlExt Φ y - mlExt Φ 0) ^ 2 ≤ nullVar Φ * (∏ r ∈ s, (1 + e r) - 1) := by
  have hP : 1 ≤ ∏ r ∈ s, (1 + e r) := ten_one_le_prod s e he0
  have hv : 0 ≤ nullVar Φ := nullVar_nonneg Φ
  have h := ten_var_of_moment (u := mlExt Φ y - mlExt Φ 0) (v := nullVar Φ) (P := ∏ r ∈ s, (1 + e r)) hP hv
    (fun t => tensor_chi2_shifted_moment s C hdisj W hdep hone y e he0 hrow hΦ t)
  rw [mul_comm]
  exact h

theorem tensor_chi2_shift (μ : Θ → ι → ℝ) (θ : Θ) (s : Finset κ) (C : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint C) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W)
    (hone : ConstIn s W) (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) (μ θ) (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    shift μ Φ θ ^ 2 ≤ nullVar Φ * (∏ r ∈ s, (1 + e r) - 1) := by
  unfold shift
  exact tensor_chi2 s C hdisj W hdep hone (μ θ) e he0 hrow hΦ

theorem tensor_chi2_abs (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    |mlExt Φ y - mlExt Φ 0| ≤ Real.sqrt (nullVar Φ) * Real.sqrt (∏ r ∈ s, (1 + e r) - 1) := by
  rw [← Real.sqrt_mul (nullVar_nonneg Φ) _]
  exact Real.abs_le_sqrt (tensor_chi2 s C hdisj W hdep hone y e he0 hrow hΦ)

end GwExponent.Algebra
