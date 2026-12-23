-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenPatch
import GwExponent.Algebra.LevLinear
import GwExponent.Algebra.Walsh

/-!
# Row spaces with an orthonormal centred basis (package `TenOrthRow`)

For a null-orthonormal family `v` of null-centred functions:
* `rowBound_alphaSq`: `RowBound (rowSpace v) (μ θ) (alphaSq μ v θ)`, i.e. every `φ = c + ∑ aᵢ vᵢ` has
  `u_φ(θ)² ≤ (∑ᵢ u_{vᵢ}(θ)²) · Var₀ φ` (Cauchy-Schwarz; `alphaSq` is the best constant by `lev_alphaSq_isGreatest`).
  This is the `e_r(θ) = ‖Π_{W_r^c}(L_θ - 1)‖²` of DETQ Thm T (a) and Lemma F8.
* `span_depOn`: the span of functions depending only on `C` depends only on `C`; `rowSpace_depOn`.
* `one_mem_rowSpace`: `1 ∈ rowSpace v`.
* `alphaSq_nonneg'`: `0 ≤ alphaSq μ v θ`.
Source: DETQ.md sect. 1, Thm T (a), Lemma F8 (definition of `e_W`).

Proof plan.
* `span_depOn`: `Submodule.span_induction`; `DepOn` is closed under `0`, `+`, `•` (`intro x x' h; simp [hf x x' h]`).
* `rowSpace_depOn`: `span_depOn` with the set `insert 1 (range v)` (the constant depends on nothing:
  `Set.mem_insert_iff`, `Set.mem_range`).
* `one_mem_rowSpace`: `Submodule.subset_span (Set.mem_insert _ _)`.
* `rowBound_alphaSq`: `Submodule.mem_span_insert` gives `φ = c • 1 + z`, `z ∈ span (range v)`; `lev_mem_span_iff`
  gives `z = ∑ aᵢ vᵢ`. Then `shift μ φ θ = ∑ aᵢ shift μ (v i) θ` (constants have zero shift:
  `ten_mlExt_add`, `ten_mlExt_smul`, `ten_mlExt_const` of TenPatch give `mlExt (c • 1 + z) y = c + mlExt z y` for every
  `y`; then `lev_shift_lin`).
  `nullVar φ = nullVar z = E₀ z² = ∑ aᵢ²` (`E₀ z = ∑ aᵢ E₀ vᵢ = 0` by `lev_mlExt_lin`; `lev_nullVar_of_centred`,
  `lev_normSq_lin`; the variance is shift invariant: unfold `nullVar`, expand `(c + z)²` with the TenPatch lemmas).
  Finally `Finset.sum_mul_sq_le_sq_mul_sq` and `mul_comm` (as in `lev_shift_sq_le_alphaSq`).
* `alphaSq_nonneg'`: `Finset.sum_nonneg` of squares (or `lev_alphaSq_nonneg`, LevAlpha).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Adding a constant shifts the multilinear extension by that constant: `F(c + z) = c + F(z)` at every `y`. -/
private theorem mlExt_const_add (c : ℝ) (z : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => c + z x) y = c + mlExt z y := by
  have h := ten_mlExt_add (fun _ : ι → Bool => c) z y
  rw [ten_mlExt_const] at h
  exact h

/-- The null variance is invariant under adding a constant. -/
private theorem nullVar_const_add (c : ℝ) (z : (ι → Bool) → ℝ) :
    nullVar (fun x => c + z x) = nullVar z := by
  have hn : ∀ f : (ι → Bool) → ℝ, nullVar f = mlExt (fun x => f x ^ 2) 0 - (mlExt f 0) ^ 2 := fun f => rfl
  have h1 : mlExt (fun x => c + z x) 0 = c + mlExt z 0 := mlExt_const_add c z 0
  have h2 : mlExt (fun x => (c + z x) ^ 2) 0
      = c ^ 2 + 2 * c * mlExt z 0 + mlExt (fun x => z x ^ 2) 0 := by
    have e : (fun x => (c + z x) ^ 2) = fun x => (c ^ 2 + 2 * c * z x) + z x ^ 2 := by
      funext x
      ring
    rw [e, ten_mlExt_add, ten_mlExt_add, ten_mlExt_const, ten_mlExt_smul]
  rw [hn, hn, h1, h2]
  ring

/-- A constant shift does not change the response `ΔF(θ)`. -/
private theorem shift_const_add (μ : Θ → ι → ℝ) (c : ℝ) (z : (ι → Bool) → ℝ) (θ : Θ) :
    shift μ (fun x => c + z x) θ = shift μ z θ := by
  unfold shift
  rw [mlExt_const_add, mlExt_const_add]
  ring

theorem span_depOn {C : Finset ι} {S : Set ((ι → Bool) → ℝ)} (hS : ∀ f ∈ S, DepOn C f)
    {φ : (ι → Bool) → ℝ} (hφ : φ ∈ Submodule.span ℝ S) : DepOn C φ := by
  refine Submodule.span_induction (p := fun x _ => DepOn C x) ?_ ?_ ?_ ?_ hφ
  · intro x hx
    exact hS x hx
  · intro x x' _
    rfl
  · intro x y _ _ hx hy a a' h
    simp only [Pi.add_apply]
    rw [hx a a' h, hy a a' h]
  · intro r x _ hx a a' h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx a a' h]

theorem rowSpace_depOn {C : Finset ι} {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : ∀ i, DepOn C (v i))
    {φ : (ι → Bool) → ℝ} (hφ : φ ∈ rowSpace v) : DepOn C φ := by
  refine span_depOn ?_ hφ
  intro f hf
  rcases hf with rfl | ⟨i, rfl⟩
  · intro x x' _
    rfl
  · exact hv i

theorem one_mem_rowSpace {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) :
    (fun _ : ι → Bool => (1 : ℝ)) ∈ rowSpace v := by
  unfold rowSpace
  exact Submodule.subset_span (Set.mem_insert _ _)

theorem alphaSq_nonneg' (μ : Θ → ι → ℝ) {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (θ : Θ) :
    0 ≤ alphaSq μ v θ := by
  unfold alphaSq
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

theorem rowBound_alphaSq (μ : Θ → ι → ℝ) {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    (hc : ∀ i, mlExt (v i) 0 = 0) (θ : Θ) :
    RowBound (rowSpace v) (μ θ) (alphaSq μ v θ) := by
  unfold RowBound
  intro φ hφ
  have hφ' : φ ∈ Submodule.span ℝ (insert (fun _ : ι → Bool => (1 : ℝ)) (Set.range v)) := hφ
  obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.1 hφ'
  obtain ⟨a, rfl⟩ := (lev_mem_span_iff v z).1 hz
  have hφfun : c • (fun _ : ι → Bool => (1 : ℝ)) + (fun x => ∑ r, a r * v r x)
      = fun x => c + ∑ r, a r * v r x := by
    funext x
    simp
  rw [hφfun]
  show shift μ (fun x => c + ∑ r, a r * v r x) θ ^ 2
      ≤ alphaSq μ v θ * nullVar (fun x => c + ∑ r, a r * v r x)
  rw [shift_const_add, nullVar_const_add, lev_shift_lin μ a v θ]
  have hcent : mlExt (fun x => ∑ r, a r * v r x) 0 = 0 := by
    rw [lev_mlExt_lin]
    simp [hc]
  rw [lev_nullVar_of_centred hcent, lev_normSq_lin hv a]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R)) a (fun r => shift μ (v r) θ)
  unfold alphaSq
  rw [mul_comm (∑ r, shift μ (v r) θ ^ 2)]
  exact hcs

end GwExponent.Algebra
