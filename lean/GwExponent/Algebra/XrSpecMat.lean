-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrDefs

/-!
# Spectral matrices `∑ cᵢ bᵢ bᵢᵀ` (package `XrSpecMat`)

Source: design of part Xr (matrix layer; `A⁺`, `(A⁺)²` as kernels of the footprint conditions, CROSSCORR.md sect. 2
Step 4 / G1CLASS_S.md sect. 4 counts with `B = A⁺`, `B = (A⁺)²`).
For an orthonormal basis `b` of `Sp d` and weights `c`:

* `xrSpecMat_qf`: `sᵀ (∑ cᵢ bᵢbᵢᵀ) s = ∑ cᵢ ⟨bᵢ, s⟩²`.
* `xrSpecMat_frob2`: `‖∑ cᵢ bᵢbᵢᵀ‖_F² = ∑ cᵢ²`.
* `xrSpecMat_posSemidef`: positive semidefinite when all `cᵢ ≥ 0`.
* `xrSpecMat_smul`: `xrSpecMat b (r • c) = r • xrSpecMat b c`.

Proof plan.
* `qf`: `qf M s = ∑_j ∑_k s_j M_jk s_k = ∑_i cᵢ (∑_j bᵢ_j s_j)²` (`Finset.sum_comm`, `Finset.mul_sum`, `sq`,
  `Finset.sum_mul_sum`); `⟨bᵢ, s⟩ = ∑_j bᵢ_j s_j` (`EuclideanSpace.inner_eq_star_dotProduct` or `PiLp.inner_apply`,
  `RCLike.inner_apply`, `conj_trivial`).
* `frob2`: expand the square, swap sums, `∑_j bᵢ_j bᵢ'_j = ⟨bᵢ, bᵢ'⟩ = if i = i' then 1 else 0`
  (`b.orthonormal`, `orthonormal_iff_ite`), `Finset.sum_ite_eq`.
* PSD: `xrSpecMat b c = ∑ᵢ cᵢ • vecMulVec (bᵢ) (bᵢ)` (`Matrix.ext`, `Matrix.sum_apply`, `vecMulVec_apply`);
  `Matrix.posSemidef_vecMulVec_self_star` (or `PosSemidef` of `col * colᵀ`: `Matrix.posSemidef_self_mul_conjTranspose`),
  `Matrix.PosSemidef.smul` (`cᵢ ≥ 0`), `Matrix.PosSemidef.add`, `Matrix.PosSemidef.zero`, `Finset.sum_induction`.
  Alternatively `Matrix.PosSemidef` via `isHermitian` (symmetric by `mul_comm`) and the quadratic form
  `∑ cᵢ ⟨bᵢ, x⟩² ≥ 0` (`Matrix.posSemidef_iff_dotProduct_mulVec` / the `Finsupp` form of the definition).
* smul: `Matrix.ext`, `Finset.mul_sum`, `ring`.
-/

open scoped Matrix

namespace GwExponent.Algebra

variable {d : ℕ}

/-- The inner product on `Sp d` as a coordinate sum. -/
private lemma inner_eq_sum (u s : Sp d) : inner ℝ u s = ∑ j, u j * s j := by
  simp [PiLp.inner_apply, mul_comm]

/-- Orthonormality of the basis in coordinates. -/
private lemma sum_orth (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (i i' : Fin d) :
    ∑ j, b i j * b i' j = if i = i' then 1 else 0 := by
  have := (orthonormal_iff_ite.mp b.orthonormal) i i'
  rw [inner_eq_sum] at this
  exact this

/-- Move the innermost sum of a triple sum to the outside. -/
private lemma sum3_cycle (f : Fin d → Fin d → Fin d → ℝ) :
    ∑ j, ∑ k, ∑ i, f i j k = ∑ i, ∑ j, ∑ k, f i j k := by
  calc ∑ j, ∑ k, ∑ i, f i j k = ∑ j, ∑ i, ∑ k, f i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, f i j k := Finset.sum_comm

theorem xrSpecMat_qf (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) (s : Sp d) :
    qf (xrSpecMat b c) s = ∑ i, c i * (inner ℝ (b i) s) ^ 2 := by
  have h : ∀ i, c i * (inner ℝ (b i) s) ^ 2
      = ∑ j, ∑ k, s j * (c i * b i j * b i k) * s k := by
    intro i
    rw [inner_eq_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  unfold qf xrSpecMat
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum3_cycle fun i j k => s j * (c i * b i j * b i k) * s k

theorem xrSpecMat_frob2 (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) :
    frob2 (xrSpecMat b c) = ∑ i, c i ^ 2 := by
  have h : ∀ j k, (∑ i, c i * b i j * b i k) ^ 2
      = ∑ i, ∑ i', c i * c i' * ((b i j * b i' j) * (b i k * b i' k)) := by
    intro j k
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have h2 : ∀ i i', ∑ j, ∑ k, c i * c i' * ((b i j * b i' j) * (b i k * b i' k))
      = c i * c i' * (if i = i' then 1 else 0) ^ 2 := by
    intro i i'
    rw [← sum_orth b i i', sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  unfold frob2 xrSpecMat
  simp only [Matrix.of_apply, h]
  rw [sum3_cycle fun i j k => ∑ i', c i * c i' * ((b i j * b i' j) * (b i k * b i' k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum3_cycle fun i' j k => c i * c i' * ((b i j * b i' j) * (b i k * b i' k))]
  simp_rw [h2]
  simp [sq]

theorem xrSpecMat_posSemidef (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ)
    (hc : ∀ i, 0 ≤ c i) : (xrSpecMat b c).PosSemidef := by
  have hsum : xrSpecMat b c = ∑ i, c i • Matrix.vecMulVec (fun j => b i j) (fun j => b i j) := by
    ext j k
    simp [xrSpecMat, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]
  rw [hsum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star (fun j => b i j)).smul (hc i)

theorem xrSpecMat_smul (b : OrthonormalBasis (Fin d) ℝ (Sp d)) (c : Fin d → ℝ) (r : ℝ) :
    xrSpecMat b (fun i => r * c i) = r • xrSpecMat b c := by
  ext j k
  simp only [xrSpecMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end GwExponent.Algebra
