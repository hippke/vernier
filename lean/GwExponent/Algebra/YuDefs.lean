-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Footprint.Defs

/-!
# Part Yu: definitions for the matching upper bound (exhaustive matched-filter search)

Source: `THEOREM.md` sect. 8 ("Matching exponent"), model in sect. 1.

All definitions are complete (no sorry). The only proofs in this file are the two matrix facts that a `Gate`
needs (`yuPairMat_psd`, `yuPairMat_frob`), the fields of the one-shot search `yuOneShot` and `yuThr_nonneg`.

* `yuClass S a c D`: the search class of `exponent_twelve`, verbatim (at most `D^a` gates, every activation and
  the alarm event a union of at most `D^a` clauses of width at most `(log D)^c`).
* The parameter grid. `yuStep T k = 1/(6 T^k)` (spacing in the `k`-th phase coordinate), `yuCount w h = ⌊w/h⌋₊ + 1`
  points per axis, index type `yuIdx lo hi T` (a product of three `Fin`s), grid point
  `yuPoint lo hi T k = lo + (k₁ h₁, k₂ h₂, k₃ h₃)`. `yuKbox lo hi = ∏ₖ (6 (hiₖ - loₖ) + 1)`, so that the grid has at most
  `yuKbox lo hi * T^6` points for `T ≥ 1` (`yu_grid_card`).
* The template of a parameter: `yuTemplate t lam j = n^{-1/2} e^{2πi lam·p(t_j)}` (unit vector in `ℂ^n`).
* The gate matrix: `yuPairMat v w = (vvᵀ + wwᵀ)/√2`. For orthonormal `v, w` it is PSD with Frobenius norm 1; the
  matched-filter gate of a parameter uses `v = U e`, `w = U (i e)` with `e` the template (`YuBank.lean`).
* Thresholds. `yuThr α N = 4 max(1, log(2N/α)) + 1` (a union bound over `N` gates at level `α` with the Gaussian
  quadratic tail `score_tail`), and `yuReq α π N = 2 yuThr α N + 8 max(1, log(4/(1-π))) + 32 log(2/(1-π))`: a gate whose
  signal response `ν = sᵀAs` is at least `yuReq` passes with probability at least `π`.
* `yuOneShot bank`: the exhaustive search over a finite bank: every gate is activated by the empty clause
  (constant true), every gate is evaluated on every input, the alarm is "some gate passes", the alarm event is the
  union of the singleton clauses. Cost = number of gates on every input.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- The search class of `exponent_twelve` (its hypotheses on the search, verbatim). -/
def yuClass {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Search d ι) (a c D : ℝ) : Prop :=
  (Fintype.card ι : ℝ) ≤ D ^ a ∧
    (∀ i, ((S.act i).clauses.card : ℝ) ≤ D ^ a ∧
      ∀ cl ∈ (S.act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c) ∧
    ((S.alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
      ∀ cl ∈ S.alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c)

/-! ### The parameter grid -/

/-- Grid spacing in the `k`-th phase coordinate: `1 / (6 T^k)`. -/
noncomputable def yuStep (T : ℝ) (k : ℕ) : ℝ := 1 / (6 * T ^ k)

/-- Number of grid points on an axis of width `w` with spacing `h`. -/
noncomputable def yuCount (w h : ℝ) : ℕ := ⌊w / h⌋₊ + 1

/-- Index type of the grid in the box `[lo, hi]` at span `T`. -/
noncomputable abbrev yuIdx (lo hi : ℝ × ℝ × ℝ) (T : ℝ) : Type :=
  Fin (yuCount (hi.1 - lo.1) (yuStep T 1)) × Fin (yuCount (hi.2.1 - lo.2.1) (yuStep T 2)) ×
    Fin (yuCount (hi.2.2 - lo.2.2) (yuStep T 3))

/-- The grid point of index `k`. -/
noncomputable def yuPoint (lo hi : ℝ × ℝ × ℝ) (T : ℝ) (k : yuIdx lo hi T) : ℝ × ℝ × ℝ :=
  (lo.1 + ((k.1 : ℕ) : ℝ) * yuStep T 1, lo.2.1 + ((k.2.1 : ℕ) : ℝ) * yuStep T 2,
    lo.2.2 + ((k.2.2 : ℕ) : ℝ) * yuStep T 3)

/-- Box constant: the grid has at most `yuKbox lo hi * T^6` points for `T ≥ 1`. -/
def yuKbox (lo hi : ℝ × ℝ × ℝ) : ℝ :=
  (6 * (hi.1 - lo.1) + 1) * (6 * (hi.2.1 - lo.2.1) + 1) * (6 * (hi.2.2 - lo.2.2) + 1)

/-! ### Thresholds -/

/-- Gate threshold for a union bound over `N` gates at level `α`. -/
noncomputable def yuThr (α N : ℝ) : ℝ := 4 * max 1 (Real.log (2 * N / α)) + 1

/-- Required signal response for detection probability `π` at threshold `yuThr α N`. -/
noncomputable def yuReq (α π N : ℝ) : ℝ :=
  2 * yuThr α N + 8 * max 1 (Real.log (4 / (1 - π))) + 32 * Real.log (2 / (1 - π))

theorem yuThr_nonneg (α N : ℝ) : 0 ≤ yuThr α N := by
  unfold yuThr
  have h := le_max_left (1 : ℝ) (Real.log (2 * N / α))
  linarith

/-! ### Templates and the rank-two gate matrix -/

/-- The unit template of parameter `lam`: `n^{-1/2} e^{2πi lam·p(t_j)}`. -/
noncomputable def yuTemplate {n : ℕ} (t : Fin n → ℝ) (lam : ℝ × ℝ × ℝ) : Fin n → ℂ :=
  fun j => (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))

/-- The rank-two matrix `(v vᵀ + w wᵀ) / √2`. -/
noncomputable def yuPairMat {d : ℕ} (v w : Sp d) : Matrix (Fin d) (Fin d) ℝ :=
  (Real.sqrt 2)⁻¹ • (Matrix.vecMulVec (fun a => v a) (fun a => v a) +
    Matrix.vecMulVec (fun a => w a) (fun a => w a))

theorem yuPairMat_psd {d : ℕ} (v w : Sp d) : (yuPairMat v w).PosSemidef := by
  unfold yuPairMat
  have hv := Matrix.posSemidef_vecMulVec_self_star (fun a => v a)
  have hw := Matrix.posSemidef_vecMulVec_self_star (fun a => w a)
  rw [star_trivial] at hv hw
  exact (hv.add hw).smul (inv_nonneg.2 (Real.sqrt_nonneg 2))

theorem yuPairMat_frob {d : ℕ} (v w : Sp d) (hv : ∑ a, v a ^ 2 = 1) (hw : ∑ a, w a ^ 2 = 1)
    (hvw : ∑ a, v a * w a = 0) : frob2 (yuPairMat v w) = 1 := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have e1 : frob2 (yuPairMat v w) = ∑ a, ∑ b, (1 / 2 * (v a ^ 2 * v b ^ 2) +
      v a * w a * (v b * w b) + 1 / 2 * (w a ^ 2 * w b ^ 2)) := by
    unfold frob2 yuPairMat
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [mul_pow, hs]
    ring
  rw [e1]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv, hw, hvw]
  norm_num

/-! ### The exhaustive one-shot search -/

/-- The exhaustive search over a finite bank: all gates unconditionally activated and evaluated, alarm iff some
gate passes, alarm event = union of the singleton clauses. -/
noncomputable def yuOneShot {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (bank : ι → Gate d) :
    Search d ι where
  bank := bank
  act := fun _ => ⟨{∅}⟩
  alarmEv := ⟨Finset.univ.image (fun i => ({i} : Finset ι))⟩
  run := fun _ => Finset.univ.toList
  alarm := fun x => ∃ i, (bank i).Pass 0 x
  run_nodup := fun _ => Finset.nodup_toList _
  witness := fun _ _ _ => ⟨∅, Finset.mem_singleton_self _, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  alarm_witness := fun _ ⟨i, hi⟩ => ⟨{i}, Finset.mem_image_of_mem _ (Finset.mem_univ i), fun j hj => by
    rw [Finset.mem_singleton] at hj
    subst hj
    exact ⟨hi, Finset.mem_toList.2 (Finset.mem_univ _)⟩⟩
  exhaustive := fun _ _ i _ => Finset.mem_toList.2 (Finset.mem_univ i)

end GwExponent.Algebra
