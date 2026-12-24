-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgDefs

/-!
# The Walsh-Hadamard transform on the input space (package `QgWalsh`)

Statements.
* `walsh` is linear and an involution: `walsh (walsh φ) = φ`;
* `walsh (single 0 1) = unif n`, `‖unif n‖ = 1`, `inner (unif n) φ = 2^{-n/2} ∑_x φ x`;
* `walsh (phaseOr zeroPred (walsh φ)) = - reflAbout (unif n) φ` (the conjugated phase flip of `|0⟩` is minus the
  Grover diffusion `2|s⟩⟨s| - I`).

Source: standard (Grover 1996).

Proof plan.
1. Orthogonality: `∑_y (-1)^{|x∧y|} (-1)^{|y∧z|} = 2^n [x = z]`.  `(-1)^{|x∧y|} = ∏_i (if x i && y i then -1 else 1)`
   (`Finset.prod_ite`, `Finset.card_filter`, `pow_card`-style `Finset.prod_pow_eq_pow_sum`), then
   `Finset.prod_univ_sum`/`Fintype.piFinset_univ` (`∑_y ∏_i g_i(y_i) = ∏_i ∑_b g_i(b)`), each factor is `2` if
   `x i = z i` and `0` otherwise.  (Similar to `GwExponent/Algebra/Walsh.lean`, step 4.)
2. Involution: expand, `Finset.sum_comm`, 1, `(√(2^n))⁻¹^2 · 2^n = 1`.
3. `walsh (single 0 1)`: only `x = 0` contributes, sign `1`.  `norm_unif`: `EuclideanSpace.norm_eq`,
   `∑_x 2^{-n} = 1` (`Fintype.card_fun`, `Fintype.card_bool`).
4. `phaseOr zeroPred χ = χ - 2 χ(0) single 0` (pointwise).  Apply `walsh` (linear), use 2 and 3 with
   `(walsh φ) 0 = 2^{-n/2} ∑_x φ x = inner (unif n) φ` (`PiLp.inner_apply`, real coefficients, `conj` of a real).
   Hence the result is `φ - 2 ⟨s,φ⟩ s = - reflAbout s φ` (`reflAbout`, `neg_sub`).
-/

namespace GwPaper.Qg

variable {n : ℕ}

private def wg (a b : Bool) : ℂ := if a && b then -1 else 1

private lemma kernel_prod (x y : Fin n → Bool) :
    (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card = ∏ i, wg (x i) (y i) := by
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold wg
  split_ifs <;> simp_all

private lemma wg_sum (a c : Bool) : ∑ b : Bool, wg a b * wg b c = if a = c then 2 else 0 := by
  cases a <;> cases c <;> simp [wg, Fintype.sum_bool] <;> norm_num

private lemma orth_kernel (x z : Fin n → Bool) :
    ∑ y : Fin n → Bool, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card *
        (-1 : ℂ) ^ (Finset.univ.filter (fun i => y i && z i)).card
      = if x = z then (2 : ℂ) ^ n else 0 := by
  simp only [kernel_prod]
  calc ∑ y : Fin n → Bool, (∏ i, wg (x i) (y i)) * (∏ i, wg (y i) (z i))
      = ∑ y : Fin n → Bool, ∏ i, (wg (x i) (y i) * wg (y i) (z i)) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, wg (x i) b * wg b (z i) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ i, (if x i = z i then (2:ℂ) else 0) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        exact wg_sum (x i) (z i)
    _ = if x = z then (2:ℂ) ^ n else 0 := by
        by_cases h : x = z
        · subst h; simp [Finset.prod_const]
        · obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
            by_contra hc; push_neg at hc; exact h (funext hc)
          rw [if_neg h]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

private lemma hc_sq : ((Real.sqrt ((2:ℝ) ^ n))⁻¹ : ℂ) ^ 2 * (2:ℂ) ^ n = 1 := by
  have h2 : Real.sqrt ((2:ℝ) ^ n) ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
  have h : ((Real.sqrt ((2:ℝ) ^ n))⁻¹) ^ 2 * (2:ℝ) ^ n = 1 := by
    rw [inv_pow, h2]; exact inv_mul_cancel₀ (by positivity)
  exact_mod_cast h

private lemma walsh_apply (φ : InSpace n) (y : Fin n → Bool) :
    walsh φ y = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ x, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * φ x := by
  rfl

theorem walsh_add (φ χ : InSpace n) : walsh (φ + χ) = walsh φ + walsh χ := by
  ext y
  simp only [walsh_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem walsh_smul (c : ℂ) (φ : InSpace n) : walsh (c • φ) = c • walsh φ := by
  ext y
  simp only [walsh_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

theorem walsh_walsh (φ : InSpace n) : walsh (walsh φ) = φ := by
  ext z
  have h1 : walsh (walsh φ) z = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ y : Fin n → Bool, (-1 : ℂ) ^ (Finset.univ.filter (fun i => y i && z i)).card * (((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ x, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * φ x) := by
    rw [walsh_apply]
    simp only [walsh_apply]
  rw [h1]
  have h2 : ∑ y : Fin n → Bool, (-1 : ℂ) ^ (Finset.univ.filter (fun i => y i && z i)).card * (((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ x, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * φ x)
      = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ x, (∑ y : Fin n → Bool, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * (-1 : ℂ) ^ (Finset.univ.filter (fun i => y i && z i)).card) * φ x := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  rw [h2]
  simp only [orth_kernel, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linear_combination (φ z) * hc_sq

theorem walsh_single_zero : walsh (EuclideanSpace.single (zeroStr (Fin n)) (1 : ℂ)) = unif n := by
  ext y
  rw [walsh_apply]
  simp [PiLp.single_apply, unif, zeroStr]

theorem norm_unif : ‖unif n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ x : Fin n → Bool, ‖(unif n) x‖ ^ 2 = ((2:ℝ) ^ n)⁻¹ := by
    intro x
    simp only [unif, PiLp.toLp_apply]
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), Real.sqrt_one]

theorem inner_unif (φ : InSpace n) :
    inner ℂ (unif n) φ = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ∑ x, φ x := by
  simp [PiLp.inner_apply, unif, Finset.mul_sum, mul_comm]

theorem walsh_phaseZero_walsh (φ : InSpace n) :
    walsh (phaseOr zeroPred (walsh φ)) = - reflAbout (unif n) φ := by
  have hpt : phaseOr zeroPred (walsh φ) = walsh φ + (-(2 * walsh φ (zeroStr (Fin n)))) •
      EuclideanSpace.single (zeroStr (Fin n)) (1:ℂ) := by
    ext x
    simp only [phaseOr, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hx : x = zeroStr (Fin n)
    · subst hx; simp [zeroPred, zeroStr]; ring
    · have hz : zeroPred x = false := by
        unfold zeroPred
        rw [decide_eq_false_iff_not]
        intro h; apply hx; funext i; simpa [zeroStr] using h i
      simp [hz, hx]
  have h0 : walsh φ (zeroStr (Fin n)) = inner ℂ (unif n) φ := by
    rw [inner_unif, walsh_apply]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp [zeroStr]
  rw [hpt, walsh_add, walsh_smul, walsh_walsh, walsh_single_zero, h0]
  ext y
  simp only [reflAbout, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul, unif, PiLp.toLp_apply]
  ring

end GwPaper.Qg
