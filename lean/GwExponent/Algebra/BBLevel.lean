-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBTensor
import GwExponent.Algebra.BBFourier

/-!
# Level inequality (package `BBLevel`, part BB)

Statements. For `0 < r ≤ 1`, `f ≥ 0` on the cube and every `j`:
* `bb_level_sq`: `r^j ‖f_j‖² ≤ ‖f‖²_{1+r}`  (`‖f_j‖² = degNormSq f j = ∑_{|S|=j} f̂(S)²`);
* `bb_level`:    `√‖f_j‖² ≤ (1/r)^{j/2} ‖f‖_{1+r}`  (real power `j/2`).
This is ROUTING's `(∑_{|S|=j} f̂(S)²)^{1/2} ≤ ρ^{-j} ‖f‖_{1+ρ²}` with `ρ² = r`. Numerics: `check_bb.py` (`level`).

Proof plan.
* `bb_level_sq`:
  `r^j degNormSq f j = ∑_{S ∈ powersetCard j univ} r^{|S|} f̂(S)²` (`Finset.mul_sum`, `Finset.mem_powersetCard.1 hS |>.2`)
  `≤ ∑_S r^{|S|} f̂(S)²` (`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.subset_univ`, terms `≥ 0`:
  `mul_nonneg (pow_nonneg hr0.le _) (sq_nonneg _)`)
  `= corrForm r f f` (`corrForm_eq_walsh`, `sq`) `≤ ‖f‖ ‖f‖` (`bb_tensor hr0 hr1 f f hf hf`) `= ‖f‖²` (`sq`).
* `bb_level`: from `bb_level_sq`, `degNormSq f j ≤ (r⁻¹)^j ‖f‖²` (divide by `r^j > 0`, `inv_pow`, `le_div_iff₀`).
  Take `Real.sqrt_le_sqrt`, `Real.sqrt_mul (pow_nonneg ..)`, `Real.sqrt_sq (cubeNorm_nonneg _ hf)`, and
  `√((r⁻¹)^j) = (r⁻¹)^{(j:ℝ)/2}` (`Real.sqrt_eq_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul (inv_nonneg ..)`,
  `(j:ℝ) * (1/2) = j/2` by `ring`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bb_level_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (j : ℕ) : r ^ j * degNormSq f j ≤ cubeNorm (1 + r) f ^ 2 := by
  -- the degree-`j` mass, weighted by `r^j`, is a partial sum of the full weighted Walsh sum
  have h1 : r ^ j * degNormSq f j
      = ∑ S ∈ (univ : Finset ι).powersetCard j, r ^ S.card * walsh f S ^ 2 := by
    unfold degNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_powersetCard.1 hS).2]
  -- dropping the sets of other sizes only decreases a sum of nonnegative terms
  have h2 : ∑ S ∈ (univ : Finset ι).powersetCard j, r ^ S.card * walsh f S ^ 2
      ≤ ∑ S : Finset ι, r ^ S.card * walsh f S ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => ?_
    exact mul_nonneg (pow_nonneg hr0.le _) (sq_nonneg _)
  -- the full weighted sum is the correlation form `corrForm r f f`
  have h3 : ∑ S : Finset ι, r ^ S.card * walsh f S ^ 2 = corrForm r f f := by
    rw [corrForm_eq_walsh]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  -- the tensorisation bound bounds the correlation form by the squared cube norm
  have h4 : corrForm r f f ≤ cubeNorm (1 + r) f * cubeNorm (1 + r) f :=
    bb_tensor hr0 hr1 f f hf hf
  have h5 : cubeNorm (1 + r) f * cubeNorm (1 + r) f = cubeNorm (1 + r) f ^ 2 := by ring
  rw [h1]
  linarith

theorem bb_level {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (f : (ι → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (j : ℕ) : Real.sqrt (degNormSq f j) ≤ r⁻¹ ^ ((j : ℝ) / 2) * cubeNorm (1 + r) f := by
  have hN : 0 ≤ cubeNorm (1 + r) f := cubeNorm_nonneg _ hf
  have hrpow : 0 < r ^ j := pow_pos hr0 j
  have hsq := bb_level_sq hr0 hr1 f hf j
  -- divide the level inequality by `r^j` to bound the degree-`j` mass directly
  have hD : degNormSq f j ≤ r⁻¹ ^ j * cubeNorm (1 + r) f ^ 2 := by
    rw [inv_pow, le_inv_mul_iff₀ hrpow]
    exact hsq
  -- `√((r⁻¹)^j) = (r⁻¹)^(j/2)`
  have hsqrtpow : Real.sqrt (r⁻¹ ^ j) = r⁻¹ ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hr0.le)]
    congr 1
    ring
  calc Real.sqrt (degNormSq f j) ≤ Real.sqrt (r⁻¹ ^ j * cubeNorm (1 + r) f ^ 2) :=
        Real.sqrt_le_sqrt hD
    _ = Real.sqrt (r⁻¹ ^ j) * cubeNorm (1 + r) f := by
        rw [Real.sqrt_mul (pow_nonneg (inv_nonneg.2 hr0.le) _), Real.sqrt_sq hN]
    _ = r⁻¹ ^ ((j : ℝ) / 2) * cubeNorm (1 + r) f := by rw [hsqrtpow]

end GwExponent.Algebra
