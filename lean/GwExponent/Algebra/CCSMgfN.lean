-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSMgf1

/-!
# Exponential moment of `devSum` over all colourings (package `CCSMgfN`)

For `D ≥ 1`, `c : Fin D`, `g : Fin n → ℝ` with `|g_l| ≤ B` and `|λ| D B ≤ 1`:

  `∑_{col : Fin n → Fin D} exp(λ · devSum c g col) ≤ D^n · exp(n λ² D B²)`.

Proof plan.
* `exp(λ ∑_l Y_l(col l)) = ∏_l exp(λ Y_l(col l))` (`devSum`, `Finset.mul_sum`, `Real.exp_sum`).
* `∑_{col} ∏_l f_l(col l) = ∏_l ∑_k f_l(k)`: `Finset.prod_univ_sum` (`∏ i, ∑ j ∈ t i, f i j =
  ∑ x ∈ Fintype.piFinset t, ∏ i, f i (x i)`) with `Fintype.piFinset_univ`, read right to left (`.symm`).
* `Finset.prod_le_prod` (nonneg: `Finset.sum_nonneg`, `Real.exp_pos`) with `mgf_one` per factor; then
  `Finset.prod_const`, `card_univ`, `Fintype.card_fin`, `mul_pow`, `← Real.exp_nat_mul`
  (`exp(a)^n = exp(n a)`), `Nat.cast_pow`.
-/

open Finset

namespace GwExponent.Algebra

theorem mgf_devSum {n D : ℕ} (hD : 0 < D) (c : Fin D) (g : Fin n → ℝ) {B s : ℝ} (hg : ∀ l, |g l| ≤ B)
    (hs : |s| * D * B ≤ 1) :
    ∑ col : Fin n → Fin D, Real.exp (s * devSum c g col) ≤
      (D : ℝ) ^ n * Real.exp (n * (s ^ 2 * D * B ^ 2)) := by
  calc ∑ col : Fin n → Fin D, Real.exp (s * devSum c g col)
      = ∑ col : Fin n → Fin D, ∏ l, Real.exp (s * (((D : ℝ) * (if col l = c then 1 else 0) - 1) * g l)) := by
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [devSum, Finset.mul_sum, Real.exp_sum]
    _ = ∏ l : Fin n, ∑ k : Fin D, Real.exp (s * (((D : ℝ) * (if k = c then 1 else 0) - 1) * g l)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ ∏ _l : Fin n, ((D : ℝ) * Real.exp (s ^ 2 * D * B ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun l _ => mgf_one hD c (hg l) hs
    _ = (D : ℝ) ^ n * Real.exp (n * (s ^ 2 * D * B ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_natCast_mul]

end GwExponent.Algebra
