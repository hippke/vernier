-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Normalising the product of restricted overlaps (package `CCSFactor`)

For `H ≠ 0` and `D = 2^d`: `∏_{c<D} ⟨a, b⟩_c = (H/D)^D · ∏_{c<D} (D ⟨a, b⟩_c / H)`.

Source: CCSPREAD.md sect. 2 ("prod_c G_c(θ, θ*) = A prod_c x_c", `A = (H/D)^D`).

Proof plan. `rw [← Finset.prod_const]`-style: `(H/D)^D = ∏_{c<D} (H/D)` (`Finset.prod_const`, `card_range`),
then `← Finset.prod_mul_distrib` and `Finset.prod_congr rfl` with `field_simp` per factor (`H ≠ 0`,
`(2:ℝ)^d ≠ 0` by `positivity`). Note the exponent of `(H/D)` is the natural number `2^d`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem prod_ccLin_factor (a b : ι → ℝ) (addr : ι → ℕ) (d e : ℕ) {H : ℝ} (hH : H ≠ 0) :
    ∏ c ∈ range (2 ^ d), ccLin a addr e c b =
      (H / (2 : ℝ) ^ d) ^ (2 ^ d) * ∏ c ∈ range (2 ^ d), ((2 : ℝ) ^ d * ccLin a addr e c b / H) := by
  have hD : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hpow : (H / (2 : ℝ) ^ d) ^ (2 ^ d) = ∏ _c ∈ range (2 ^ d), (H / (2 : ℝ) ^ d) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  field_simp

end GwExponent.Algebra
