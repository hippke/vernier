-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CdDefs

/-!
# CdQuartic: `cdM4 y ≤ (168/25) cdV y²` (package)

Mathematics: `F = (168/25) V² - M4` is a ternary quartic form, even in `y 1` (write `a = y 0, b = y 1, c = y 2`):
`F = 41a⁴/75 + 1068a³c/875 + 104a²b²/875 + 1966a²c²/1875 + 272ab²c/13125 + 556ac³/1375 + 1424b⁴/39375
     - 2216b²c²/86625 + 137c⁴/2275`. It is strictly positive on the sphere
(the directional maximum of `M4/V²` is 6.5723 < 6.72) and has a positive-definite Gram matrix in the monomials
`(a², b², c², ab, ac, bc)` (min eigenvalue 3.3e-4 with the free parameters found:
`Q[0,1] ≈ -0.0195, Q[0,2] ≈ 0.1576, Q[1,2] ≈ -0.0245`, mixed `≈ 0.0087, -0.0496, -0.0049`).

Plan (either route).
1. SOS: round the Gram matrix to rationals (margin 3e-4 absorbs rounding), compute an `LDLᵀ` decomposition in exact
   rationals (Python/sympy, record it in the header), and prove `F = ∑ dᵢ (ℓᵢ)²` by `ring`, then `positivity`.
2. Or `nlinarith` with the hint products `sq_nonneg (a^2 - k₁ a c + k₂ c^2)`, `sq_nonneg (b * a)`, `sq_nonneg (b * c)`,
   `mul_nonneg (sq_nonneg b) (sq_nonneg (a + k c))`: since `F` is even in `b`, `F = F₀(a,c) + b² F₁(a,c) + b⁴ F₂` with
   `F₂ = 1424/39375 > 0`; it suffices that `F₀ ≥ 0` (binary quartic) and `4 F₀ F₂ ≥ F₁²` where `F₁ < 0`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem cd_M4_le (y : Θ) : cdM4 y ≤ 168 / 25 * cdV y ^ 2 := by
  unfold cdM4 cdV
  generalize y 0 = a
  generalize y 1 = b
  generalize y 2 = c
  have key : 168 / 25 * ((a + 3 * c / 5) ^ 2 / 3 + 4 * b ^ 2 / 45 + 4 * c ^ 2 / 175) ^ 2 -
      (a ^ 4 / 5 + 4 * a ^ 3 * c / 7 + 88 * a ^ 2 * b ^ 2 / 315 + 2 * a ^ 2 * c ^ 2 / 3 +
        16 * a * b ^ 2 * c / 35 + 4 * a * c ^ 3 / 11 + 16 * b ^ 4 / 945 +
        136 * b ^ 2 * c ^ 2 / 693 + c ^ 4 / 13) =
      (41/75) * (a^2 + 1602*a*c/1435 - 117*b^2/3280 + 261*b*c/16400 + 591*c^2/2050)^2
      + (2931767/82656000) * (-11501856*a*c/14658835 + b^2 + 641277*b*c/73294175 - 39010104*c^2/73294175)^2
      + (98734849523/20843031015625) * (-1634093631625*a*b/1579757592368 + 2620208201260*a*c/1086083344753 - 781354674009*b*c/1579757592368 + c^2)^2
      + (675833091200761/4423321258630400) * (a*b + 3796906497241648*a*c/185854100080209275 + 3817658728708519*b*c/10137496368011415)^2
      + (479517757694229266632/187828799893561498546875) * (a*c - 34545645000264256705*b*c/959035515388458533264)^2
      + (74252933891829640969997/166152903041050440887988000) * (b*c)^2 := by
    ring
  have h : 0 ≤ (41/75) * (a^2 + 1602*a*c/1435 - 117*b^2/3280 + 261*b*c/16400 + 591*c^2/2050)^2
      + (2931767/82656000) * (-11501856*a*c/14658835 + b^2 + 641277*b*c/73294175 - 39010104*c^2/73294175)^2
      + (98734849523/20843031015625) * (-1634093631625*a*b/1579757592368 + 2620208201260*a*c/1086083344753 - 781354674009*b*c/1579757592368 + c^2)^2
      + (675833091200761/4423321258630400) * (a*b + 3796906497241648*a*c/185854100080209275 + 3817658728708519*b*c/10137496368011415)^2
      + (479517757694229266632/187828799893561498546875) * (a*c - 34545645000264256705*b*c/959035515388458533264)^2
      + (74252933891829640969997/166152903041050440887988000) * (b*c)^2 := by
    positivity
  linarith

end GwPaper.Cr
