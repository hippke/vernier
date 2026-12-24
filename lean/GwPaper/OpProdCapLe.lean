-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpLmixPhys

/-!
# OpProdCapLe: product caps lie below the physical mixture likelihood ratio

## Proof plan
`rw [op_lmix_phys]`; `circR y, circL y ≥ 0` (sums of squares over 2); `H₁(circR) ≤ ell2(λR, circR)`, `H₂(circL) ≤ ell2(λL, circL)`,
`H₂(circR) ≤ ell2(λL, circR)`, `H₁(circL) ≤ ell2(λR, circL)` (`Prof2.le_ell`); all factors nonnegative (`Prof2.nonneg`), so
`mul_le_mul` for both products, `add_le_add`, `div_le_div_of_nonneg_right`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_prodCap_le_lmix {c s : ℝ} {H1 H2 : ℝ → ℝ} (h1 : Prof2 (s ^ 2 * aR2 c) H1)
    (h2 : Prof2 (s ^ 2 * aL2 c) H2) (y : V4) :
    prodCap H1 H2 y ≤ GWCeiling.Q11.Lmix ((physPrior c).map (fun A => s • A)) y := by
  rw [op_lmix_phys]
  have hR : 0 ≤ circR y := by unfold circR; positivity
  have hL : 0 ≤ circL y := by unfold circL; positivity
  have a1 := h1.le_ell _ hR
  have a2 := h2.le_ell _ hL
  have a3 := h2.le_ell _ hR
  have a4 := h1.le_ell _ hL
  have n1 := h1.nonneg (circR y)
  have n2 := h2.nonneg (circL y)
  have n3 := h2.nonneg (circR y)
  have n4 := h1.nonneg (circL y)
  have p1 : H1 (circR y) * H2 (circL y) ≤
      ell2 (s ^ 2 * aR2 c) (circR y) * ell2 (s ^ 2 * aL2 c) (circL y) :=
    mul_le_mul a1 a2 n2 (n1.trans a1)
  have p2 : H2 (circR y) * H1 (circL y) ≤
      ell2 (s ^ 2 * aL2 c) (circR y) * ell2 (s ^ 2 * aR2 c) (circL y) :=
    mul_le_mul a3 a4 n4 (n3.trans a3)
  unfold prodCap
  linarith

end GwPaper.Op
