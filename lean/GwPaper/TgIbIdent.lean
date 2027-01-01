-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: the interbin identity (R8 sect. 4)

Sub-part Tg (group Ct), package `TgIbIdent`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, sect. 4: "writing n/N = u + 1/2, 1 - e^{-2 pi i n/N} = 2i cos(pi u) e^{-i pi n/N}" (the half-bin `(X(m) - X(m+1))/sqrt 2` is the template at `m + 1/2` with real envelope `sqrt 2 cos(pi u)`).

## Statement
`1 - e^{-2πi(u + 1/2)} = 2 cos(πu) e^{-iπu}` for every real `u` (the factor `i e^{-iπ/2}` of the R8 text is `1`).
And `(a - b)/√2` of two independent standard complex Gaussians is standard (left to `Td`'s projection law).

## Proof plan
`Complex.exp_add`, `e^{-iπ} = -1` (`Complex.exp_pi_mul_I`-variants), `Complex.cos` as
`(e^{iπu} + e^{-iπu})/2` (`Complex.cos.eq_1` / `Complex.two_cos`), `Complex.ofReal_cos`, `ring_nf`, `push_cast`.
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

theorem tg_ib_ident (u : ℝ) :
    1 - Complex.exp (-(2 * Real.pi * (u + 1 / 2) : ℝ) * Complex.I) =
      2 * (Real.cos (Real.pi * u) : ℂ) * Complex.exp (-(Real.pi * u : ℝ) * Complex.I) := by
  have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have key : (-(2 * Real.pi * (u + 1 / 2) : ℝ) * Complex.I) =
      (-(Real.pi * u : ℝ) * Complex.I) + (-(Real.pi * u : ℝ) * Complex.I) + (-(Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  have e1 : Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
      Complex.exp (-(Real.pi * u : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hc : 2 * (Real.cos (Real.pi * u) : ℂ) =
      Complex.exp ((Real.pi * u : ℝ) * Complex.I) + Complex.exp (-(Real.pi * u : ℝ) * Complex.I) := by
    rw [Complex.ofReal_cos]
    exact Complex.two_cos _
  rw [key, Complex.exp_add, Complex.exp_add, hpi]
  linear_combination (-Complex.exp (-(Real.pi * u : ℝ) * Complex.I)) * hc - e1

end GwPaper.Ct
