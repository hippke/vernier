-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcRcov: `Rcov g` is `|g|` times an orthogonal matrix (package)

* `cc_rcov_gram`: `Σ_k (Rcov g)_{ki} (Rcov g)_{kj} = δ_ij |g|²` (i.e. `Rcov(g)ᵀ Rcov(g) = |g|² I`);
* `cc_twoF_rcovT`: `|Rcov(g)ᵀ z|² = |g|² |z|²`.

Source: the U5 correlated-field notes, Lemma I2 ("all four singular values equal |γ|").

## Proof plan
1. `cc_rcov_gram`: `fin_cases i <;> fin_cases j <;> simp [Rcov, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
   <;> ring` (`‖g‖² = g.re² + g.im²`: `Complex.sq_norm` + `Complex.normSq_apply`, or `Complex.norm_def` and
   `Real.sq_sqrt (Complex.normSq_nonneg g)`).
2. `cc_twoF_rcovT`: `twoF`, `Matrix.mulVec`, `dotProduct`, `Matrix.transpose_apply`, `Fin.sum_univ_four`; expand with
   `simp [Rcov]` and close with the same `‖g‖²` identity and `ring` (or derive from step 1:
   `Σ_i (Σ_k R_{ki} z_k)² = Σ_{k,l} z_k z_l Σ_i R_{ki} R_{li}`, the row Gram matrix `R Rᵀ = |g|² I` holds as well).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private lemma cc_norm_sq_eq (g : ℂ) : ‖g‖ ^ 2 = g.re ^ 2 + g.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem cc_rcov_gram (g : ℂ) (i j : Fin 4) :
    ∑ k, Rcov g k i * Rcov g k j = if i = j then ‖g‖ ^ 2 else 0 := by
  rw [cc_norm_sq_eq]
  fin_cases i <;> fin_cases j <;> simp [Rcov, Fin.sum_univ_four] <;> ring

theorem cc_twoF_rcovT (g : ℂ) (z : V4) : twoF ((Rcov g).transpose.mulVec z) = ‖g‖ ^ 2 * twoF z := by
  rw [cc_norm_sq_eq]
  simp only [twoF, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, Rcov]
  simp
  ring

end GwPaper.Cr
