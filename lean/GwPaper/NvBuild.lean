-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvDefs

/-!
# Nv: meaning of the expression builders

`sumFromE`, `sumE`, `natE`, `chiSfE`, `poisWE`, `gaussPdfE` evaluate to the intended real functions.

Proof plan.
* `eval_sumFromE`: induction on `n` generalizing `s`; `sumFromE f s (n+1) = add (f s) (sumFromE f (s+1) n)`
  by `rfl`; `Finset.sum_range_succ'`, `add_comm`, index shift `s + 1 + i = s + (i + 1)` (as GwQ5 `sumR_eq`).
* `eval_sumE`: `eval_sumFromE` with `s = 0`, `zero_add`.
* `eval_natE`: `simp [natE, NvExpr.eval]`.
* `eval_chiSfE`: unfold `chiSfE GwQ1.chiSf GwQ1.tailPoly`; `simp only [NvExpr.eval, eval_sumE, eval_natE]`;
  `neg_div`-free form: `-(t/2)` matches; `Finset.sum_congr rfl` with `div_eq_mul_inv`, `push_cast`.
* `eval_poisWE`: `simp [poisWE, GwQ1.poisW, NvExpr.eval, eval_natE]`.
* `eval_gaussPdfE`: `ProbabilityTheory.gaussianPDFReal_def` (or unfold `gaussianPDFReal`):
  `(√(2π·1))⁻¹ * exp (-(x-0)^2/(2·1))`; `NNReal.coe_one`, `sub_zero`, `mul_one`, `neg_div`, `div_eq_inv_mul`,
  `mul_comm`.
-/

open Real Finset

namespace GwPaper.Nv

theorem eval_sumFromE (f : ℕ → NvExpr) (s n : ℕ) :
    (sumFromE f s n).eval = ∑ i ∈ range n, (f (s + i)).eval := by
  induction n generalizing s with
  | zero => simp [sumFromE, NvExpr.eval]
  | succ n ih =>
    show (f s).eval + (sumFromE f (s + 1) n).eval = _
    have hsum : ∑ i ∈ range n, (f (s + (i + 1))).eval = ∑ i ∈ range n, (f (s + 1 + i)).eval :=
      Finset.sum_congr rfl fun i _ => by rw [show s + (i + 1) = s + 1 + i by omega]
    rw [ih, Finset.sum_range_succ', hsum, add_zero]
    exact add_comm _ _

theorem eval_sumE (f : ℕ → NvExpr) (n : ℕ) : (sumE f n).eval = ∑ i ∈ range n, (f i).eval := by
  unfold sumE
  rw [eval_sumFromE]
  simp

theorem eval_natE (n : ℕ) : (natE n).eval = (n : ℝ) := by
  simp [natE, NvExpr.eval]

theorem eval_chiSfE (n : ℕ) (t : NvExpr) : (chiSfE n t).eval = GwQ1.chiSf n t.eval := by
  simp [chiSfE, GwQ1.chiSf, GwQ1.tailPoly, eval_sumE, NvExpr.eval, eval_natE, div_pow]

theorem eval_poisWE (μ : NvExpr) (j : ℕ) : (poisWE μ j).eval = GwQ1.poisW μ.eval j := by
  simp [poisWE, GwQ1.poisW, NvExpr.eval, eval_natE]

theorem eval_gaussPdfE (x : NvExpr) :
    (gaussPdfE x).eval = ProbabilityTheory.gaussianPDFReal 0 1 x.eval := by
  simp only [gaussPdfE, NvExpr.eval, eval_natE, ProbabilityTheory.gaussianPDFReal_def,
    NNReal.coe_one, sub_zero, mul_one, Nat.cast_ofNat]
  rw [div_eq_inv_mul]
  ring_nf

end GwPaper.Nv
