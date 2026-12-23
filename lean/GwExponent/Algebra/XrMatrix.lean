-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrTrueRate
import GwExponent.Algebra.XrPosMat
import GwExponent.Algebra.XrTransfer

/-!
# Matrix-level per-test theorems (package `XrMatrix`)

Source: G1CLASS_S.md sect. 4 (Theorem S), G1CORNER.md sect. 2 (Lemma M) and sect. 3 (d) (NSD tests), stated for an
arbitrary real symmetric `A` on `Sp d` with null law `γ d` and signal `s` (test `T = 1{(x+s)ᵀA(x+s) - tr A ≥ η}`).

* `xr_true_rate_matrix`: with `p = P₀(T) > 0`, `L = ln(1/p)`, `L' = L + ln(1/ε)`, `0 < ε ≤ 1`, if
  `8 √L · sᵀA⁺s ≤ ε² ‖A⁺‖_F` and `128 L' √L · sᵀ(A⁺)²s ≤ ε⁴ ‖(A⁺)²‖_F` then `P_s(T) ≤ e^ε · 9216 e^{80√L} · p`.
* `xr_nsd_matrix`: if all eigenvalues of `A` are `≤ 0` then `P_s(T) ≤ p` for every `s`.
* `xr_margin_matrix`: if `λₖ > 0` is an eigenvalue of `A`, `u ≥ 0`:
  `P₀(η - u ≤ xᵀAx - tr A) ≤ exp(u/(2λₖ) + √(u/λₖ)) · P₀(η ≤ xᵀAx - tr A)`.

Proof plan. Rewrite with `xr_transfer`, `xr_transfer0`, `xr_posMat_qf`, `xr_posMat_frob2`, `xr_posSqMat_qf`,
`xr_posSqMat_frob2`; then `xr_true_rate`, `xr_nsd`, `xr_margin` (product layer, `ι = Fin d`).
-/

namespace GwExponent.Algebra

variable {d : ℕ}

theorem xr_true_rate_matrix (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ) (s : Sp d)
    {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1) (hp : 0 < xrNullTailM A η)
    (hG1 : 8 * Real.sqrt (Real.log (1 / xrNullTailM A η)) * qf (xrPosMat A hA) s ≤
      eps ^ 2 * Real.sqrt (frob2 (xrPosMat A hA)))
    (hG2 : 128 * (Real.log (1 / xrNullTailM A η) + Real.log (1 / eps)) *
        Real.sqrt (Real.log (1 / xrNullTailM A η)) * qf (xrPosSqMat A hA) s ≤
      eps ^ 4 * Real.sqrt (frob2 (xrPosSqMat A hA))) :
    xrSigTailM A η s ≤
      Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η := by
  rw [xr_transfer A hA η s]
  rw [xr_transfer0 A hA η] at hp hG1 hG2 ⊢
  rw [xr_posMat_qf, xr_posMat_frob2] at hG1
  rw [xr_posSqMat_qf, xr_posSqMat_frob2] at hG2
  exact xr_true_rate hA.eigenvalues (fun i => inner ℝ (hA.eigenvectorBasis i) s) η he0 he1 hp hG1 hG2

theorem xr_nsd_matrix (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (hneg : ∀ i, hA.eigenvalues i ≤ 0) (η : ℝ) (s : Sp d) :
    xrSigTailM A η s ≤ xrNullTailM A η := by
  rw [xr_transfer A hA η s, xr_transfer0 A hA η]
  exact xr_nsd hA.eigenvalues (fun i => inner ℝ (hA.eigenvectorBasis i) s) hneg η

theorem xr_margin_matrix (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) {k : Fin d}
    (hk : 0 < hA.eigenvalues k) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    xrNullTailM A (η - u) ≤
      Real.exp (u / (2 * hA.eigenvalues k) + Real.sqrt (u / hA.eigenvalues k)) * xrNullTailM A η := by
  rw [xr_transfer0 A hA (η - u), xr_transfer0 A hA η]
  exact xr_margin hA.eigenvalues hk hu η

end GwExponent.Algebra
