-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfKerInt

/-!
# Part Yf, package `YfFubini`: the k-fold extension of the synthesised kernel is a sum of products of pairings

Source: EXTENSION.md sect. D (step 3 of the brief: Fubini on a finite sum of products).

Statement. `yeExt_yfKer`: `E_ε (yfKer ε B t A)(λ) = ∑_J A_J ∏ᵢ yfAmp (εᵢ) B (t_{Jᵢ}) λ` (`B > 0`, any times).

Plan.
1. Unfold `yeExt`, `yeExtG`, `yfKer`; `yePhase_yeF`; the integrand is
   `(∑_J A_J ∏ᵢ ψᵢ(xᵢ)) * ∏ᵢ yfPh(xᵢ) = ∑_J A_J ∏ᵢ (ψ_{i,Jᵢ}(xᵢ) * yfPh (εᵢ) λ (xᵢ))`
   (`Finset.sum_mul`, `mul_assoc`, `← Finset.prod_mul_distrib`); `integral_congr_ae`/`congr 1; funext`.
2. `integral_finsetSum _ (fun J _ => ((Integrable.fintype_prod (fun i => yfPsi_mul_integrable (ε i) hB (t (J i)) lam)).const_mul
   (A J)))`, then `integral_const_mul`.
3. `MeasureTheory.integral_fintype_prod_volume_eq_prod` (`Mathlib/MeasureTheory/Integral/Pi.lean`):
   `∫ ∏ᵢ fᵢ(xᵢ) = ∏ᵢ ∫ fᵢ`, with `fᵢ = fun s => yfPsi (εᵢ) B (t (J i)) s * yfPh (εᵢ) λ s`; fold `yfAmp`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yeExt_yfKer {k n : ℕ} (ε : Fin k → Bool) {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ)
    (A : (Fin k → Fin n) → ℂ) (lam : ℝ × ℝ × ℝ) :
    yeExt ε (yfKer ε B t A) lam = ∑ J : Fin k → Fin n, A J * ∏ i, yfAmp (ε i) B (t (J i)) lam := by
  have h1 : ∀ x : Fin k → ℝ, yfKer ε B t A x * yePhase lam (yeF ε x) =
      ∑ J : Fin k → Fin n, A J * ∏ i, (yfPsi (ε i) B (t (J i)) (x i) * yfPh (ε i) lam (x i)) := by
    intro x
    rw [yePhase_yeF, yfKer, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc, Finset.prod_mul_distrib]
  have hint : ∀ J : Fin k → Fin n, Integrable (fun x : Fin k → ℝ =>
      A J * ∏ i, (yfPsi (ε i) B (t (J i)) (x i) * yfPh (ε i) lam (x i))) := fun J =>
    (Integrable.fintype_prod (f := fun i (s : ℝ) => yfPsi (ε i) B (t (J i)) s * yfPh (ε i) lam s)
      (fun i => yfPsi_mul_integrable (ε i) hB (t (J i)) lam)).const_mul (A J)
  unfold yeExt yeExtG
  simp_rw [h1]
  rw [integral_finsetSum _ (fun J _ => hint J)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod
    (fun i (s : ℝ) => yfPsi (ε i) B (t (J i)) s * yfPh (ε i) lam s)]
  rfl

end GwExponent.Algebra
