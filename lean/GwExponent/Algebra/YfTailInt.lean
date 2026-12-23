-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfSlot

/-!
# Part Yf, package `YfTailInt`: integral of the tail majorant

Source: EXTENSION.md sect. D (tail of the synthesised kernel).

Statements (`B > 0`, any times `t`, any tensor `A`), with the majorant
`M(x) = ∑_J ‖A_J‖ ∑ᵢ (xᵢ - t_{Jᵢ})² ∏_l ‖φ_{t_{J_l}}(x_l)‖` of `YfTailPt`:
* `yf_major_integrable`: `M` is integrable;
* `yf_major_integral`: `∫ M = (∑_J ‖A_J‖) · k (B^{-1/2})^k m₀^{k-1} (m₂ / B²)`.

Plan. `integrable_finset_sum`, `Integrable.const_mul`, `integrable_finset_sum` and `(yf_slot hB (fun l => t (J l)) i).1`.
For the integral: `integral_finset_sum` (twice, integrability as above), `integral_const_mul`,
`(yf_slot hB (fun l => t (J l)) i).2`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`,
`← Finset.sum_mul`, `ring`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_major_integrable {k n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ) :
    Integrable (fun x : Fin k → ℝ =>
      ∑ J : Fin k → Fin n, ‖A J‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖)) := by
  refine integrable_finsetSum _ (fun J _ => ?_)
  refine Integrable.const_mul ?_ _
  exact integrable_finsetSum _ (fun i _ => (yf_slot hB (fun l => t (J l)) i).1)

/-- Integral of one term of the majorant: the inner sum over slots gives `k` equal integrals. -/
private lemma yf_major_term_integral {k n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ) (c : ℂ)
    (J : Fin k → Fin n) :
    ∫ x : Fin k → ℝ, ‖c‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖) =
      ‖c‖ * (k * ((Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2)))) := by
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (yf_slot hB (fun l => t (J l)) i).1)]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => (yf_slot hB (fun l => t (J l)) i).2)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem yf_major_integral {k n : ℕ} {B : ℝ} (hB : 0 < B) (t : Fin n → ℝ) (A : (Fin k → Fin n) → ℂ) :
    ∫ x : Fin k → ℝ,
        ∑ J : Fin k → Fin n, ‖A J‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖) =
      (∑ J, ‖A J‖) * (k * ((Real.sqrt B)⁻¹ ^ k * (ytMom 0 ^ (k - 1) * (ytMom 2 / B ^ 2)))) := by
  have hJ : ∀ J : Fin k → Fin n, Integrable (fun x : Fin k → ℝ =>
      ‖A J‖ * ∑ i, ((x i - t (J i)) ^ 2 * ∏ l, ‖ytPhi B (t (J l)) (x l)‖)) := fun J => by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ (fun i _ => (yf_slot hB (fun l => t (J l)) i).1)
  rw [integral_finsetSum _ (fun J _ => hJ J)]
  rw [Finset.sum_congr rfl (fun J _ => yf_major_term_integral hB t (A J) J)]
  rw [Finset.sum_mul]

end GwExponent.Algebra
