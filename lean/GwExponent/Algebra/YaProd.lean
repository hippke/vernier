-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YaPhase

/-!
# Part Ya, package YaProd: products and conjugates of extension operators

Statements (= `ya_ext_mul`, `ya_ext_conj` of `YaMain.lean`, without the unused hypotheses):
`E_F f(λ) · E_{F'} f'(λ) = E_{F ⊕ F'}(f ⊗ f')(λ)` on `ν × ν'`, and `conj (E_F f(λ)) = E_{-F}(conj f)(λ)`.
Source: `EXTENSION.md` sect. A ("|E f|² = R_{f ⊗ f̄}") and sect. B2/C (L⁴ and L⁶ tests via products).
No integrability is needed: `MeasureTheory.integral_prod_mul` and `integral_conj` hold for all functions.

Proof plans.
* `yaProd_ext_mul` (about 10 lines): `unfold yeExtG`;
  `rw [← MeasureTheory.integral_prod_mul (μ := ν) (ν := ν') (fun x => f x * yePhase lam (F x)) (fun y => f' y * yePhase lam (F' y))]`;
  `congr 1; funext p; rw [ya_yePhase_add]; ring`.
* `yaProd_ext_conj` (about 6 lines): `unfold yeExtG; rw [← integral_conj]; congr 1; funext x`;
  `rw [map_mul, ya_yePhase_neg]`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Products of extensions are extensions of the summed map on the product space. -/
theorem yaProd_ext_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X) (ν' : Measure Y)
    [SigmaFinite ν] [SigmaFinite ν'] (F : X → ℝ × ℝ × ℝ) (F' : Y → ℝ × ℝ × ℝ) (f : X → ℂ) (f' : Y → ℂ)
    (lam : ℝ × ℝ × ℝ) :
    yeExtG ν F f lam * yeExtG ν' F' f' lam =
      yeExtG (ν.prod ν') (fun p => F p.1 + F' p.2) (fun p => f p.1 * f' p.2) lam := by
  unfold yeExtG
  rw [← MeasureTheory.integral_prod_mul (μ := ν) (ν := ν')
    (fun x => f x * yePhase lam (F x)) (fun y => f' y * yePhase lam (F' y))]
  congr 1
  funext p
  rw [ya_yePhase_add]
  ring

/-- Conjugation reverses the map. -/
theorem yaProd_ext_conj {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ × ℝ × ℝ) (f : X → ℂ)
    (lam : ℝ × ℝ × ℝ) :
    starRingEnd ℂ (yeExtG ν F f lam) = yeExtG ν (fun x => -F x) (fun x => starRingEnd ℂ (f x)) lam := by
  unfold yeExtG
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, ya_yePhase_neg]

end GwExponent.Algebra
