-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBDefs
import GwExponent.Algebra.Walsh

/-!
# Walsh expansion of the correlated form (package `BBFourier`, part BB)

Statements.
* `corrK_eq_nullLaw_mul`: `corrK r x y = nullLaw x · prodLaw (i ↦ r sgn xᵢ) y`;
* `corrForm_eq_walsh`: `corrForm r f g = ∑_S r^{|S|} f̂(S) ĝ(S)` (so `corrForm r f f = ∑_S r^{|S|} f̂(S)² = ‖T_{√r} f‖₂²`).
Numerics: `bb_numerics/check_bb.py` (`fourier`, agreement to 1e-16).

Proof plan.
* `corrK_eq_nullLaw_mul`: unfold `corrK`, `bitK`, `nullLaw`, `prodLaw`; `← Finset.prod_mul_distrib`;
  termwise `(1 + 0 * s)/2 * ((1 + r s * t)/2) = (1 + r s t)/4` (`ring`).
* `corrForm_eq_walsh`:
  1. `∑_y corrK r x y * f x * g y = nullLaw x * f x * mlExt g (i ↦ r sgn xᵢ)`: `corrK_eq_nullLaw_mul`,
     `mlExt`, `expect` (`mlExt g μ = ∑_y prodLaw μ y * g y`), `Finset.mul_sum`; `ring` per term.
  2. `mlExt_eq_walsh` (public, `Walsh.lean`): `mlExt g μ = ∑_S ĝ(S) ∏_{i∈S} μᵢ`, and
     `∏_{i∈S} r sgn xᵢ = r^{|S|} χ_S(x)` (`Finset.prod_mul_distrib`, `Finset.prod_const`, `chi`).
  3. Swap `∑_x ∑_S` (`Finset.sum_comm`) and recognise `∑_x nullLaw x * (f x * chi S x) = walsh f S`
     (`walsh`, `expect`); `ring`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem corrK_eq_nullLaw_mul (r : ℝ) (x y : ι → Bool) :
    corrK r x y = nullLaw x * prodLaw (fun i => r * sgn (x i)) y := by
  simp only [corrK, bitK, nullLaw, prodLaw]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

theorem corrForm_eq_walsh (r : ℝ) (f g : (ι → Bool) → ℝ) :
    corrForm r f g = ∑ S : Finset ι, r ^ S.card * (walsh f S * walsh g S) := by
  -- for fixed x, the inner sum over y is the multilinear extension of g at r sgn x
  have h1 : ∀ x : ι → Bool, ∑ y, corrK r x y * f x * g y
      = nullLaw x * f x * ∑ S : Finset ι, walsh g S * (r ^ S.card * chi S x) := by
    intro x
    have hm : ∑ y, prodLaw (fun i => r * sgn (x i)) y * g y
        = ∑ S : Finset ι, walsh g S * ∏ i ∈ S, (r * sgn (x i)) :=
      mlExt_eq_walsh g (fun i => r * sgn (x i))
    have hp : ∀ S : Finset ι, ∏ i ∈ S, (r * sgn (x i)) = r ^ S.card * chi S x := by
      intro S
      rw [Finset.prod_mul_distrib, Finset.prod_const, chi]
    calc ∑ y, corrK r x y * f x * g y
        = nullLaw x * f x * ∑ y, prodLaw (fun i => r * sgn (x i)) y * g y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [corrK_eq_nullLaw_mul]
          ring
      _ = nullLaw x * f x * ∑ S : Finset ι, walsh g S * (r ^ S.card * chi S x) := by
          rw [hm]
          refine congrArg (fun t => nullLaw x * f x * t) (Finset.sum_congr rfl fun S _ => ?_)
          rw [hp]
  -- for fixed S, the sum over x is r^{|S|} times the product of the two Walsh coefficients
  have hS : ∀ S : Finset ι, ∑ x, nullLaw x * f x * (walsh g S * (r ^ S.card * chi S x))
      = r ^ S.card * (walsh f S * walsh g S) := by
    intro S
    have hwf : walsh f S = ∑ x, nullLaw x * (f x * chi S x) := rfl
    calc ∑ x, nullLaw x * f x * (walsh g S * (r ^ S.card * chi S x))
        = ∑ x, (r ^ S.card * walsh g S) * (nullLaw x * (f x * chi S x)) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = (r ^ S.card * walsh g S) * ∑ x, nullLaw x * (f x * chi S x) := by
          rw [Finset.mul_sum]
      _ = (r ^ S.card * walsh g S) * walsh f S := by rw [hwf]
      _ = r ^ S.card * (walsh f S * walsh g S) := by ring
  calc corrForm r f g
      = ∑ x, nullLaw x * f x * ∑ S : Finset ι, walsh g S * (r ^ S.card * chi S x) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ x, ∑ S : Finset ι, nullLaw x * f x * (walsh g S * (r ^ S.card * chi S x)) := by
        simp only [Finset.mul_sum]
    _ = ∑ S : Finset ι, ∑ x, nullLaw x * f x * (walsh g S * (r ^ S.card * chi S x)) :=
        Finset.sum_comm
    _ = ∑ S : Finset ι, r ^ S.card * (walsh f S * walsh g S) :=
        Finset.sum_congr rfl fun S _ => hS S

end GwExponent.Algebra
