-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspProdMean
import GwExponent.Algebra.ProdCentredProd

/-!
# Prop P (ii): null variances of a product over disjoint letter sets (package `RspProdVar`)

Source: `RESPFORM.md` sect. 2.1, Prop P (ii).
With `f` on `A`, `g` on `B`, `A ∩ B = ∅`, `m = E₀`, `E₀ f² = rspSecond f`:
  `Var₀(fg) = m_g² Var₀ f + E₀ f² Var₀ g`,  `Var₀(f · centre g) = E₀ f² Var₀ g ≤ Var₀(fg)`.

Proof plan.
* `rsp_nullVar_eq`: `nullVar f = rspSecond f - (mlExt f 0)²`: unfold `nullVar`, `rspSecond`, `mlExt`; `nullLaw` is
  `prodLaw (fun _ => 0)` and `mlExt q 0 = expect (prodLaw 0) q`: `rfl` (if not, `simp [nullLaw, mlExt]` / `congr 1`).
* `rsp_second_nonneg`: `rspSecond f = nullVar f + (mlExt f 0)²` and `nullVar_nonneg` (Walsh); `positivity`.
* `rsp_prod_second`: `(f x * g x)^2 = f x^2 * g x^2` (`mul_pow`, via `funext` inside `rspSecond`), then
  `mlExt_mul_of_depOn hAB` with `DepOn A (fun x => f x ^ 2)` (from `hf`: `intro x x' h; rw [hf x x' h]`) and same for `g`, at `y = 0`.
* `rsp_prod_nullVar`: `rsp_nullVar_eq` for `fg`, `rsp_prod_second`, `rsp_prod_mlExt` at `0`, then `rsp_nullVar_eq` for `f`, `g`; `ring`.
* `rsp_junk_nullVar`: `rsp_prod_nullVar` with `g := centre g` (`depOn_centre hg`); `mlExt_centre` gives `mlExt (centre g) 0 = 0`;
  `nullVar (centre g) = nullVar g`: `rsp_nullVar_eq` + `mlExt_centre_sq`-style computation, or `lev_nullVar_of_centred`
  (LevLinear) and `mlExt_centre_sq` (ProdCentredProd); import them if needed.
* `rsp_junk_le`: `rsp_prod_nullVar`, `rsp_junk_nullVar`, `sq_nonneg`, `nullVar_nonneg`: `nlinarith`/`linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rsp_nullVar_eq (f : (ι → Bool) → ℝ) : nullVar f = rspSecond f - (mlExt f 0) ^ 2 := by
  unfold nullVar rspSecond mlExt nullLaw
  rfl

theorem rsp_second_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ rspSecond f := by
  have h := nullVar_nonneg f
  have h2 := sq_nonneg (mlExt f 0)
  rw [rsp_nullVar_eq] at h
  linarith

theorem rsp_prod_second {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    rspSecond (fun x => f x * g x) = rspSecond f * rspSecond g := by
  unfold rspSecond
  have hfun : (fun x => (f x * g x) ^ 2) = fun x => (fun x => f x ^ 2) x * (fun x => g x ^ 2) x := by
    funext x
    ring
  rw [hfun, mlExt_mul_of_depOn hAB (depOn_sq hf) (depOn_sq hg) 0]

theorem rsp_prod_nullVar {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    nullVar (fun x => f x * g x) = (mlExt g 0) ^ 2 * nullVar f + rspSecond f * nullVar g := by
  rw [rsp_nullVar_eq (fun x => f x * g x), rsp_prod_second hAB hf hg,
    mlExt_mul_of_depOn hAB hf hg 0, rsp_nullVar_eq f, rsp_nullVar_eq g]
  ring

theorem rsp_junk_nullVar {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    nullVar (fun x => f x * centre g x) = rspSecond f * nullVar g := by
  have hc : rspSecond (centre g) = nullVar g := mlExt_centre_sq g
  rw [rsp_prod_nullVar hAB hf (depOn_centre hg), rsp_nullVar_eq (centre g), hc, mlExt_centre, sub_self]
  ring

theorem rsp_junk_le {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) :
    nullVar (fun x => f x * centre g x) ≤ nullVar (fun x => f x * g x) := by
  rw [rsp_junk_nullVar hAB hf hg, rsp_prod_nullVar hAB hf hg]
  have h := mul_nonneg (sq_nonneg (mlExt g 0)) (nullVar_nonneg f)
  linarith

end GwExponent.Algebra
