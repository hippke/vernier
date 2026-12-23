-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspDefs
import GwExponent.Algebra.CutProdFactor

/-!
# Prop P (i): mean and shift of a product over disjoint letter sets (package `RspProdMean`)

Source: `RESPFORM.md` sect. 2.1, Prop P (i).
`f` depends only on the letters in `A`, `g` only on those in `B`, `A ∩ B = ∅`. Then for every REAL `y`
(no condition `|yᵢ| ≤ 1`), `F_{fg}(y) = F_f(y) F_g(y)`, hence with `m_f = F_f(0)`, `u_f = shift`:
  `u_{fg} = u_f m_g + m_f u_g + u_f u_g`,
and for the junk part `φ = f · (g - m_g)` (`= f · centre g`): `u_φ = (m_f + u_f) u_g`, `u_{fg} = m_g u_f + u_φ`.

Proof plan.
* `rsp_prod_mlExt`: exactly `mlExt_mul_of_depOn hAB hf hg y` (CutProdFactor).
* `rsp_prod_shift`: unfold `shift`; rewrite both `mlExt` of the product with `rsp_prod_mlExt` (at `μ θ` and at `0`);
  set `a = mlExt f (μ θ)`, `b = mlExt g (μ θ)`, `a0`, `b0`; the claim is `a b - a0 b0 = (a-a0) b0 + a0 (b-b0) + (a-a0)(b-b0)`: `ring`.
* `rsp_junk_shift`: `rsp_prod_mlExt` with `g := centre g` (`depOn_centre hg`), `mlExt_centre` (CutProdFactor) at `μ θ` and `0`
  (the latter gives `mlExt (centre g) 0 = 0`); then `ring` after unfolding `shift`.
* `rsp_prod_decomp`: from the two previous lemmas: `ring`/`linarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem rsp_prod_mlExt {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (y : ι → ℝ) :
    mlExt (fun x => f x * g x) y = mlExt f y * mlExt g y := by
  exact mlExt_mul_of_depOn hAB hf hg y

theorem rsp_prod_shift {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (fun x => f x * g x) θ =
      shift μ f θ * mlExt g 0 + mlExt f 0 * shift μ g θ + shift μ f θ * shift μ g θ := by
  unfold shift
  rw [rsp_prod_mlExt hAB hf hg (μ θ), rsp_prod_mlExt hAB hf hg 0]
  ring

theorem rsp_junk_shift {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (fun x => f x * centre g x) θ = (mlExt f 0 + shift μ f θ) * shift μ g θ := by
  unfold shift
  rw [rsp_prod_mlExt hAB hf (depOn_centre hg) (μ θ),
    rsp_prod_mlExt hAB hf (depOn_centre hg) 0, mlExt_centre g (μ θ), mlExt_centre g 0]
  ring

theorem rsp_prod_decomp {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hg : DepOn B g) (μ : Θ → ι → ℝ) (θ : Θ) :
    shift μ (fun x => f x * g x) θ = mlExt g 0 * shift μ f θ + shift μ (fun x => f x * centre g x) θ := by
  rw [rsp_prod_shift hAB hf hg, rsp_junk_shift hAB hf hg]
  ring

end GwExponent.Algebra
