-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs
import GwExponent.Algebra.CutProdFactor

/-!
# Product lemma on disjoint blocks, in the `L²₀` notation

Source: LEVELSET.md sect. 1 (product lemma, DEGREE Lemma 2.1 / FACTORS Thm 2.2 (i)); already proved in
`CutProdFactor` (`mlExt_mul_of_depOn`) and `CutProduct`; restated for centred functions.

Statements (`A`, `B` disjoint):
* `lev_depOn_mul`: `DepOn A f → DepOn A g → DepOn A (f g)`.
* `lev_shift_mul`: `f ∈ L²₀(A)`, `g ∈ L²₀(B)`: `u_{fg}(θ) = u_f(θ) u_g(θ)`.
* `lev_mean_mul`: `f ∈ L²₀(A)`, `DepOn B g`: `E₀[f g] = 0`.
* `lev_nullIp_mul`: `DepOn A f, f'`, `DepOn B g, g'`: `E₀[(f g)(f' g')] = E₀[f f'] E₀[g g']`.

Plan. `mlExt_mul_of_depOn hAB` at `y = μ θ` and at `y = 0`; centred means are `0` so
`u_{fg} = F(μ)G(μ) - 0 = (F(μ) - 0)(G(μ) - 0)`. For `lev_nullIp_mul` rewrite
`(f g)(f' g') = (f f')(g g')` (`funext`, `ring`) and use `mlExt_mul_of_depOn` with `lev_depOn_mul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem lev_depOn_mul {A : Finset ι} {f g : (ι → Bool) → ℝ} (hf : DepOn A f) (hg : DepOn A g) :
    DepOn A (fun x => f x * g x) := by
  intro x x' h
  dsimp only
  rw [hf x x' h, hg x x' h]

theorem lev_shift_mul (μ : Θ → ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ}
    (hf : InL20 A f) (hg : InL20 B g) (θ : Θ) :
    shift μ (fun x => f x * g x) θ = shift μ f θ * shift μ g θ := by
  simp only [shift]
  rw [mlExt_mul_of_depOn hAB hf.1 hg.1 (μ θ), mlExt_mul_of_depOn hAB hf.1 hg.1 0, hf.2, hg.2]
  ring

theorem lev_mean_mul {A B : Finset ι} (hAB : Disjoint A B) {f g : (ι → Bool) → ℝ} (hf : InL20 A f)
    (hg : DepOn B g) : mlExt (fun x => f x * g x) 0 = 0 := by
  rw [mlExt_mul_of_depOn hAB hf.1 hg 0, hf.2, zero_mul]

theorem lev_nullIp_mul {A B : Finset ι} (hAB : Disjoint A B) {f f' g g' : (ι → Bool) → ℝ}
    (hf : DepOn A f) (hf' : DepOn A f') (hg : DepOn B g) (hg' : DepOn B g') :
    nullIp (fun x => f x * g x) (fun x => f' x * g' x) = nullIp f f' * nullIp g g' := by
  have h := mlExt_mul_of_depOn hAB (lev_depOn_mul hf hf') (lev_depOn_mul hg hg') 0
  simp only [nullIp]
  rw [← h]
  congr 1
  funext x
  ring

end GwExponent.Algebra
