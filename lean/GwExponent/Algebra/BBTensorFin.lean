-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBCube

/-!
# Two-function hypercontractivity on `Fin n → Bool` by induction (package `BBTensorFin`, part BB)

Statement. For `0 < r ≤ 1`, every `n` and `f, g : (Fin n → Bool) → ℝ` with `f, g ≥ 0`:
`corrForm r f g ≤ ‖f‖_{1+r} ‖g‖_{1+r}`  (`E[f(x) g(y)]` over an `r`-correlated pair).
Equivalent (via `BBFourier`, with `g = f`) to `‖T_{√r} f‖₂ ≤ ‖f‖_{1+r}`. Numerics: `bb_numerics/check_bb.py` (`tensor`).

Proof plan. `induction n generalizing f g` (statement with `∀ f g`).
* `n = 0`: `Fin 0 → Bool` has the single point `x₀ = Fin.elim0` (`Unique`/`Subsingleton`, `Fintype.sum_unique` or
  `Fintype.card_fin`/`univ_unique`); `corrK r x₀ x₀ = 1` (`Finset.univ_eq_empty`, `prod_empty`);
  `nullLaw x₀ = 1` (`nullLaw_eq_inv`, `pow_zero`); so `corrForm r f g = f x₀ g x₀` and
  `cubeNorm (1+r) f = (f x₀^{1+r})^{(1+r)⁻¹} = f x₀` (`Real.rpow_rpow_inv (hf _) (by positivity : 1 + r ≠ 0)`); equality.
* step `n → n+1`: write `f_a = fun x => f (Fin.cons a x)`, `g_b` likewise (both `≥ 0`).
  1. `corrForm r f g = ∑_a ∑_b bitK r a b · corrForm r f_a g_b`: unfold `corrForm`, `sum_cube_succ` for `x` and for
     `y`, `corrK_cons`, then `Finset.sum_comm` to bring `∑_b` outside `∑_{x'}`, `Finset.mul_sum`; `ring_nf` per term.
  2. `≤ ∑_a ∑_b bitK r a b · ‖f_a‖ ‖g_b‖`: `Finset.sum_le_sum` twice, `mul_le_mul_of_nonneg_left` with the induction
     hypothesis and `bitK_nonneg (abs_le.2 ⟨by linarith, hr1⟩)`; reassociate (`mul_assoc`).
  3. `≤ bitNorm (1+r) (a ↦ ‖f_a‖) · bitNorm (1+r) (b ↦ ‖g_b‖)`: `bb_one_bit hr0 hr1` with `F a = ‖f_a‖`,
     `G b = ‖g_b‖` (`cubeNorm_nonneg`).
  4. `= ‖f‖ ‖g‖`: `cubeNorm_cons (by linarith : 0 < 1 + r)` for `f` and `g` (rewrite right to left).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem bb_tensor_fin {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (n : ℕ) (f g : (Fin n → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    corrForm r f g ≤ cubeNorm (1 + r) f * cubeNorm (1 + r) g := by
  induction n with
  | zero =>
    -- the cube `Fin 0 → Bool` is a single point `x₀`, where both sides equal `f x₀ * g x₀`
    have hp : (1 + r) ≠ 0 := by linarith
    have hsum : ∀ F : (Fin 0 → Bool) → ℝ, ∑ x, F x = F (fun a => false) := by
      intro F
      rw [Fintype.sum_unique]
      congr 1
      funext a
      exact a.elim0
    have hn : nullLaw (fun a : Fin 0 => false) = 1 := by
      rw [nullLaw_eq_inv]
      simp
    have hcorr : corrForm r f g = f (fun a => false) * g (fun a => false) := by
      unfold corrForm
      simp only [hsum, corrK, Fin.prod_univ_zero, one_mul]
    have hnorm : ∀ (h : (Fin 0 → Bool) → ℝ), (∀ x, 0 ≤ h x) →
        cubeNorm (1 + r) h = h (fun a => false) := by
      intro h hh
      unfold cubeNorm Streaming.expect
      simp only [hsum]
      rw [hn, one_mul]
      exact Real.rpow_rpow_inv (hh _) hp
    rw [hcorr, hnorm f hf, hnorm g hg]
  | succ n ih =>
    have hr : |r| ≤ 1 := abs_le.2 ⟨by linarith, hr1⟩
    have hp : (0:ℝ) < 1 + r := by linarith
    -- the form splits over the first coordinate of both points
    have h1 : corrForm r f g = ∑ a : Bool, ∑ b : Bool, bitK r a b *
        corrForm r (fun x : Fin n → Bool => f (Fin.cons a x)) (fun y : Fin n → Bool => g (Fin.cons b y)) := by
      unfold corrForm
      simp only [sum_cube_succ, corrK_cons, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
      ring
    have h2 : ∑ a : Bool, ∑ b : Bool, bitK r a b *
        corrForm r (fun x : Fin n → Bool => f (Fin.cons a x)) (fun y : Fin n → Bool => g (Fin.cons b y)) ≤
        ∑ a : Bool, ∑ b : Bool, bitK r a b *
          (cubeNorm (1 + r) (fun x : Fin n → Bool => f (Fin.cons a x)) *
            cubeNorm (1 + r) (fun y : Fin n → Bool => g (Fin.cons b y))) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      exact mul_le_mul_of_nonneg_left (ih _ _ (fun x => hf _) (fun y => hg _)) (bitK_nonneg hr a b)
    have h3 : ∑ a : Bool, ∑ b : Bool, bitK r a b *
          (cubeNorm (1 + r) (fun x : Fin n → Bool => f (Fin.cons a x)) *
            cubeNorm (1 + r) (fun y : Fin n → Bool => g (Fin.cons b y))) ≤
        bitNorm (1 + r) (fun a => cubeNorm (1 + r) (fun x : Fin n → Bool => f (Fin.cons a x))) *
          bitNorm (1 + r) (fun b => cubeNorm (1 + r) (fun y : Fin n → Bool => g (Fin.cons b y))) := by
      have := bb_one_bit hr0 hr1 (fun a => cubeNorm (1 + r) (fun x : Fin n → Bool => f (Fin.cons a x)))
        (fun b => cubeNorm (1 + r) (fun y : Fin n → Bool => g (Fin.cons b y)))
        (fun a => cubeNorm_nonneg _ (fun x => hf _)) (fun b => cubeNorm_nonneg _ (fun y => hg _))
      simp only [mul_assoc] at this ⊢
      exact this
    rw [cubeNorm_cons hp f hf, cubeNorm_cons hp g hg, h1]
    exact h2.trans h3

end GwExponent.Algebra
