-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBOneBit

/-!
# Bookkeeping on the cube for the tensorisation (package `BBCube`, part BB)

Statements (`Fin (n+1) → Bool` split as first coordinate × rest via `Fin.cons`):
* `nullLaw_eq_inv`: `nullLaw x = (2^{|ι|})⁻¹`; `expect_null_nonneg`: `E₀ f ≥ 0` for `f ≥ 0`;
* `bitK_nonneg`: `0 ≤ bitK r a b` for `|r| ≤ 1`; `corrK_nonneg`;
* `cubeNorm_nonneg`, `cubeNorm_rpow`: `‖f‖_p^p = E₀ f^p` (`f ≥ 0`, `p > 0`);
* `sum_cube_succ`: `∑_{x : Fin (n+1) → Bool} F x = ∑_a ∑_{x'} F (Fin.cons a x')`;
* `corrK_cons`: `corrK r (cons a x) (cons b y) = bitK r a b · corrK r x y`;
* `expect_null_cons`: `E₀ F = (∑_a E₀[F (cons a ·)]) / 2`;
* `cubeNorm_cons`: `‖f‖_p = bitNorm p (a ↦ ‖f (cons a ·)‖_p)` (`f ≥ 0`, `p > 0`): the slice norms average exactly.

Proof plan.
* `nullLaw_eq_inv`: copy the private `wal_nullLaw` of `Walsh.lean`
  (`simp [nullLaw, prodLaw, Finset.prod_const, Finset.card_univ]`).
* `expect_null_nonneg`: `Finset.sum_nonneg`, `nullLaw_eq_inv`, `inv_nonneg`, `pow_nonneg`.
* `bitK_nonneg`: `cases a <;> cases b <;> simp [bitK, sgn] <;> linarith [abs_le.1 hr]`. `corrK_nonneg`: `Finset.prod_nonneg`.
* `cubeNorm_nonneg`: `Real.rpow_nonneg (expect_null_nonneg _ (fun x => Real.rpow_nonneg (hf x) _))`.
* `cubeNorm_rpow`: `Real.rpow_inv_rpow (E ≥ 0) hp.ne'` (`(x ^ y⁻¹) ^ y = x`).
* `sum_cube_succ`: `(Fin.consEquiv (fun _ => Bool)).sum_comp` (or `Fintype.sum_equiv`), then
  `Fintype.sum_prod_type`; `Fin.consEquiv_apply`.
* `corrK_cons`: `unfold corrK; rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]`.
* `expect_null_cons`: unfold `expect`, `sum_cube_succ`, `nullLaw_eq_inv` on both cards (`Fintype.card_fin`,
  `pow_succ`), `Finset.mul_sum`, `Finset.sum_div`; `ring`/`field_simp`.
* `cubeNorm_cons`: unfold `cubeNorm`, `bitNorm`; inside `bitNorm` rewrite `(‖f_a‖_p)^p = E₀ f_a^p` by `cubeNorm_rpow`
  (the slices are `≥ 0`); `expect_null_cons` applied to `fun x => f x ^ p`; `Fintype.sum_bool`; then the two sides are
  syntactically `((E_t + E_f)/2)^{p⁻¹}`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Helper: the one-bit kernel is nonnegative for `|r| ≤ 1` (stated before the general section so that
`corrK_nonneg` can use it). -/
private lemma bitK_nonneg_aux {r : ℝ} (hr : |r| ≤ 1) (a b : Bool) : 0 ≤ bitK r a b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  cases a <;> cases b <;> simp [bitK, sgn] <;> linarith

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform weight `nullLaw x = 2^{-|ι|}` does not depend on `x`. -/
theorem nullLaw_eq_inv (x : ι → Bool) : nullLaw x = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp [nullLaw, prodLaw, Finset.prod_const, Finset.card_univ]

/-- The uniform expectation of a nonnegative function is nonnegative. -/
theorem expect_null_nonneg {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expect nullLaw f := by
  unfold GwExponent.Streaming.expect
  refine Finset.sum_nonneg fun x _ => ?_
  rw [nullLaw_eq_inv]
  exact mul_nonneg (inv_nonneg.2 (pow_nonneg (by norm_num) _)) (hf x)

/-- The product kernel `corrK r` is nonnegative for `|r| ≤ 1`. -/
theorem corrK_nonneg {r : ℝ} (hr : |r| ≤ 1) (x y : ι → Bool) : 0 ≤ corrK r x y := by
  exact Finset.prod_nonneg fun i _ => bitK_nonneg_aux hr (x i) (y i)

/-- The cube norm of a nonnegative function is nonnegative. -/
theorem cubeNorm_nonneg (p : ℝ) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ cubeNorm p f := by
  unfold cubeNorm
  exact Real.rpow_nonneg (expect_null_nonneg fun x => Real.rpow_nonneg (hf x) _) _

/-- `‖f‖_p^p = E₀ f^p` for nonnegative `f`. -/
theorem cubeNorm_rpow {p : ℝ} (hp : 0 < p) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    cubeNorm p f ^ p = expect nullLaw (fun x => f x ^ p) := by
  unfold cubeNorm
  exact Real.rpow_inv_rpow (expect_null_nonneg fun x => Real.rpow_nonneg (hf x) _) hp.ne'

end General

theorem bitK_nonneg {r : ℝ} (hr : |r| ≤ 1) (a b : Bool) : 0 ≤ bitK r a b := by
  exact bitK_nonneg_aux hr a b

/-- Splitting a sum over the cube by its first coordinate. -/
theorem sum_cube_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ a : Bool, ∑ x : Fin n → Bool, F (Fin.cons a x) := by
  calc ∑ x, F x
      = ∑ p : Bool × (Fin n → Bool), F (Fin.cons p.1 p.2) :=
        (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
          (fun p => F (Fin.cons p.1 p.2)) F (fun p => rfl)).symm
    _ = ∑ a : Bool, ∑ x : Fin n → Bool, F (Fin.cons a x) := Fintype.sum_prod_type _

/-- The kernel factorises over the first coordinate. -/
theorem corrK_cons {n : ℕ} (r : ℝ) (a b : Bool) (x y : Fin n → Bool) :
    corrK r (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) = bitK r a b * corrK r x y := by
  unfold corrK
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- The uniform expectation splits over the first coordinate, with the factor `1/2` from the first bit. -/
theorem expect_null_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    expect nullLaw F = (∑ a : Bool, expect nullLaw (fun x : Fin n → Bool => F (Fin.cons a x))) / 2 := by
  unfold GwExponent.Streaming.expect
  rw [sum_cube_succ]
  simp only [nullLaw_eq_inv, Fintype.card_fin, pow_succ, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The cube norm averages exactly over the first coordinate: the slice norms combine by `bitNorm`. -/
theorem cubeNorm_cons {n : ℕ} {p : ℝ} (hp : 0 < p) (f : (Fin (n + 1) → Bool) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    cubeNorm p f = bitNorm p (fun a => cubeNorm p (fun x : Fin n → Bool => f (Fin.cons a x))) := by
  have hF : ∀ a : Bool, (cubeNorm p (fun x : Fin n → Bool => f (Fin.cons a x))) ^ p
      = expect nullLaw (fun x : Fin n → Bool => f (Fin.cons a x) ^ p) :=
    fun a => cubeNorm_rpow hp (fun x => hf _)
  have hE : expect nullLaw (fun x => f x ^ p)
      = (∑ a : Bool, expect nullLaw (fun x : Fin n → Bool => f (Fin.cons a x) ^ p)) / 2 :=
    expect_null_cons (fun x => f x ^ p)
  rw [Fintype.sum_bool] at hE
  unfold bitNorm
  simp only [hF]
  unfold cubeNorm
  rw [hE]

end GwExponent.Algebra
