-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs
import GwExponent.Algebra.SpineCore

/-!
# Projections onto spans of dimension at most s (package `TreeProj`, TREE Lemma 2.1 (ii), Lemma 4.3)

For an orthonormal-or-zero family `ψ` (`IsONZ`, Spine): `betaSq ψ y = ‖P_{span ψ} y^{⊗n}‖²`.
* `inSpanG_trans`: spans are transitive.
* `onz_expand`: `x ∈ span ψ ⇒ x = ∑_a ⟨ψ_a, x⟩ ψ_a`.
* `onz_coef_sq_le`: Bessel `∑_a ⟨ψ_a, x⟩² ≤ ‖x‖²`.
* `resp_le_beta`: `|⟨x, y^{⊗n}⟩| ≤ ‖x‖ √betaSq` on `span ψ`.
* `beta_le_of_resp`: conversely, a bound `|⟨x, y^{⊗n}⟩| ≤ M ‖x‖` on `span ψ` gives `√betaSq ≤ M` (test vector
  `x = ∑_a ⟨ψ_a, y^{⊗n}⟩ ψ_a`, whose response is `betaSq` and whose squared norm is `≤ betaSq`).
* `betaSq_frame`: `E_θ betaSq ψ μ_θ ≤ K s` from `FrameBound μ n K` (`‖ψ_a‖² ≤ 1`). This is the leaf charge.

Proof plan. `inSpanG_trans`: substitute and exchange sums. `onz_expand`: `onz_proj` (SpineCore) with the
coefficients of `hx` (`funext` to rewrite `x`). Bessel: `onz_bessel`, `wInner_self`. `resp_le_beta`: expand,
`tEval` is linear, Cauchy-Schwarz `Finset.inner_mul_le_norm_mul_norm`/`sum_mul_sq_le_sq_mul_sq`, Bessel,
`Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`. `beta_le_of_resp`: if `betaSq = 0` trivial; else apply `hb` to the test
vector, `wInner` of ONZ families (`IsONZ`: zero vectors have zero response since `tEval 0 = 0`), divide by
`√betaSq > 0`. `betaSq_frame`: `eθ` of a sum, `hF (ψ a)`, `tNormSq_le_one_of_onz`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of a combination of tensors: `tEval (∑_a c_a ψ_a) y = ∑_a c_a ⟨ψ_a, y^{⊗n}⟩`. -/
private theorem tp_tEval_comb {s n : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (c : Fin s → ℝ) (y : ι → ℝ) :
    tEval (fun w => ∑ a, c a * ψ a w) y = ∑ a, c a * tEval (ψ a) y := by
  unfold tEval
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => by ring

/-- For an orthonormal-or-zero family, `‖∑_a c_a ψ_a‖² ≤ ∑_a c_a²`. -/
private theorem tp_comb_normSq_le {s n : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (c : Fin s → ℝ) :
    wInner (fun w => ∑ a, c a * ψ a w) (fun w => ∑ a, c a * ψ a w) ≤ ∑ a, c a ^ 2 := by
  have e : wInner (fun w => ∑ a, c a * ψ a w) (fun w => ∑ a, c a * ψ a w)
      = ∑ a, c a * (∑ a', c a' * wInner (ψ a) (ψ a')) := by
    unfold wInner
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w _ => by ring
  rw [e]
  refine Finset.sum_le_sum fun a _ => ?_
  have hdiag : ∑ a', c a' * wInner (ψ a) (ψ a') = c a * wInner (ψ a) (ψ a) := by
    rw [Finset.sum_eq_single a]
    · intro a' _ ha'
      rw [hψ.1 a a' (Ne.symm ha'), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [hdiag]
  rcases hψ.2 a with h | h
  · rw [h]; nlinarith [sq_nonneg (c a)]
  · rw [h]; nlinarith [sq_nonneg (c a)]

theorem inSpanG_trans {n s t : ℕ} {G : Fin s → (Fin n → ι) → ℝ} {ψ : Fin t → (Fin n → ι) → ℝ}
    (hG : ∀ g, InSpanG ψ (G g)) {x : (Fin n → ι) → ℝ} (hx : InSpanG G x) : InSpanG ψ x := by
  obtain ⟨c, hc⟩ := hx
  choose d hd using hG
  refine ⟨fun a => ∑ g, c g * d g a, fun w => ?_⟩
  calc x w = ∑ g, c g * G g w := hc w
    _ = ∑ g, c g * ∑ a, d g a * ψ a w := Finset.sum_congr rfl fun g _ => by rw [hd g w]
    _ = ∑ a, (∑ g, c g * d g a) * ψ a w := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ => by ring

theorem onz_expand {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) {x : (Fin n → ι) → ℝ}
    (hx : InSpanG ψ x) (w : Fin n → ι) : x w = ∑ a, wInner (ψ a) x * ψ a w := by
  obtain ⟨c, hc⟩ := hx
  have hfun : x = fun u => ∑ k, c k * ψ k u := funext hc
  subst hfun
  exact onz_proj hψ c w

theorem onz_coef_sq_le {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) (x : (Fin n → ι) → ℝ) :
    ∑ a, wInner (ψ a) x ^ 2 ≤ tNormSq x := by
  have h := onz_bessel hψ x
  rwa [wInner_self] at h

theorem betaSq_nonneg {n s : ℕ} (ψ : Fin s → (Fin n → ι) → ℝ) (y : ι → ℝ) : 0 ≤ betaSq ψ y := by
  unfold betaSq
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

theorem resp_le_beta {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) {x : (Fin n → ι) → ℝ}
    (hx : InSpanG ψ x) (y : ι → ℝ) :
    |tEval x y| ≤ Real.sqrt (tNormSq x) * Real.sqrt (betaSq ψ y) := by
  have hx' : x = fun w => ∑ a, wInner (ψ a) x * ψ a w := funext (onz_expand hψ hx)
  have h1 : tEval x y = ∑ a, wInner (ψ a) x * tEval (ψ a) y := by
    conv_lhs => rw [hx']
    exact tp_tEval_comb ψ (fun a => wInner (ψ a) x) y
  have hA := onz_coef_sq_le hψ x
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => wInner (ψ a) x)
    (fun a => tEval (ψ a) y)
  rw [h1]
  calc |∑ a, wInner (ψ a) x * tEval (ψ a) y|
      ≤ Real.sqrt ((∑ a, wInner (ψ a) x ^ 2) * ∑ a, tEval (ψ a) y ^ 2) := Real.abs_le_sqrt hCS
    _ = Real.sqrt (∑ a, wInner (ψ a) x ^ 2) * Real.sqrt (betaSq ψ y) := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
        rfl
    _ ≤ Real.sqrt (tNormSq x) * Real.sqrt (betaSq ψ y) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)

theorem beta_le_of_resp {n s : ℕ} {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) {y : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ x, InSpanG ψ x → |tEval x y| ≤ M * Real.sqrt (tNormSq x)) :
    Real.sqrt (betaSq ψ y) ≤ M := by
  have hB : 0 ≤ betaSq ψ y := betaSq_nonneg ψ y
  -- test vector `v = ∑_a ⟨ψ_a, y^{⊗n}⟩ ψ_a`
  set v : (Fin n → ι) → ℝ := fun w => ∑ a, tEval (ψ a) y * ψ a w with hv_def
  have hv_mem : InSpanG ψ v := ⟨fun a => tEval (ψ a) y, fun w => rfl⟩
  have hresp : tEval v y = betaSq ψ y := by
    calc tEval v y = ∑ a, tEval (ψ a) y * tEval (ψ a) y :=
          tp_tEval_comb ψ (fun a => tEval (ψ a) y) y
      _ = betaSq ψ y := by
          unfold betaSq
          exact Finset.sum_congr rfl fun a _ => (sq _).symm
  have hnorm : tNormSq v ≤ betaSq ψ y := by
    rw [← wInner_self]
    exact tp_comb_normSq_le hψ (fun a => tEval (ψ a) y)
  have hle : Real.sqrt (tNormSq v) ≤ Real.sqrt (betaSq ψ y) := Real.sqrt_le_sqrt hnorm
  have hsq : Real.sqrt (betaSq ψ y) ^ 2 = betaSq ψ y := Real.sq_sqrt hB
  have hkey : betaSq ψ y ≤ M * Real.sqrt (betaSq ψ y) := by
    calc betaSq ψ y = |tEval v y| := by rw [hresp, abs_of_nonneg hB]
      _ ≤ M * Real.sqrt (tNormSq v) := hb v hv_mem
      _ ≤ M * Real.sqrt (betaSq ψ y) := mul_le_mul_of_nonneg_left hle hM
  nlinarith [Real.sqrt_nonneg (betaSq ψ y), hsq, hkey, hM]

theorem betaSq_frame {Θ : Type*} [Fintype Θ] (μ : Θ → ι → ℝ) {n s : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hF : FrameBound μ n K) {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) :
    eθ (fun θ => betaSq ψ (μ θ)) ≤ K * s := by
  have hterm : ∀ a, eθ (fun θ => tEval (ψ a) (μ θ) ^ 2) ≤ K := by
    intro a
    have h2 : tNormSq (ψ a) ≤ 1 := tNormSq_le_one_of_onz hψ a
    exact (hF (ψ a)).trans (mul_le_of_le_one_right hK h2)
  calc eθ (fun θ => betaSq ψ (μ θ))
      = ∑ a, eθ (fun θ => tEval (ψ a) (μ θ) ^ 2) := by
        unfold eθ betaSq
        rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ ∑ _a : Fin s, K := Finset.sum_le_sum fun a _ => hterm a
    _ = K * s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end GwExponent.Algebra
