-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutSetPoly

/-!
# One pairing term of Lemma X (package `CutPairTerm`)

`E_θ |∂_W a(μ_θ)| |∂_W b(μ_θ)| ≤ φ(d_a - |W|) φ(d_b - |W|) ‖∂_W a‖ ‖∂_W b‖`, with `φ = phiX Kf H`:
frame side (`u ≥ 8`) or pointwise side (`u ≤ 7`).
Source: CANCEL.md Lemma X, proof, bullet "(Each term)".

Proof plan. Write `u_a = d_a - |W|`, `u_b = d_b - |W|`; four cases on `8 ≤ u_a`, `8 ≤ u_b`
(`phiX`, `if_pos`/`if_neg`).
* both `≥ 8`: Cauchy-Schwarz in `θ` (`eθ (|X||Y|) ≤ √(eθ X²) √(eθ Y²)`, prove as a private helper from
  `Finset.inner_mul_le_norm_mul_norm` or `Finset.sum_mul_sq_le_sq_mul_sq`), then `dPart_sq_frame` twice;
  `Real.sqrt_le_sqrt`, `Real.sqrt_mul'` (`dNormSq ≥ 0`).
* `u_a ≤ 7`, `u_b ≥ 8`: `dPart_abs_le` with `(∑ μ²)^{u_a} ≤ H^{u_a}` (`pow_le_pow_left`, `∑ μ² ≥ 0`)
  bounds `|∂_W a|` pointwise by a constant `c_a ≥ 0`; then `eθ (c_a |Y|) = c_a eθ |Y|` and
  `eθ |Y| ≤ √(eθ Y²)` (`eθ_abs_le_sqrt`) with `dPart_sq_frame`. Symmetric case likewise.
* both `≤ 7`: pointwise on both sides; `eθ` of a function bounded by a constant `≥ 0` is `≤` that constant
  (`Θ` may be empty: then `eθ = 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Expectation of `|φ|·|ψ|` when `|φ| ≤ c` pointwise: pull the constant out. -/
private theorem eθ_abs_mul_le_const_left (φ ψ : Θ → ℝ) (c : ℝ) (h : ∀ θ, |φ θ| ≤ c) :
    eθ (fun θ => |φ θ| * |ψ θ|) ≤ c * eθ (fun θ => |ψ θ|) := by
  unfold eθ
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro θ _
  exact mul_le_mul_of_nonneg_right (h θ) (abs_nonneg _)

/-- Expectation of `|φ|·|ψ|` when `|ψ| ≤ c` pointwise: pull the constant out. -/
private theorem eθ_abs_mul_le_const_right (φ ψ : Θ → ℝ) (c : ℝ) (h : ∀ θ, |ψ θ| ≤ c) :
    eθ (fun θ => |φ θ| * |ψ θ|) ≤ c * eθ (fun θ => |φ θ|) := by
  unfold eθ
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro θ _
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (h θ) (abs_nonneg _)

/-- A function bounded pointwise by `c ≥ 0` has expectation at most `c`. -/
private theorem eθ_le_of_le_const (f : Θ → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ θ, f θ ≤ c) :
    eθ f ≤ c := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · rw [h0]
    simp [hc]
  · have hn : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.2 hpos
    rw [div_le_iff₀ hn]
    have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset Θ) f c (fun θ _ => h θ)
    rw [nsmul_eq_mul, Finset.card_univ] at hs
    linarith [mul_comm c (Fintype.card Θ : ℝ)]

/-- Cauchy-Schwarz for the expectation of `|X|·|Y|`. -/
private theorem eθ_abs_mul_le_sqrt_mul (X Y : Θ → ℝ) :
    eθ (fun θ => |X θ| * |Y θ|) ≤
      Real.sqrt (eθ (fun θ => X θ ^ 2)) * Real.sqrt (eθ (fun θ => Y θ ^ 2)) := by
  unfold eθ
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset Θ) (fun θ => |X θ|) (fun θ => |Y θ|)
  simp only [sq_abs] at hcs
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0]
  · have hn : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.2 hpos
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, div_mul_div_comm,
      Real.mul_self_sqrt hn.le]
    exact div_le_div_of_nonneg_right hcs hn.le

/-- `√x ≤ √c · √N` from `x ≤ c · N` with `c ≥ 0`. -/
private theorem sqrt_le_sqrt_mul_sqrt {x c N : ℝ} (hc : 0 ≤ c) (hx : x ≤ c * N) :
    Real.sqrt x ≤ Real.sqrt c * Real.sqrt N := by
  rw [← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hx

/-- The per-side factor `phiX` in the frame regime. -/
private theorem phiX_of_le' (Kf : ℕ → ℝ) (H : ℝ) {u : ℕ} (h : 8 ≤ u) :
    phiX Kf H u = Real.sqrt (Kf u / (u.factorial : ℝ)) := by
  simp [phiX, h]

/-- The per-side factor `phiX` in the pointwise regime. -/
private theorem phiX_of_not_le' (Kf : ℕ → ℝ) (H : ℝ) {u : ℕ} (h : ¬ 8 ≤ u) :
    phiX Kf H u = Real.sqrt (H ^ u / (u.factorial : ℝ)) := by
  simp [phiX, h]

omit [Fintype Θ] in
/-- Pointwise bound `|∂_W a(μ_θ)| ≤ √‖∂_W a‖² · √(H^u / u!)` on the sphere `∑ μ² ≤ H`. -/
private theorem dPart_pt_le (μ : Θ → ι → ℝ) (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d)
    (W : Finset ι) {H : ℝ} (hH : ∀ θ, ∑ l, μ θ l ^ 2 ≤ H) (θ : Θ) :
    |dPart a W (μ θ)| ≤
      Real.sqrt (dNormSq a W) * Real.sqrt (H ^ (d - W.card) / ((d - W.card).factorial : ℝ)) := by
  refine (dPart_abs_le a ha W (μ θ)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => sq_nonneg _) (hH θ) _

theorem pair_term_le (μ : Θ → ι → ℝ) (a b : (ι → Bool) → ℝ) {da db : ℕ} (ha : Homog a da)
    (hb : Homog b db) (W : Finset ι) {H : ℝ} (hH : ∀ θ, ∑ l, μ θ l ^ 2 ≤ H) (Kf : ℕ → ℝ)
    (hK0 : ∀ u, 0 ≤ Kf u) (hK : ∀ u, 8 ≤ u → FrameBound μ u (Kf u)) :
    eθ (fun θ => |dPart a W (μ θ)| * |dPart b W (μ θ)|) ≤
      phiX Kf H (da - W.card) * phiX Kf H (db - W.card) *
        Real.sqrt (dNormSq a W) * Real.sqrt (dNormSq b W) := by
  -- frame bound on the square of each side (only used when the side has `u ≥ 8`)
  have hfa : 8 ≤ da - W.card →
      eθ (fun θ => dPart a W (μ θ) ^ 2) ≤
        Kf (da - W.card) / ((da - W.card).factorial : ℝ) * dNormSq a W :=
    fun h => dPart_sq_frame μ a ha W (hK _ h)
  have hfb : 8 ≤ db - W.card →
      eθ (fun θ => dPart b W (μ θ) ^ 2) ≤
        Kf (db - W.card) / ((db - W.card).factorial : ℝ) * dNormSq b W :=
    fun h => dPart_sq_frame μ b hb W (hK _ h)
  have hc_a : 0 ≤ Kf (da - W.card) / ((da - W.card).factorial : ℝ) :=
    div_nonneg (hK0 _) (Nat.cast_nonneg _)
  have hc_b : 0 ≤ Kf (db - W.card) / ((db - W.card).factorial : ℝ) :=
    div_nonneg (hK0 _) (Nat.cast_nonneg _)
  have hpa := dPart_pt_le μ a ha W hH
  have hpb := dPart_pt_le μ b hb W hH
  by_cases ha8 : 8 ≤ da - W.card <;> by_cases hb8 : 8 ≤ db - W.card
  · -- both sides in the frame regime: Cauchy-Schwarz in θ, then the frame bounds
    rw [phiX_of_le' Kf H ha8, phiX_of_le' Kf H hb8]
    calc eθ (fun θ => |dPart a W (μ θ)| * |dPart b W (μ θ)|)
        ≤ Real.sqrt (eθ (fun θ => dPart a W (μ θ) ^ 2)) *
          Real.sqrt (eθ (fun θ => dPart b W (μ θ) ^ 2)) := eθ_abs_mul_le_sqrt_mul _ _
      _ ≤ (Real.sqrt (Kf (da - W.card) / ((da - W.card).factorial : ℝ)) * Real.sqrt (dNormSq a W)) *
          (Real.sqrt (Kf (db - W.card) / ((db - W.card).factorial : ℝ)) * Real.sqrt (dNormSq b W)) :=
          mul_le_mul (sqrt_le_sqrt_mul_sqrt hc_a (hfa ha8))
            (sqrt_le_sqrt_mul_sqrt hc_b (hfb hb8)) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  · -- `a` in the frame regime, `b` pointwise: bound `|∂_W b|` by a constant
    rw [phiX_of_le' Kf H ha8, phiX_of_not_le' Kf H hb8]
    calc eθ (fun θ => |dPart a W (μ θ)| * |dPart b W (μ θ)|)
        ≤ Real.sqrt (dNormSq b W) * Real.sqrt (H ^ (db - W.card) / ((db - W.card).factorial : ℝ)) *
          eθ (fun θ => |dPart a W (μ θ)|) :=
          eθ_abs_mul_le_const_right _ _ _ hpb
      _ ≤ (Real.sqrt (dNormSq b W) * Real.sqrt (H ^ (db - W.card) / ((db - W.card).factorial : ℝ))) *
          (Real.sqrt (Kf (da - W.card) / ((da - W.card).factorial : ℝ)) * Real.sqrt (dNormSq a W)) :=
          mul_le_mul_of_nonneg_left
            ((eθ_abs_le_sqrt _).trans (sqrt_le_sqrt_mul_sqrt hc_a (hfa ha8)))
            (by positivity)
      _ = _ := by ring
  · -- `a` pointwise, `b` in the frame regime: symmetric to the previous case
    rw [phiX_of_not_le' Kf H ha8, phiX_of_le' Kf H hb8]
    calc eθ (fun θ => |dPart a W (μ θ)| * |dPart b W (μ θ)|)
        ≤ Real.sqrt (dNormSq a W) * Real.sqrt (H ^ (da - W.card) / ((da - W.card).factorial : ℝ)) *
          eθ (fun θ => |dPart b W (μ θ)|) :=
          eθ_abs_mul_le_const_left _ _ _ hpa
      _ ≤ (Real.sqrt (dNormSq a W) * Real.sqrt (H ^ (da - W.card) / ((da - W.card).factorial : ℝ))) *
          (Real.sqrt (Kf (db - W.card) / ((db - W.card).factorial : ℝ)) * Real.sqrt (dNormSq b W)) :=
          mul_le_mul_of_nonneg_left
            ((eθ_abs_le_sqrt _).trans (sqrt_le_sqrt_mul_sqrt hc_b (hfb hb8)))
            (by positivity)
      _ = _ := by ring
  · -- both sides pointwise: the product is bounded pointwise by a constant
    rw [phiX_of_not_le' Kf H ha8, phiX_of_not_le' Kf H hb8]
    calc eθ (fun θ => |dPart a W (μ θ)| * |dPart b W (μ θ)|)
        ≤ Real.sqrt (dNormSq a W) * Real.sqrt (H ^ (da - W.card) / ((da - W.card).factorial : ℝ)) *
          (Real.sqrt (dNormSq b W) * Real.sqrt (H ^ (db - W.card) / ((db - W.card).factorial : ℝ))) :=
          eθ_le_of_le_const _ (by positivity) fun θ =>
            mul_le_mul (hpa θ) (hpb θ) (abs_nonneg _) (by positivity)
      _ = _ := by ring

end GwExponent.Algebra
