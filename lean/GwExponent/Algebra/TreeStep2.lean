-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeHS
import GwExponent.Algebra.TreeProd2

/-!
# Lemma 4.3, case-2 term (package `TreeStep2`)

For `x ∈ V_k` and a case-2 class (`f < b`, `k1 ∈ [8, k - f - 8]`, `k2 = k - f - k1`):
`w2 |⟨D2 x, y^{⊗k}⟩| ≤ √w2 · N_s · hh^f · β_{k1} β_{k2} ‖x‖` (operator norm of `ι*` is `≤ hh^f`).

Proof plan. As `step_case1` with `contr_inSpan2` and `resp_prod2` (bases `ψ k1`, `ψ (k-f-k1)`, generators
`G k1`, `G (k-f-k1)`), then `tNormSq_contr_le` (`(hh²)^f`, `Real.sqrt` of it is `hh^f` since `hh ≥ 0`) and the norm
part of `hS`: `w2 ‖D2 x‖² ≤ N_s² ‖x‖²`, so `w2 ‖D2 x‖ ≤ √w2 N_s ‖x‖`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A family whose members lie in the span of `G` spans no more than `G` does: `InSpanG` is transitive. -/
private lemma inSpanG_of_inSpanG {n s t : ℕ} {G : Fin s → (Fin n → ι) → ℝ} {B : Fin t → (Fin n → ι) → ℝ}
    (hB : ∀ a, InSpanG G (B a)) {x : (Fin n → ι) → ℝ} (hx : InSpanG B x) : InSpanG G x := by
  obtain ⟨c, hc⟩ := hx
  have hB' : ∀ a, ∃ e : Fin s → ℝ, ∀ w, B a w = ∑ g, e g * G g w := hB
  choose e he using hB'
  refine ⟨fun g => ∑ a, c a * e a g, fun w => ?_⟩
  rw [hc w]
  simp only [he, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => by ring

theorem step_case2 {s b jhi k : ℕ} {G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} {Ns : ℝ}
    {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) (hk : kLeaf b ≤ k) (hkj : k ≤ jhi)
    {ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} (hψ : ∀ k, IsONZ (ψ k))
    (hGψ : ∀ k g, InSpanG (ψ k) (G k g)) (hψG : ∀ k a, InSpanG (G k) (ψ k a)) {f k1 : ℕ} (hf : f ∈ range b)
    (hk1 : k1 ∈ Icc 8 (k - f - 8)) {y : ι → ℝ} {hh : ℝ} (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2)
    (hNs : 0 ≤ Ns) {x : (Fin k → ι) → ℝ} (hx : InSpanG (ψ k) x) :
    (w2 k f k1 : ℝ) * |tEval (D2 k f k1 x) y| ≤
      Real.sqrt (w2 k f k1 : ℝ) * Ns * hh ^ f * Real.sqrt (betaSq (ψ k1) y) *
        Real.sqrt (betaSq (ψ (k - f - k1)) y) * Real.sqrt (tNormSq x) := by
  -- the split of `T = D2 x` and its norm bound, from hypothesis (S) (`x ∈ V_k` by transitivity)
  have hxG : InSpanG (G k) x := inSpanG_of_inSpanG (hψG k) hx
  obtain ⟨_, _, hcase2⟩ := hS k hk hkj x hxG
  obtain ⟨⟨hcon, Q, hQ⟩, hnorm⟩ := hcase2 f hf k1 hk1
  -- `ι*` maps the case-2 tensor into `span G_{k1} ⊗ span G_{k-f-k1}`, and `tEval` is preserved
  have hz := contr_inSpan2 hcon y (⟨Q, hQ⟩ : ∃ Q : Fin s → Fin s → (Fin f → ι) → ℝ, ∀ u v1 v2,
    D2 k f k1 x (catW hcon u (Fin.append v1 v2)) =
      ∑ g1, ∑ g2, Q g1 g2 u * G k1 g1 v1 * G (k - f - k1) g2 v2)
  have hresp := resp_prod2 (hψ k1) (hψ (k - f - k1)) (hGψ k1) (hGψ (k - f - k1)) hz y
  have htE : tEval (D2 k f k1 x) y = tEval (contr hcon y (D2 k f k1 x)) y :=
    (tEval_contr hcon y _).symm
  have hsq := tNormSq_contr_le hcon hy (D2 k f k1 x)
  -- the square-root bound `√(‖ι* T‖²) ≤ hh^f √(‖T‖²)`
  have hpow : (hh ^ 2) ^ f = (hh ^ f) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hTnn : 0 ≤ tNormSq (D2 k f k1 x) := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hcontr : Real.sqrt (tNormSq (contr hcon y (D2 k f k1 x)))
      ≤ hh ^ f * Real.sqrt (tNormSq (D2 k f k1 x)) := by
    calc Real.sqrt (tNormSq (contr hcon y (D2 k f k1 x)))
        ≤ Real.sqrt ((hh ^ 2) ^ f * tNormSq (D2 k f k1 x)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((hh ^ 2) ^ f) * Real.sqrt (tNormSq (D2 k f k1 x)) :=
          Real.sqrt_mul (pow_nonneg (sq_nonneg hh) f) _
      _ = hh ^ f * Real.sqrt (tNormSq (D2 k f k1 x)) := by
          rw [hpow, Real.sqrt_sq (pow_nonneg hhh f)]
  -- `|⟨T, y^{⊗k}⟩| ≤ hh^f √‖T‖² √β_{k1} √β_{k-f-k1}`
  have hmain : |tEval (D2 k f k1 x) y| ≤
      hh ^ f * Real.sqrt (tNormSq (D2 k f k1 x)) * Real.sqrt (betaSq (ψ k1) y) *
        Real.sqrt (betaSq (ψ (k - f - k1)) y) := by
    calc |tEval (D2 k f k1 x) y| = |tEval (contr hcon y (D2 k f k1 x)) y| := by rw [htE]
      _ ≤ Real.sqrt (tNormSq (contr hcon y (D2 k f k1 x))) * Real.sqrt (betaSq (ψ k1) y) *
            Real.sqrt (betaSq (ψ (k - f - k1)) y) := hresp
      _ ≤ hh ^ f * Real.sqrt (tNormSq (D2 k f k1 x)) * Real.sqrt (betaSq (ψ k1) y) *
            Real.sqrt (betaSq (ψ (k - f - k1)) y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcontr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- the norm part of (S): `w2 √‖T‖² ≤ √w2 N_s √‖x‖²`
  have hw2 : (w2 k f k1 : ℝ) * Real.sqrt (tNormSq (D2 k f k1 x)) ≤
      Real.sqrt (w2 k f k1 : ℝ) * Ns * Real.sqrt (tNormSq x) := by
    have h1 : (w2 k f k1 : ℝ) = Real.sqrt (w2 k f k1 : ℝ) * Real.sqrt (w2 k f k1 : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have h2 : Real.sqrt ((w2 k f k1 : ℝ) * tNormSq (D2 k f k1 x)) ≤ Ns * Real.sqrt (tNormSq x) := by
      calc Real.sqrt ((w2 k f k1 : ℝ) * tNormSq (D2 k f k1 x))
          ≤ Real.sqrt (Ns ^ 2 * tNormSq x) := Real.sqrt_le_sqrt hnorm
        _ = Real.sqrt (Ns ^ 2) * Real.sqrt (tNormSq x) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = Ns * Real.sqrt (tNormSq x) := by rw [Real.sqrt_sq hNs]
    have h3 : Real.sqrt ((w2 k f k1 : ℝ) * tNormSq (D2 k f k1 x)) =
        Real.sqrt (w2 k f k1 : ℝ) * Real.sqrt (tNormSq (D2 k f k1 x)) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    calc (w2 k f k1 : ℝ) * Real.sqrt (tNormSq (D2 k f k1 x))
        = Real.sqrt (w2 k f k1 : ℝ) * Real.sqrt ((w2 k f k1 : ℝ) * tNormSq (D2 k f k1 x)) := by
          rw [h3, ← mul_assoc, ← h1]
      _ ≤ Real.sqrt (w2 k f k1 : ℝ) * (Ns * Real.sqrt (tNormSq x)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (w2 k f k1 : ℝ) * Ns * Real.sqrt (tNormSq x) := by ring
  -- multiply `hmain` by `w2 ≥ 0` and apply `hw2`
  calc (w2 k f k1 : ℝ) * |tEval (D2 k f k1 x) y|
      ≤ (w2 k f k1 : ℝ) * (hh ^ f * Real.sqrt (tNormSq (D2 k f k1 x)) * Real.sqrt (betaSq (ψ k1) y) *
          Real.sqrt (betaSq (ψ (k - f - k1)) y)) :=
        mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)
    _ = hh ^ f * Real.sqrt (betaSq (ψ k1) y) * Real.sqrt (betaSq (ψ (k - f - k1)) y) *
          ((w2 k f k1 : ℝ) * Real.sqrt (tNormSq (D2 k f k1 x))) := by ring
    _ ≤ hh ^ f * Real.sqrt (betaSq (ψ k1) y) * Real.sqrt (betaSq (ψ (k - f - k1)) y) *
          (Real.sqrt (w2 k f k1 : ℝ) * Ns * Real.sqrt (tNormSq x)) :=
        mul_le_mul_of_nonneg_left hw2
          (mul_nonneg (mul_nonneg (pow_nonneg hhh f) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = Real.sqrt (w2 k f k1 : ℝ) * Ns * hh ^ f * Real.sqrt (betaSq (ψ k1) y) *
          Real.sqrt (betaSq (ψ (k - f - k1)) y) * Real.sqrt (tNormSq x) := by ring

end GwExponent.Algebra
