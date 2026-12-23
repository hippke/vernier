-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeHS

/-!
# Lemma 4.3, case-1 term (package `TreeStep1`)

For `x ∈ V_k` and a case-1 class `f ∈ [b, b+6]`:
`w1 |⟨D1 x, y^{⊗k}⟩| ≤ √w1 · √(w1 · splitHS1) · ‖P_{V_{k-f}} y^{⊗(k-f)}‖ · ‖x‖`.

Proof plan. `x ∈ span G k` (`inSpanG_trans` with `hψG`); `hS` gives `IsSplit1 f (G (k-f)) (D1 k f x)` with a proof
`h' : f + (k - f) = k`; `splitHS1 k f = splitHS h'` (`dif_pos`, proof irrelevance). `tEval_contr`,
`contr_inSpan1` and `inSpanG_trans` (with `hGψ`) put `ι* D1 x` in `span ψ (k - f)`; `resp_le_beta`;
`hs_bound`; finally `w1 √(HS ‖x‖²) = √w1 √(w1 HS) ‖x‖` (`Real.sqrt_mul`, `Real.mul_self_sqrt`, `w1 ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem step_case1 {s b jhi k : ℕ} {G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} {Ns : ℝ}
    {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) (hk : kLeaf b ≤ k) (hkj : k ≤ jhi)
    {ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} (hψ : ∀ k, IsONZ (ψ k))
    (hGψ : ∀ k g, InSpanG (ψ k) (G k g)) (hψG : ∀ k a, InSpanG (G k) (ψ k a)) {f : ℕ} (hf : f ∈ Icc b (b + 6))
    (y : ι → ℝ) {x : (Fin k → ι) → ℝ} (hx : InSpanG (ψ k) x) :
    (w1 k f : ℝ) * |tEval (D1 k f x) y| ≤
      Real.sqrt (w1 k f : ℝ) * Real.sqrt ((w1 k f : ℝ) * splitHS1 k f y (D1 k f) (ψ k)) *
        Real.sqrt (betaSq (ψ (k - f)) y) * Real.sqrt (tNormSq x) := by
  have hfk : f ≤ k := by
    unfold kLeaf at hk
    have := (Finset.mem_Icc.mp hf).2
    omega
  -- the case-1 split of `D1 x` (proof `h'` of `f + (k - f) = k`)
  have hxG : InSpanG (G k) x := inSpanG_trans (fun a => hψG k a) hx
  obtain ⟨h', Q, hQ⟩ := ((hS k hk hkj x hxG).2.1 f hf).1
  -- the contraction `ι* D1 x` lies in `span ψ (k - f)`
  have hspan : InSpanG (ψ (k - f)) (contr h' y (D1 k f x)) :=
    inSpanG_trans (fun g => hGψ (k - f) g) (contr_inSpan1 h' y ⟨Q, hQ⟩)
  have hresp := resp_le_beta (hψ (k - f)) hspan y
  have htE : tEval (D1 k f x) y = tEval (contr h' y (D1 k f x)) y :=
    (tEval_contr h' y (D1 k f x)).symm
  -- the Hilbert-Schmidt bound of the node
  have hsb := hs_bound h' y (D1 k f) (hψ k) hx
  have hS1 : splitHS1 k f y (D1 k f) (ψ k) = splitHS h' y (D1 k f) (ψ k) := by
    unfold splitHS1
    simp only [hfk, dite_true]
  have hS0 : 0 ≤ splitHS h' y (D1 k f) (ψ k) := splitHS_nonneg h' y _ _
  have hT : 0 ≤ tNormSq x := by
    unfold tNormSq
    exact Finset.sum_nonneg fun w _ => sq_nonneg _
  have hW : (0 : ℝ) ≤ (w1 k f : ℝ) := Nat.cast_nonneg _
  -- `|⟨D1 x, y⟩| ≤ √(HS · ‖x‖²) √β`
  have hbound : |tEval (D1 k f x) y| ≤
      Real.sqrt (splitHS h' y (D1 k f) (ψ k)) * Real.sqrt (tNormSq x) *
        Real.sqrt (betaSq (ψ (k - f)) y) := by
    rw [htE]
    calc |tEval (contr h' y (D1 k f x)) y|
        ≤ Real.sqrt (tNormSq (contr h' y (D1 k f x))) * Real.sqrt (betaSq (ψ (k - f)) y) := hresp
      _ ≤ Real.sqrt (splitHS h' y (D1 k f) (ψ k) * tNormSq x) * Real.sqrt (betaSq (ψ (k - f)) y) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsb) (Real.sqrt_nonneg _)
      _ = Real.sqrt (splitHS h' y (D1 k f) (ψ k)) * Real.sqrt (tNormSq x) *
            Real.sqrt (betaSq (ψ (k - f)) y) := by
          rw [Real.sqrt_mul hS0]
  -- the weights: `√W · √(W S) = W √S`
  have hsq : Real.sqrt (w1 k f : ℝ) * Real.sqrt ((w1 k f : ℝ) * splitHS h' y (D1 k f) (ψ k)) =
      (w1 k f : ℝ) * Real.sqrt (splitHS h' y (D1 k f) (ψ k)) := by
    rw [← Real.sqrt_mul hW, show (w1 k f : ℝ) * ((w1 k f : ℝ) * splitHS h' y (D1 k f) (ψ k)) =
      (w1 k f : ℝ) ^ 2 * splitHS h' y (D1 k f) (ψ k) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW]
  rw [hS1]
  calc (w1 k f : ℝ) * |tEval (D1 k f x) y|
      ≤ (w1 k f : ℝ) * (Real.sqrt (splitHS h' y (D1 k f) (ψ k)) * Real.sqrt (tNormSq x) *
          Real.sqrt (betaSq (ψ (k - f)) y)) := mul_le_mul_of_nonneg_left hbound hW
    _ = Real.sqrt (w1 k f : ℝ) * Real.sqrt ((w1 k f : ℝ) * splitHS h' y (D1 k f) (ψ k)) *
          Real.sqrt (betaSq (ψ (k - f)) y) * Real.sqrt (tNormSq x) := by
        rw [hsq]
        ring

end GwExponent.Algebra
