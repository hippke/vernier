-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeStep1
import GwExponent.Algebra.TreeStep2
import GwExponent.Algebra.TreeMultinom

/-!
# Lemma 4.3 in size form: the split recursion (package `TreeStep`)

For `k_L ≤ k ≤ j_hi`, if every case-1 charge satisfies `w1 · splitHS1 ≤ τ hh^{2f}` (the label is outside the
Markov sets), then with `Φ_k = phiK ψ y k = ‖P_{V_k} y^{⊗k}‖/√(k!)`:
`Φ_k ≤ ∑_{f ∈ [b,b+6]} (√τ hh^f/√f!) Φ_{k-f} + ∑_{f<b} ∑_{k1} (N_s hh^f/√f!) Φ_{k1} Φ_{k-f-k1}`.
The polarisation factor `1/√(k!)` telescopes against `√ω` (TREE: "every block keeps only its own `1/√(f!)`").

Proof plan. `beta_le_of_resp` (for `ψ k`) with `M = √(k!) · RHS` (nonnegative: `phiK ≥ 0`). For `x ∈ span ψ k`:
the identity of `hS` (`x ∈ span G k` by `inSpanG_trans`) and the triangle inequality (`abs_add`,
`Finset.abs_sum_le_sum_abs`, `abs_mul`, weights `≥ 0`) bound `|tEval x y|` by the weighted sums; `step_case1`
with `√(w1 HS) ≤ √τ hh^f` (`Real.sqrt_le_sqrt`, `Real.sqrt_mul'`, `Real.sqrt_sq`), `step_case2`; then `sqrt_w1_eq`,
`sqrt_w2_eq` (`f ≤ k` from `b + 6 < kLeaf b`; `f + k1 ≤ k` from `k1 ≤ k - f - 8`), unfold `phiK` and rearrange
(`Finset.mul_sum`, `div_mul_div_comm`, `field_simp`); finally divide by `√(k!) > 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem split_step {s b jhi k : ℕ} {G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} {Ns : ℝ}
    {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) (hk : kLeaf b ≤ k) (hkj : k ≤ jhi)
    {ψ : (k : ℕ) → Fin s → (Fin k → ι) → ℝ} (hψ : ∀ k, IsONZ (ψ k))
    (hGψ : ∀ k g, InSpanG (ψ k) (G k g)) (hψG : ∀ k a, InSpanG (G k) (ψ k a))
    {y : ι → ℝ} {hh τ : ℝ} (hhh : 0 ≤ hh) (hy : ∑ i, y i ^ 2 ≤ hh ^ 2) (hτ : 0 ≤ τ) (hNs : 0 ≤ Ns)
    (hY : ∀ f ∈ Icc b (b + 6), (w1 k f : ℝ) * splitHS1 k f y (D1 k f) (ψ k) ≤ τ * hh ^ (2 * f)) :
    phiK ψ y k ≤
      ∑ f ∈ Icc b (b + 6), Real.sqrt τ * hh ^ f / Real.sqrt (f.factorial : ℝ) * phiK ψ y (k - f) +
      ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
        Ns * hh ^ f / Real.sqrt (f.factorial : ℝ) * (phiK ψ y k1 * phiK ψ y (k - f - k1)) := by
  set A : ℝ := ∑ f ∈ Icc b (b + 6), Real.sqrt τ * hh ^ f / Real.sqrt (f.factorial : ℝ) * phiK ψ y (k - f)
    with hA
  set B : ℝ := ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
      Ns * hh ^ f / Real.sqrt (f.factorial : ℝ) * (phiK ψ y k1 * phiK ψ y (k - f - k1)) with hB
  have hphi : ∀ j, 0 ≤ phiK ψ y j := fun j => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hA0 : 0 ≤ A := by
    refine Finset.sum_nonneg fun f _ => mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (pow_nonneg hhh _)) (Real.sqrt_nonneg _)) (hphi _)
  have hB0 : 0 ≤ B := by
    refine Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun k1 _ =>
      mul_nonneg (div_nonneg (mul_nonneg hNs (pow_nonneg hhh _)) (Real.sqrt_nonneg _))
        (mul_nonneg (hphi _) (hphi _))
  have hR0 : 0 ≤ A + B := add_nonneg hA0 hB0
  have hkpos : 0 < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hM : 0 ≤ Real.sqrt (k.factorial : ℝ) * (A + B) := mul_nonneg (Real.sqrt_nonneg _) hR0
  -- key bound on the span: `|⟨x, y^{⊗k}⟩| ≤ √(k!) (A + B) ‖x‖`
  have key : ∀ x, InSpanG (ψ k) x →
      |tEval x y| ≤ Real.sqrt (k.factorial : ℝ) * (A + B) * Real.sqrt (tNormSq x) := by
    intro x hx
    have hxG : InSpanG (G k) x := inSpanG_trans (fun a => hψG k a) hx
    obtain ⟨hEq, hD1, hD2⟩ := hS k hk hkj x hxG
    have hsn : 0 ≤ Real.sqrt (tNormSq x) := Real.sqrt_nonneg _
    -- case-1 terms: `|w1 ⟨D1 x, y^{⊗k}⟩| ≤ √(k!) √‖x‖ · (√τ hh^f/√f!) Φ_{k-f}`
    have hT1 : ∀ f ∈ Icc b (b + 6), |(w1 k f : ℝ) * tEval (D1 k f x) y| ≤
        Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
          (Real.sqrt τ * hh ^ f / Real.sqrt (f.factorial : ℝ) * phiK ψ y (k - f)) := by
      intro f hf
      have hfb := Finset.mem_Icc.mp hf
      have hfk : f ≤ k := by
        unfold kLeaf at hk
        omega
      have hstep := step_case1 hS hk hkj hψ hGψ hψG hf y hx
      have hsq : Real.sqrt ((w1 k f : ℝ) * splitHS1 k f y (D1 k f) (ψ k)) ≤ Real.sqrt τ * hh ^ f := by
        refine (Real.sqrt_le_sqrt (hY f hf)).trans (le_of_eq ?_)
        rw [Real.sqrt_mul hτ, show hh ^ (2 * f) = (hh ^ f) ^ 2 by ring,
          Real.sqrt_sq (pow_nonneg hhh f)]
      have hf0 : Real.sqrt (f.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos f))).ne'
      have hfk0 : Real.sqrt ((k - f).factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (w1 k f : ℝ) * |tEval (D1 k f x) y|
          ≤ Real.sqrt (w1 k f : ℝ) * Real.sqrt ((w1 k f : ℝ) * splitHS1 k f y (D1 k f) (ψ k)) *
              Real.sqrt (betaSq (ψ (k - f)) y) * Real.sqrt (tNormSq x) := hstep
        _ ≤ Real.sqrt (w1 k f : ℝ) * (Real.sqrt τ * hh ^ f) *
              Real.sqrt (betaSq (ψ (k - f)) y) * Real.sqrt (tNormSq x) := by
          gcongr
        _ = Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
              (Real.sqrt τ * hh ^ f / Real.sqrt (f.factorial : ℝ) * phiK ψ y (k - f)) := by
          rw [sqrt_w1_eq hfk]
          unfold phiK
          field_simp
    -- case-2 terms: `|w2 ⟨D2 x, y^{⊗k}⟩| ≤ √(k!) √‖x‖ · (N_s hh^f/√f!) Φ_{k1} Φ_{k-f-k1}`
    have hT2 : ∀ f ∈ range b, ∀ k1 ∈ Icc 8 (k - f - 8),
        |(w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y| ≤
          Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
            (Ns * hh ^ f / Real.sqrt (f.factorial : ℝ) *
              (phiK ψ y k1 * phiK ψ y (k - f - k1))) := by
      intro f hf k1 hk1
      have hk1b := Finset.mem_Icc.mp hk1
      have hfk : f + k1 ≤ k := by omega
      have hstep := step_case2 hS hk hkj hψ hGψ hψG hf hk1 hhh hy hNs hx
      have hf0 : Real.sqrt (f.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos f))).ne'
      have hk10 : Real.sqrt (k1.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
      have hkf0 : Real.sqrt ((k - f - k1).factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (w2 k f k1 : ℝ) * |tEval (D2 k f k1 x) y|
          ≤ Real.sqrt (w2 k f k1 : ℝ) * Ns * hh ^ f * Real.sqrt (betaSq (ψ k1) y) *
              Real.sqrt (betaSq (ψ (k - f - k1)) y) * Real.sqrt (tNormSq x) := hstep
        _ = Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
              (Ns * hh ^ f / Real.sqrt (f.factorial : ℝ) *
                (phiK ψ y k1 * phiK ψ y (k - f - k1))) := by
          rw [sqrt_w2_eq hfk]
          unfold phiK
          field_simp
    -- sum up: `tEval x y = ∑ w1 ⟨D1 x,·⟩ + ∑∑ w2 ⟨D2 x,·⟩`
    have hsum : |∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * tEval (D1 k f x) y +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y| ≤
        ∑ f ∈ Icc b (b + 6), |(w1 k f : ℝ) * tEval (D1 k f x) y| +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), |(w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y| := by
      refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun f _ => Finset.abs_sum_le_sum_abs _ _)
    rw [hEq y]
    calc |∑ f ∈ Icc b (b + 6), (w1 k f : ℝ) * tEval (D1 k f x) y +
          ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), (w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y|
        ≤ ∑ f ∈ Icc b (b + 6), |(w1 k f : ℝ) * tEval (D1 k f x) y| +
          ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), |(w2 k f k1 : ℝ) * tEval (D2 k f k1 x) y| := hsum
      _ ≤ ∑ f ∈ Icc b (b + 6), Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
            (Real.sqrt τ * hh ^ f / Real.sqrt (f.factorial : ℝ) * phiK ψ y (k - f)) +
          ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Real.sqrt (k.factorial : ℝ) * Real.sqrt (tNormSq x) *
            (Ns * hh ^ f / Real.sqrt (f.factorial : ℝ) *
              (phiK ψ y k1 * phiK ψ y (k - f - k1))) :=
        add_le_add (Finset.sum_le_sum fun f hf => hT1 f hf)
          (Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun k1 hk1 => hT2 f hf k1 hk1)
      _ = Real.sqrt (k.factorial : ℝ) * (A + B) * Real.sqrt (tNormSq x) := by
          rw [hA, hB]
          simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun f _ => by ring
          · exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k1 _ => by ring
  -- Lemma 4.3 for the frame: `√β_k ≤ √(k!) (A + B)`, then divide by `√(k!)`
  have hβ : Real.sqrt (betaSq (ψ k) y) ≤ Real.sqrt (k.factorial : ℝ) * (A + B) :=
    beta_le_of_resp (hψ k) hM key
  unfold phiK
  rw [div_le_iff₀ hkpos]
  calc Real.sqrt (betaSq (ψ k) y) ≤ Real.sqrt (k.factorial : ℝ) * (A + B) := hβ
    _ = (A + B) * Real.sqrt (k.factorial : ℝ) := mul_comm _ _

end GwExponent.Algebra
