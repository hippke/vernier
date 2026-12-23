-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Section projection, linearity of the response (package `CutProj`)

`secProj χ` (keep the coefficients on sections) is linear, idempotent on set-multilinear tensors, does not
increase `‖·‖`, and preserves flattening rank on every cut. `resp μ` is subadditive.
Used to pass from an arbitrary decomposition `T = ∑ₖ Tₖ` of a set-multilinear `T` to a set-multilinear one
(CANCEL.md works in `⊗_c ℝ^{q_c}`, i.e. with set-multilinear terms only; with `secProj` the two infima agree).

Proof plan.
1. `setML_secProj`, `secProj_of_setML`: unfold, `if_neg`/`if_pos`; `funext`.
2. `secProj_sum`: `funext w`, `Finset.sum_apply`, `split_ifs`, `Finset.sum_const_zero`.
3. `tNormSq_secProj_le`, `tNorm_secProj_le`: termwise `(if p then x else 0)² ≤ x²`; `Real.sqrt_le_sqrt`.
4. `cutRank_secProj`: `IsSection χ w ↔ (∀ c ∈ A, χ (w c) = c) ∧ (∀ c ∈ Aᶜ, χ (w c) = c)`
   (`Finset.mem_compl`, `em`). Multiply `u r` by the indicator of the first condition (depends only on rows in
   `A`) and `v r` by the second (rows in `Aᶜ`); `ite_mul`, `Finset.mul_sum`.
5. `tEval_sum`: `Finset.sum_apply`, `Finset.sum_mul`, `Finset.sum_comm`. `resp_sum_le`: `abs_sum_le_sum_abs`
   pointwise, then `eθ` is monotone and additive (unfold `eθ`, `Finset.sum_comm`, `Finset.sum_div`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A section condition on a row set `B` is the same for words that agree on `B`. -/
private lemma cutProj_secCond_iff {B : Finset κ} {χ : ι → κ} {w w' : κ → ι} (hww : ∀ c ∈ B, w c = w' c) :
    (∀ c ∈ B, χ (w c) = c) ↔ (∀ c ∈ B, χ (w' c) = c) := by
  constructor
  · intro h c hc
    rw [← hww c hc]
    exact h c hc
  · intro h c hc
    rw [hww c hc]
    exact h c hc

/-- Multiplying a function that depends only on the rows in `B` by the indicator of a section condition on
the rows in `B` keeps it dependent only on the rows in `B`. -/
private lemma cutProj_rowsDep_ite (B : Finset κ) (χ : ι → κ) (g : (κ → ι) → ℝ) (hg : RowsDep B g) :
    RowsDep B (fun w => if ∀ c ∈ B, χ (w c) = c then g w else 0) := by
  intro w w' hww
  by_cases h : ∀ c ∈ B, χ (w c) = c
  · have h' : ∀ c ∈ B, χ (w' c) = c := (cutProj_secCond_iff hww).1 h
    simp only [if_pos h, if_pos h', hg w w' hww]
  · have h' : ¬ ∀ c ∈ B, χ (w' c) = c := fun h' => h ((cutProj_secCond_iff hww).2 h')
    simp only [if_neg h, if_neg h']

/-- A word is a section iff it is a section on `A` and on `Aᶜ`. -/
private lemma cutProj_isSection_iff (A : Finset κ) (χ : ι → κ) (w : κ → ι) :
    IsSection χ w ↔ (∀ c ∈ A, χ (w c) = c) ∧ (∀ c ∈ Aᶜ, χ (w c) = c) := by
  constructor
  · intro h
    exact ⟨fun c _ => h c, fun c _ => h c⟩
  · rintro ⟨h1, h2⟩ c
    by_cases hc : c ∈ A
    · exact h1 c hc
    · exact h2 c (Finset.mem_compl.mpr hc)

/-- Monotonicity of the uniform average `eθ`. -/
private lemma cutProj_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  gcongr with θ
  exact h θ

/-- Additivity of the uniform average `eθ` over a finite sum. -/
private lemma cutProj_eθ_sum {K : ℕ} (f : Fin K → Θ → ℝ) :
    eθ (fun θ => ∑ k, f k θ) = ∑ k, eθ (f k) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

theorem setML_secProj (χ : ι → κ) (T : (κ → ι) → ℝ) : SetML χ (secProj χ T) := by
  intro w hw
  unfold secProj
  rw [if_neg hw]

theorem secProj_of_setML {χ : ι → κ} {T : (κ → ι) → ℝ} (hT : SetML χ T) : secProj χ T = T := by
  funext w
  by_cases h : IsSection χ w
  · unfold secProj
    rw [if_pos h]
  · unfold secProj
    rw [if_neg h, hT w h]

theorem secProj_sum (χ : ι → κ) {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ) :
    secProj χ (∑ k, Ts k) = ∑ k, secProj χ (Ts k) := by
  funext w
  rw [Finset.sum_apply]
  unfold secProj
  by_cases h : IsSection χ w
  · simp only [if_pos h, Finset.sum_apply]
  · simp only [if_neg h, Finset.sum_const_zero]

theorem tNorm_secProj_le (χ : ι → κ) (T : (κ → ι) → ℝ) : tNorm (secProj χ T) ≤ tNorm T := by
  unfold tNorm tNormSq
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro w _
  unfold secProj
  split_ifs
  · exact le_refl _
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

theorem cutRank_secProj {A : Finset κ} {R : ℕ} {T : (κ → ι) → ℝ} (hR : CutRankLE A R T) (χ : ι → κ) :
    CutRankLE A R (secProj χ T) := by
  obtain ⟨u, v, hu, hv, hT⟩ := hR
  refine ⟨fun r w => if ∀ c ∈ A, χ (w c) = c then u r w else 0,
    fun r w => if ∀ c ∈ Aᶜ, χ (w c) = c then v r w else 0, ?_, ?_, ?_⟩
  · intro r
    exact cutProj_rowsDep_ite A χ (u r) (hu r)
  · intro r
    exact cutProj_rowsDep_ite Aᶜ χ (v r) (hv r)
  · intro w
    unfold secProj
    by_cases hA : ∀ c ∈ A, χ (w c) = c
    · by_cases hB : ∀ c ∈ Aᶜ, χ (w c) = c
      · rw [if_pos ((cutProj_isSection_iff A χ w).2 ⟨hA, hB⟩), hT w]
        simp only [if_pos hA, if_pos hB]
      · rw [if_neg (fun h => hB ((cutProj_isSection_iff A χ w).1 h).2)]
        simp only [if_neg hB, mul_zero, Finset.sum_const_zero]
    · rw [if_neg (fun h => hA ((cutProj_isSection_iff A χ w).1 h).1)]
      simp only [if_neg hA, zero_mul, Finset.sum_const_zero]

theorem tEval_sum {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ) (y : ι → ℝ) :
    tEval (∑ k, Ts k) y = ∑ k, tEval (Ts k) y := by
  unfold tEval
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem resp_sum_le (μ : Θ → ι → ℝ) {K : ℕ} (Ts : Fin K → (κ → ι) → ℝ) :
    resp μ (∑ k, Ts k) ≤ ∑ k, resp μ (Ts k) := by
  unfold resp
  calc eθ (fun θ => |tEval (∑ k, Ts k) (μ θ)|)
      ≤ eθ (fun θ => ∑ k, |tEval (Ts k) (μ θ)|) := by
        apply cutProj_eθ_mono
        intro θ
        rw [tEval_sum]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, eθ (fun θ => |tEval (Ts k) (μ θ)|) :=
        cutProj_eθ_sum (fun k θ => |tEval (Ts k) (μ θ)|)

end GwExponent.Algebra
