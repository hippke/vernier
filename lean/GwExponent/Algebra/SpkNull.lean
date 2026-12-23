-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkNullVec
import GwExponent.Algebra.SpkKhinFourth
import GwExponent.Algebra.SpkPZ
import GwExponent.Algebra.SpkSigma
import GwExponent.Algebra.SpreadCriteria

/-!
# Lemma 0 (b): under the null, `‖M(z)‖ ≥ σ` with probability at least 1/12 (package `SpkNull`)

For every lift `A` and Boolean complex samples `z_l = sgn x(l,0) + i sgn x(l,1)` (fair independent signs):
  `P₀(‖M(z)‖ ≥ σ) ≥ 1/12`;
consequently every threshold `τ` with `P₀(‖M(z)‖ > τ) < 1/12` satisfies `τ ≥ σ`.

Source: SPIKE.md sect. 1, Lemma 0 (b) and the sentence after it.

Proof plan (`null_outlier`). Write `σ² = sigmaSq A`, `E = expect nullLaw`.
1. Case `specNorm (∑ Aᴴ A) ≤ specNorm (∑ A Aᴴ)` (row side, `le_total`), so `σ² = ‖∑ A Aᴴ‖` (`max_eq_left`).
   `exists_row_witness A`: `v` with `cnsq v ≤ 1`, `σ² ≤ ∑_l |A_lᴴ v|²`.
   `u k := star (phq k.2) • ((A k.1)ᴴ *ᵥ v)`, `Y x := cnsq (∑_k (sgn (x k) : ℂ) • u k)`.
   `csample_row`: `Y x = cnsq (M(z)ᴴ v)`. `khin_mean`, `sum_cnsq_phq_row`: `E Y = D := 2 ∑_l |A_lᴴ v|² ≥ 2 σ²`.
   `khin_fourth`: `E Y² ≤ 3 D²`. `paley_zygmund_half nullLaw` (`prodLaw_nonneg` with `|0| ≤ 1`, `prodLaw_sum_one`;
   `nullLaw = prodLaw 0` by `rfl`), `cnsq_nonneg`: `E 1[D/2 ≤ Y] ≥ 1/12`.
2. Event inclusion: if `D/2 ≤ Y x` then `σ² ≤ Y x = cnsq (M(z)ᴴ v) ≤ ‖M(z)ᴴ‖² cnsq v ≤ ‖M(z)‖²`
   (`cnsq_mulVec_le`, `specNorm_conjTranspose`, `cnsq v ≤ 1`, `sq_nonneg`), hence `√σ² ≤ ‖M(z)‖`
   (`Real.sqrt_le_sqrt`, `Real.sqrt_sq (specNorm_nonneg _)`). `E` is monotone (`nullLaw ≥ 0`), so
   `1/12 ≤ E 1[D/2 ≤ Y] ≤ E 1[√σ² ≤ ‖M(z)‖]`.
3. Column side symmetric: `exists_col_witness`, `u k := phq k.2 • (A k.1 *ᵥ y)`, `csample_col`, `sum_cnsq_phq_col`,
   `Y x = cnsq (M(z) y) ≤ ‖M(z)‖²` directly.
`null_threshold`: by contradiction; if `τ < √σ²` then `1[√σ² ≤ ‖M‖] ≤ 1[τ < ‖M‖]` pointwise, so
`1/12 ≤ E 1[τ < ‖M‖] < 1/12` (`null_outlier`, monotonicity of `E`).
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {L r c : Type*} [Fintype L] [DecidableEq L] [Fintype r] [Fintype c] [DecidableEq r]
  [DecidableEq c]

/-- The null law is a probability law on sign vectors with nonnegative weights. -/
private theorem nullLaw_nonneg' (x : L × Fin 2 → Bool) : 0 ≤ nullLaw x :=
  prodLaw_nonneg (fun _ : L × Fin 2 => (0 : ℝ)) (fun _ => by norm_num) x

/-- Paley-Zygmund at one half for the null law, applied to `Y = ‖∑ ε_k u_k‖²`, plus the event
inclusion: if `t ≤ E Y / 2` and `Y x ≤ N(x)²` with `N ≥ 0`, then `√t ≤ N(x)` on `{E Y / 2 ≤ Y}`. -/
private theorem null_core {n : Type*} [Fintype n] (u : L × Fin 2 → n → ℂ) (t : ℝ)
    (N : (L × Fin 2 → Bool) → ℝ) (hN : ∀ x, 0 ≤ N x) (ht : t ≤ (∑ k, cnsq (u k)) / 2)
    (hb : ∀ x, cnsq (∑ k, (sgn (x k) : ℂ) • u k) ≤ N x ^ 2) :
    1 / 12 ≤ expect nullLaw (fun x => if Real.sqrt t ≤ N x then (1 : ℝ) else 0) := by
  -- the mean and fourth moment of `Y` under the null
  have hmean := khin_mean u
  have hfour := khin_fourth u
  have hPZ : 1 / 12 ≤ expect nullLaw (fun x =>
      if (∑ k, cnsq (u k)) / 2 ≤ cnsq (∑ k, (sgn (x k) : ℂ) • u k) then (1 : ℝ) else 0) := by
    have h := paley_zygmund_half nullLaw nullLaw_nonneg' (prodLaw_sum_one (fun _ : L × Fin 2 => (0 : ℝ)))
      (fun x => cnsq (∑ k, (sgn (x k) : ℂ) • u k)) (fun x => cnsq_nonneg _)
      (by rw [hmean]; exact hfour)
    rw [hmean] at h
    exact h
  -- the event `{E Y / 2 ≤ Y}` is contained in `{√t ≤ N}`
  have hcase : ∀ x, (∑ k, cnsq (u k)) / 2 ≤ cnsq (∑ k, (sgn (x k) : ℂ) • u k) →
      Real.sqrt t ≤ N x := by
    intro x hx
    have h1 : t ≤ N x ^ 2 := le_trans (le_trans ht hx) (hb x)
    calc Real.sqrt t ≤ Real.sqrt (N x ^ 2) := Real.sqrt_le_sqrt h1
      _ = N x := Real.sqrt_sq (hN x)
  have hind : ∀ x, (if (∑ k, cnsq (u k)) / 2 ≤ cnsq (∑ k, (sgn (x k) : ℂ) • u k) then (1 : ℝ) else 0)
      ≤ (if Real.sqrt t ≤ N x then (1 : ℝ) else 0) := by
    intro x
    by_cases h1 : (∑ k, cnsq (u k)) / 2 ≤ cnsq (∑ k, (sgn (x k) : ℂ) • u k)
    · rw [if_pos h1, if_pos (hcase x h1)]
    · rw [if_neg h1]
      split_ifs <;> norm_num
  refine le_trans hPZ ?_
  unfold GwExponent.Streaming.expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hind x) (nullLaw_nonneg' x)

theorem null_outlier (A : L → Matrix r c ℂ) :
    1 / 12 ≤ expect nullLaw (fun x : L × Fin 2 → Bool =>
      if Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (csample x)) then (1 : ℝ) else 0) := by
  have hN : ∀ x : L × Fin 2 → Bool, 0 ≤ specNorm (liftM A (csample x)) :=
    fun x => specNorm_nonneg _
  rcases le_total (specNorm (∑ l, (A l)ᴴ * A l)) (specNorm (∑ l, A l * (A l)ᴴ)) with hle | hle
  · -- row side: `σ² = ‖∑ A Aᴴ‖`, witness `v`
    have hσ : sigmaSq A = specNorm (∑ l, A l * (A l)ᴴ) := by
      unfold sigmaSq; exact max_eq_left hle
    obtain ⟨v, hv1, hv2⟩ := exists_row_witness A
    have ht : sigmaSq A ≤ (∑ k : L × Fin 2, cnsq (star (phq k.2) • ((A k.1)ᴴ *ᵥ v))) / 2 := by
      rw [sum_cnsq_phq_row, hσ]
      linarith
    have hb : ∀ x : L × Fin 2 → Bool,
        cnsq (∑ k : L × Fin 2, (sgn (x k) : ℂ) • (star (phq k.2) • ((A k.1)ᴴ *ᵥ v)))
          ≤ specNorm (liftM A (csample x)) ^ 2 := by
      intro x
      calc cnsq (∑ k : L × Fin 2, (sgn (x k) : ℂ) • (star (phq k.2) • ((A k.1)ᴴ *ᵥ v)))
          = cnsq ((liftM A (csample x))ᴴ *ᵥ v) := by rw [csample_row]
        _ ≤ specNorm ((liftM A (csample x))ᴴ) ^ 2 * cnsq v := cnsq_mulVec_le _ v
        _ ≤ specNorm (liftM A (csample x)) ^ 2 := by
          rw [specNorm_conjTranspose]
          exact mul_le_of_le_one_right (sq_nonneg _) hv1
    exact null_core (fun k : L × Fin 2 => star (phq k.2) • ((A k.1)ᴴ *ᵥ v)) (sigmaSq A)
      (fun x => specNorm (liftM A (csample x))) hN ht hb
  · -- column side: `σ² = ‖∑ Aᴴ A‖`, witness `y`
    have hσ : sigmaSq A = specNorm (∑ l, (A l)ᴴ * A l) := by
      unfold sigmaSq; exact max_eq_right hle
    obtain ⟨y, hy1, hy2⟩ := exists_col_witness A
    have ht : sigmaSq A ≤ (∑ k : L × Fin 2, cnsq (phq k.2 • (A k.1 *ᵥ y))) / 2 := by
      rw [sum_cnsq_phq_col, hσ]
      linarith
    have hb : ∀ x : L × Fin 2 → Bool,
        cnsq (∑ k : L × Fin 2, (sgn (x k) : ℂ) • (phq k.2 • (A k.1 *ᵥ y)))
          ≤ specNorm (liftM A (csample x)) ^ 2 := by
      intro x
      calc cnsq (∑ k : L × Fin 2, (sgn (x k) : ℂ) • (phq k.2 • (A k.1 *ᵥ y)))
          = cnsq (liftM A (csample x) *ᵥ y) := by rw [csample_col]
        _ ≤ specNorm (liftM A (csample x)) ^ 2 * cnsq y := cnsq_mulVec_le _ y
        _ ≤ specNorm (liftM A (csample x)) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hy1
    exact null_core (fun k : L × Fin 2 => phq k.2 • (A k.1 *ᵥ y)) (sigmaSq A)
      (fun x => specNorm (liftM A (csample x))) hN ht hb

theorem null_threshold (A : L → Matrix r c ℂ) {τ : ℝ}
    (h : expect nullLaw (fun x : L × Fin 2 → Bool =>
      if τ < specNorm (liftM A (csample x)) then (1 : ℝ) else 0) < 1 / 12) :
    Real.sqrt (sigmaSq A) ≤ τ := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := null_outlier A
  have hmono : GwExponent.Streaming.expect nullLaw (fun x : L × Fin 2 → Bool =>
        if Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (csample x)) then (1 : ℝ) else 0)
      ≤ GwExponent.Streaming.expect nullLaw (fun x : L × Fin 2 → Bool =>
        if τ < specNorm (liftM A (csample x)) then (1 : ℝ) else 0) := by
    unfold GwExponent.Streaming.expect
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nullLaw_nonneg' x)
    dsimp only
    by_cases h2 : Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (csample x))
    · have h3 : τ < specNorm (liftM A (csample x)) := lt_of_lt_of_le hcon h2
      rw [if_pos h2, if_pos h3]
    · rw [if_neg h2]
      split_ifs <;> norm_num
  linarith

end GwExponent.Algebra
