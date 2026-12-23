-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs

/-!
# Coefficient-tensor model: `‖P_V m_θ‖²` is the best output of `V` over unit tensors

Source: LEVELSET.md Def 1.1, in the coefficient model of LOWER sect. 1 (brief item 1: "the norm of the
projection of the label's moment tensor onto V, or the supremum of the response over unit elements").

Statements (`e : Fin R → (α → ι) → ℝ` orthonormal for `∑_w`, `V = span (range e)`, `m_θ(w) = ∏ μ_θ(w a)`):
* `lev_tAlphaSq_nonneg`.
* `lev_tEval_sq_le_tAlphaSq`: `a ∈ V`, `‖a‖² ≤ 1` ⇒ `⟨a, m_θ⟩² ≤ ∑_k ⟨e_k, m_θ⟩²`.
* `lev_tAlphaSq_isGreatest`: `tAlphaSq μ e θ` is the greatest element of
  `{⟨a, m_θ⟩² | a ∈ V, ‖a‖² ≤ 1}`.

Plan. `tEval` is linear in the tensor (`Finset.sum_add_distrib`, `Finset.mul_sum`); `a ∈ V` gives
`a = ∑_k c_k e_k` (`Submodule.mem_span_range_iff_exists_fun`, `Finset.sum_apply`); orthonormality gives
`tNormSq a = ∑ c_k²` (expand, `Finset.sum_comm`, `Finset.sum_ite_eq`); Cauchy-Schwarz
(`Finset.sum_mul_sq_le_sq_mul_sq`). Attainment: `c_k = ⟨e_k, m_θ⟩ / √(tAlphaSq)` (or `a = 0` if it is `0`).
Same structure as `LevAlpha`, with `tEval`, `tNormSq` in place of `shift`, `E₀`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Linearity of the coefficient evaluation: `⟨∑_k c_k e_k, m⟩ = ∑_k c_k ⟨e_k, m⟩`. -/
private lemma tEval_sum_smul' {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    (e : Fin R → (α → ι) → ℝ) (c : Fin R → ℝ) (y : ι → ℝ) :
    tEval (∑ k, c k • e k) y = ∑ k, c k * tEval (e k) y := by
  unfold tEval
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring

/-- Null-free norm of a combination of an orthonormal family: `‖∑_k c_k e_k‖² = ∑_k c_k²`. -/
private lemma tNormSq_sum_smul' {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    {e : Fin R → (α → ι) → ℝ} (he : TOrthonormal e) (c : Fin R → ℝ) :
    tNormSq (∑ k, c k • e k) = ∑ k, c k ^ 2 := by
  have he' : ∀ k l, ∑ a, e k a * e l a = if k = l then 1 else 0 := he
  unfold tNormSq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : ∀ w : α → ι, (∑ k, c k * e k w) ^ 2 = ∑ k, ∑ l, (c k * c l) * (e k w * e l w) := by
    intro w
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ w, ∑ l, (c k * c l) * (e k w * e l w) = c k ^ 2 := by
    intro k
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, he']
    simp [sq]
  exact Finset.sum_congr rfl fun k _ => h2 k

theorem lev_tAlphaSq_nonneg {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {R : ℕ}
    (e : Fin R → (α → ι) → ℝ) (θ : Θ) : 0 ≤ tAlphaSq μ e θ := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lev_tEval_sq_le_tAlphaSq {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {R : ℕ}
    {e : Fin R → (α → ι) → ℝ} (he : TOrthonormal e) {a : (α → ι) → ℝ}
    (ha : a ∈ Submodule.span ℝ (Set.range e)) (h1 : tNormSq a ≤ 1) (θ : Θ) :
    tEval a (μ θ) ^ 2 ≤ tAlphaSq μ e θ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ha
  rw [tNormSq_sum_smul' he c] at h1
  rw [tEval_sum_smul']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun k => tEval (e k) (μ θ))
  have hS : 0 ≤ ∑ k, tEval (e k) (μ θ) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  unfold tAlphaSq
  exact hcs.trans (mul_le_of_le_one_left hS h1)

theorem lev_tAlphaSq_isGreatest {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {R : ℕ}
    {e : Fin R → (α → ι) → ℝ} (he : TOrthonormal e) (θ : Θ) :
    IsGreatest {x : ℝ | ∃ a ∈ Submodule.span ℝ (Set.range e), tNormSq a ≤ 1 ∧ x = tEval a (μ θ) ^ 2}
      (tAlphaSq μ e θ) := by
  refine ⟨?_, ?_⟩
  · -- membership: the normalised combination `a = ∑_k (d_k / √S) e_k`
    have hS0 : 0 ≤ tAlphaSq μ e θ := lev_tAlphaSq_nonneg μ e θ
    have hsum : ∑ k, tEval (e k) (μ θ) ^ 2 = tAlphaSq μ e θ := rfl
    rcases hS0.eq_or_lt with h0 | hpos
    · refine ⟨0, Submodule.zero_mem _, ?_, ?_⟩
      · unfold tNormSq; simp
      · simp only [tEval, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        -- tEval 0 y = 0 gives x = 0
        rw [← h0]; simp
    · set s := Real.sqrt (tAlphaSq μ e θ) with hs_def
      have hs : 0 < s := Real.sqrt_pos.mpr hpos
      have hss : s ^ 2 = tAlphaSq μ e θ := Real.sq_sqrt hS0
      refine ⟨∑ k, (tEval (e k) (μ θ) / s) • e k, ?_, ?_, ?_⟩
      · exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
      · rw [tNormSq_sum_smul' he]
        have : ∑ k, (tEval (e k) (μ θ) / s) ^ 2 = (∑ k, tEval (e k) (μ θ) ^ 2) / s ^ 2 := by
          simp only [div_pow, Finset.sum_div]
        rw [this, hss, hsum, div_self hpos.ne']
      · rw [tEval_sum_smul']
        have h2 : ∑ k, tEval (e k) (μ θ) / s * tEval (e k) (μ θ) = s := by
          have : ∑ k, tEval (e k) (μ θ) / s * tEval (e k) (μ θ)
              = (∑ k, tEval (e k) (μ θ) ^ 2) / s := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [this, hsum, ← hss]
          field_simp
        rw [h2, hss]
  · -- upper bound: every admissible value is at most `tAlphaSq` by the previous lemma
    rintro x ⟨a, ha, h1, rfl⟩
    exact lev_tEval_sq_le_tAlphaSq μ he ha h1 θ

end GwExponent.Algebra
