-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Symmetrisation: the `1/j!` gain for set-multilinear coefficients (package `CutSym`)

If `μ` has a frame bound with constant `K` on words `α → ι`, then on coefficients supported on sections
(`g (w a) = e a` for all `a`, with `e` injective) the constant improves to `K / |α|!`.
Source: LOWER.md Lemma 1.4 last sentence ("spread f̂(S) evenly over the j! orderings") and Lemma 3.1
("E|a_ρ(μ)|² ≤ C_0 h^{2 j1}/(j1! n²)"): for a set-multilinear factor every monomial has exactly one section
word, and its `|α|!` reorderings are distinct words.

Proof plan (`classical` throughout; `p := (Fintype.card α).factorial`, `Fintype.card_perm : card (Perm α) = p`).
1. Given `c` supported on sections, define `c' w := (∑ σ : Equiv.Perm α, c (w ∘ σ)) / p`.
2. Evaluation is unchanged: `tEval c' y = tEval c y`. Expand, swap the sums (`Finset.sum_comm`), and for fixed
   `σ` reindex `w ↦ w ∘ σ` (an `Equiv` of `α → ι`, `Equiv.arrowCongr σ (Equiv.refl ι)` or
   `Equiv.sum_comp`); the product `∏ a, y (w a)` is invariant under `w ↦ w ∘ σ` (`Equiv.prod_comp σ`).
   So each `σ` contributes `tEval c y` and there are `p` of them.
3. Norm: `tNormSq c' = tNormSq c / p`. Key fact: for fixed `w`, at most one `σ` has `w ∘ σ` a section:
   if `g ∘ w ∘ σ = e` and `g ∘ w ∘ τ = e`, then `φ := g ∘ w` satisfies `φ ∘ σ = φ ∘ τ = e`; since `e` is
   injective, `φ` is injective on the range of `σ`, i.e. everywhere, so `σ = τ`. Hence
   `(∑ σ, c (w ∘ σ))² = ∑ σ, c (w ∘ σ)²` (all cross terms vanish: `Finset.sum_mul_sum`, off-diagonal
   products are `0` because one factor is off-section). Then `∑_w ∑_σ c(w∘σ)² = p · tNormSq c` by the same
   reindexing as in step 2.
4. Apply `hK c'` and rewrite: `eθ (tEval c (μ θ))² = eθ (tEval c' (μ θ))² ≤ K · tNormSq c / p`
   (`div_eq_mul_inv`, `mul_comm`; `p > 0` by `Nat.factorial_pos`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

section SymAux

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Reindexing the words of `α → ι` by a permutation of the positions leaves a sum unchanged. -/
private lemma sum_perm_words (σ : Equiv.Perm α) (F : (α → ι) → ℝ) :
    ∑ w : α → ι, F (w ∘ σ) = ∑ w : α → ι, F w :=
  Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl ι)) F

/-- Symmetrisation: the average of `c` over the `|α|!` reorderings of the positions. -/
private noncomputable def symCoef (c : (α → ι) → ℝ) (w : α → ι) : ℝ :=
  (∑ σ : Equiv.Perm α, c (w ∘ σ)) / ((Fintype.card α).factorial : ℝ)

/-- Evaluation is unchanged by symmetrisation: each of the `|α|!` reorderings contributes `tEval c y`. -/
private lemma tEval_symCoef (c : (α → ι) → ℝ) (y : ι → ℝ) :
    tEval (symCoef c) y = tEval c y := by
  have hp : ((Fintype.card α).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ w : α → ι, symCoef c w * ∏ a, y (w a)
      = (∑ σ : Equiv.Perm α, c (w ∘ σ) * ∏ a, y (w a)) / ((Fintype.card α).factorial : ℝ) := by
    intro w
    simp only [symCoef, Finset.sum_mul, div_mul_eq_mul_div]
  have key : ∀ σ : Equiv.Perm α, ∑ w : α → ι, c (w ∘ σ) * ∏ a, y (w a)
      = ∑ w : α → ι, c w * ∏ a, y (w a) := by
    intro σ
    calc ∑ w : α → ι, c (w ∘ σ) * ∏ a, y (w a)
        = ∑ w : α → ι, c (w ∘ σ) * ∏ a, y ((w ∘ σ) a) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          exact (Equiv.prod_comp σ (fun a => y (w a))).symm
      _ = ∑ w : α → ι, (fun v : α → ι => c v * ∏ a, y (v a)) (w ∘ σ) := rfl
      _ = ∑ w : α → ι, c w * ∏ a, y (w a) :=
          sum_perm_words σ (fun v : α → ι => c v * ∏ a, y (v a))
  unfold tEval
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  field_simp

/-- Two permutations that both make a reordered word a section coincide (the labels `e` are injective). -/
private lemma perm_eq_of_sec {β : Type*} {g : ι → β} {e : α → β} (he : Function.Injective e)
    {w : α → ι} {σ τ : Equiv.Perm α} (hσ : IsSecOn g e (w ∘ σ)) (hτ : IsSecOn g e (w ∘ τ)) :
    σ = τ := by
  have hσ' : ∀ b, g (w b) = e (σ.symm b) := fun b => by
    have := hσ (σ.symm b)
    simpa using this
  have hτ' : ∀ b, g (w b) = e (τ.symm b) := fun b => by
    have := hτ (τ.symm b)
    simpa using this
  have hb : ∀ b, σ.symm b = τ.symm b := fun b => he (by rw [← hσ' b, ← hτ' b])
  ext x
  have := hb (σ x)
  simp only [Equiv.symm_apply_apply, Equiv.eq_symm_apply] at this
  exact this.symm

/-- On a coefficient supported on sections, the squared symmetrised values add up without cross terms. -/
private lemma symCoef_sq {β : Type*} {g : ι → β} {e : α → β} (he : Function.Injective e)
    {c : (α → ι) → ℝ} (hc : ∀ v, ¬ IsSecOn g e v → c v = 0) (w : α → ι) :
    (∑ σ : Equiv.Perm α, c (w ∘ σ)) ^ 2 = ∑ σ : Equiv.Perm α, c (w ∘ σ) ^ 2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · intro τ _ hτ
    have hzero : c (w ∘ σ) = 0 ∨ c (w ∘ τ) = 0 := by
      by_contra hh
      obtain ⟨h1, h2⟩ := not_or.mp hh
      have hs : IsSecOn g e (w ∘ σ) := by
        by_contra h'
        exact h1 (hc _ h')
      have ht : IsSecOn g e (w ∘ τ) := by
        by_contra h'
        exact h2 (hc _ h')
      exact hτ (perm_eq_of_sec he hs ht).symm
    rcases hzero with h | h <;> simp [h]
  · intro h
    exact absurd (Finset.mem_univ σ) h

/-- Squared norm: `‖symCoef c‖² = ‖c‖² / |α|!` for coefficients supported on sections. -/
private lemma tNormSq_symCoef {β : Type*} {g : ι → β} {e : α → β} (he : Function.Injective e)
    {c : (α → ι) → ℝ} (hc : ∀ v, ¬ IsSecOn g e v → c v = 0) :
    tNormSq (symCoef c) = tNormSq c / ((Fintype.card α).factorial : ℝ) := by
  have hp : ((Fintype.card α).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum : ∀ σ : Equiv.Perm α, ∑ w : α → ι, c (w ∘ σ) ^ 2 = ∑ w : α → ι, c w ^ 2 :=
    fun σ => sum_perm_words σ (fun v => c v ^ 2)
  unfold tNormSq
  simp_rw [symCoef, div_pow, symCoef_sq he hc]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  field_simp

end SymAux

theorem frameSupp_of_sym {α β : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {K : ℝ}
    (hK : FrameBoundOn μ α K) (g : ι → β) (e : α → β) (he : Function.Injective e) :
    FrameBoundSupp μ α (IsSecOn g e) (K / ((Fintype.card α).factorial : ℝ)) := by
  intro c hc
  have hbound : eθ (fun θ => tEval (symCoef c) (μ θ) ^ 2) ≤ K * tNormSq (symCoef c) := hK (symCoef c)
  simp only [tEval_symCoef] at hbound
  rw [tNormSq_symCoef he hc] at hbound
  calc eθ (fun θ => tEval c (μ θ) ^ 2) ≤ K * (tNormSq c / ((Fintype.card α).factorial : ℝ)) := hbound
    _ = K / ((Fintype.card α).factorial : ℝ) * tNormSq c := by ring

end GwExponent.Algebra
