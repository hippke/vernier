-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ShdDefs

/-!
# frame bounds for word means and for reindexed letters

Statements.
* `frame_wordMean`: `FrameBound μ (j * k) K → FrameBound (wordMean μ k) j K`. A word of length `j` over the
  letter type `Fin k → κ` is a word of length `j k` over `κ` (SHARED.md sect. 2, Lemma S_k proof, "concatenation
  identifies (w_1, ..., w_q) with a word of length qk").
* `frame_reindex`: for a bijection `e : κ' ≃ κ`, `FrameBound μ j K → FrameBound (fun θ => μ θ ∘ e) j K`
  (used to split the chirp letters `CIdx m` into two disjoint classes `κ₁ ⊕ κ₂` for Thm CB).

Proof plan (about 120 lines).
* `frame_wordMean`: let `E : (Fin j → Fin k → κ) ≃ (Fin (j * k) → κ)` be
  `(Equiv.curry (Fin j) (Fin k) κ).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl κ))`
  (check the direction of `Equiv.curry`; any bijection with `E W (finProdFinEquiv (s, t)) = W s t` works).
  Key identity: `∏ s, wordMean μ k θ (W s) = ∏ u, μ θ (E W u)`: unfold `wordMean`, `← Fintype.prod_prod_type'`,
  then `Fintype.prod_equiv finProdFinEquiv`. Given `c`, put `c' := c ∘ E.symm`; reindex both sums with
  `Equiv.sum_comp E` (`∑ W, c W * ∏ … = ∑ v, c' v * ∏ u, μ θ (v u)` and `∑ c'^2 = ∑ c^2`). Then `hF c'`.
* `frame_reindex`: `c' v := c (e.symm ∘ v)` on words over `κ`; reindex with
  `Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl _) e)`; `μ θ (e (e.symm (v t))) = μ θ (v t)` by `Equiv.apply_symm_apply`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ] {Θ : Type*} [Fintype Θ]

/-- Reindexing a word of length `j` over `Fin k → κ` as a word of length `j * k` over `κ`. -/
private def wordEquiv (j k : ℕ) : (Fin j → Fin k → κ) ≃ (Fin (j * k) → κ) where
  toFun W u := W (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  invFun V s t := V (finProdFinEquiv (s, t))
  left_inv W := by
    funext s t
    simp
  right_inv V := by
    funext u
    exact congrArg V (finProdFinEquiv.apply_symm_apply u)

theorem prod_wordMean_concat (μ : Θ → κ → ℝ) (θ : Θ) {j k : ℕ} (W : Fin j → Fin k → κ) :
    ∏ s, wordMean μ k θ (W s) = ∏ u : Fin (j * k), μ θ (W (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) := by
  unfold wordMean
  rw [← Fintype.prod_prod_type' (f := fun s t => μ θ (W s t))]
  exact (Equiv.prod_comp finProdFinEquiv.symm (fun p : Fin j × Fin k => μ θ (W p.1 p.2))).symm

theorem frame_wordMean (μ : Θ → κ → ℝ) (j k : ℕ) {K : ℝ} (hF : FrameBound μ (j * k) K) :
    FrameBound (wordMean μ k) j K := by
  unfold FrameBound at hF ⊢
  intro c
  set E := wordEquiv (κ := κ) j k with hEdef
  have hsum : ∀ θ, ∑ W : Fin j → Fin k → κ, c W * ∏ s, wordMean μ k θ (W s)
      = ∑ v : Fin (j * k) → κ, c (E.symm v) * ∏ u, μ θ (v u) := by
    intro θ
    calc ∑ W, c W * ∏ s, wordMean μ k θ (W s)
        = ∑ W, c (E.symm (E W)) * ∏ u, μ θ (E W u) := by
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Equiv.symm_apply_apply, hEdef]
          congr 1
          exact prod_wordMean_concat μ θ W
      _ = ∑ v, c (E.symm v) * ∏ u, μ θ (v u) :=
          Equiv.sum_comp E (fun v => c (E.symm v) * ∏ u, μ θ (v u))
  have hsq : ∑ W : Fin j → Fin k → κ, c W ^ 2 = ∑ v : Fin (j * k) → κ, c (E.symm v) ^ 2 := by
    calc ∑ W, c W ^ 2 = ∑ W, c (E.symm (E W)) ^ 2 := by simp only [Equiv.symm_apply_apply]
      _ = ∑ v, c (E.symm v) ^ 2 := Equiv.sum_comp E (fun v => c (E.symm v) ^ 2)
  have hfun : (fun θ => (∑ W : Fin j → Fin k → κ, c W * ∏ s, wordMean μ k θ (W s)) ^ 2)
      = (fun θ => (∑ v : Fin (j * k) → κ, c (E.symm v) * ∏ u, μ θ (v u)) ^ 2) :=
    funext fun θ => by rw [hsum θ]
  rw [hsq, hfun]
  exact hF (fun v => c (E.symm v))

theorem frame_reindex {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) (μ : Θ → κ → ℝ) {j : ℕ} {K : ℝ}
    (hF : FrameBound μ j K) : FrameBound (fun θ => μ θ ∘ e) j K := by
  unfold FrameBound at hF ⊢
  intro c
  show eθ (fun θ => (∑ w : Fin j → κ', c w * ∏ t, (μ θ ∘ e) (w t)) ^ 2) ≤ K * ∑ w, c w ^ 2
  let E : (Fin j → κ') ≃ (Fin j → κ) := Equiv.arrowCongr (Equiv.refl _) e
  have hE : ∀ (w : Fin j → κ') (t : Fin j), E w t = e (w t) := fun w t => rfl
  have hsum : ∀ θ, ∑ w : Fin j → κ', c w * ∏ t, (μ θ ∘ e) (w t)
      = ∑ v : Fin j → κ, c (E.symm v) * ∏ t, μ θ (v t) := by
    intro θ
    calc ∑ w, c w * ∏ t, (μ θ ∘ e) (w t)
        = ∑ w, c (E.symm (E w)) * ∏ t, μ θ (E w t) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Equiv.symm_apply_apply, hE, Function.comp_apply]
      _ = ∑ v, c (E.symm v) * ∏ t, μ θ (v t) :=
          Equiv.sum_comp E (fun v => c (E.symm v) * ∏ t, μ θ (v t))
  have hsq : ∑ w : Fin j → κ', c w ^ 2 = ∑ v : Fin j → κ, c (E.symm v) ^ 2 := by
    calc ∑ w, c w ^ 2 = ∑ w, c (E.symm (E w)) ^ 2 := by simp only [Equiv.symm_apply_apply]
      _ = ∑ v, c (E.symm v) ^ 2 := Equiv.sum_comp E (fun v => c (E.symm v) ^ 2)
  have hfun : (fun θ => (∑ w : Fin j → κ', c w * ∏ t, (μ θ ∘ e) (w t)) ^ 2)
      = (fun θ => (∑ v : Fin j → κ, c (E.symm v) * ∏ t, μ θ (v t)) ^ 2) :=
    funext fun θ => by rw [hsum θ]
  rw [hsq, hfun]
  exact hF (fun v => c (E.symm v))

end GwExponent.Algebra
