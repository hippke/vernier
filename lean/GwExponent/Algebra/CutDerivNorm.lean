-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs

/-!
# Norm identity for derivatives and the `(T, V)` reindexing (package `CutDerivNorm`)

(1) For `a` homogeneous of degree `d`: `∑_{|W| = w} ‖∂_W a‖² = C(d, w) ‖a‖²` (`‖a‖² = degNormSq a d`).
(2) `∑_{|T| = t} ∑_{V ⊆ Tᶜ, |V| = v} F(T ∪ V) = C(t+v, t) ∑_{|W| = t+v} F(W)`.
Source: CANCEL.md Lemma X, proof, bullet "(Norms)".

Proof plan.
1. `sum_dNormSq`: unfold, swap sums: `∑_U â(U)² · #{W ⊆ U : |W| = w}`
   (`Finset.sum_comm'`/`Finset.sum_filter`), `Finset.card_powersetCard` gives `C(|U|, w)`, and `|U| = d`
   whenever `â(U) ≠ 0` (`Homog`); terms with `|U| ≠ d` vanish. Compare with `degNormSq a d`
   (sum over `powersetCard d`; `Finset.sum_subset` for the extra zero terms).
2. `sum_TV`: the map `(T, V) ↦ (T ∪ V, T)` is a bijection from disjoint pairs with `|T| = t`, `|V| = v` onto
   pairs `(W, T)` with `|W| = t+v`, `T ⊆ W`, `|T| = t` (inverse `(W, T) ↦ (T, W \ T)`); use
   `Finset.sum_sigma'` and `Finset.sum_bij'`, then `Finset.card_powersetCard` for the inner count
   (`Finset.sum_const`, `nsmul_eq_mul`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_dNormSq (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d) (w : ℕ) :
    ∑ W ∈ (univ : Finset ι).powersetCard w, dNormSq a W = (d.choose w : ℝ) * degNormSq a d := by
  classical
  have hfil : ∀ U : Finset ι, (univ.powersetCard w).filter (fun W => W ⊆ U) = U.powersetCard w := by
    intro U; ext W; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
  have h1 : ∑ W ∈ (univ : Finset ι).powersetCard w, dNormSq a W
      = ∑ U : Finset ι, walsh a U ^ 2 * ((U.card).choose w : ℝ) := by
    unfold dNormSq
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun U _ => ?_
    have hc : ∀ W : Finset ι, (if W ⊆ U then walsh a U ^ 2 else 0)
        = (if W ⊆ U then (1 : ℝ) else 0) * walsh a U ^ 2 := fun W => by split_ifs <;> simp
    simp only [hc, ← sum_mul, sum_boole, hfil, card_powersetCard]
    ring
  have h2 : ∑ U : Finset ι, walsh a U ^ 2 * ((U.card).choose w : ℝ)
      = (d.choose w : ℝ) * ∑ U : Finset ι, walsh a U ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases h : walsh a U = 0
    · simp [h]
    · rw [ha U h]; ring
  have h3 : ∑ U : Finset ι, walsh a U ^ 2 = degNormSq a d := by
    unfold degNormSq
    refine (sum_subset (subset_univ _) fun x _ hx => ?_).symm
    have : walsh a x = 0 := by
      by_contra h
      exact hx (mem_powersetCard.2 ⟨subset_univ _, ha x h⟩)
    simp [this]
  rw [h1, h2, h3]

theorem sum_TV (F : Finset ι → ℝ) (t v : ℕ) :
    ∑ T ∈ (univ : Finset ι).powersetCard t, ∑ V ∈ (univ \ T).powersetCard v, F (T ∪ V) =
      ((t + v).choose t : ℝ) * ∑ W ∈ (univ : Finset ι).powersetCard (t + v), F W := by
  classical
  have hR : ((t + v).choose t : ℝ) * ∑ W ∈ (univ : Finset ι).powersetCard (t + v), F W
      = ∑ W ∈ (univ : Finset ι).powersetCard (t + v), ∑ T ∈ W.powersetCard t, F W := by
    rw [mul_sum]
    refine sum_congr rfl fun W hW => ?_
    rw [sum_const, card_powersetCard, (mem_powersetCard.1 hW).2, nsmul_eq_mul]
  rw [hR, sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 \ y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, V⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    obtain ⟨⟨_, hT⟩, hV, hVc⟩ := hx
    have hd : Disjoint T V :=
      disjoint_left.2 fun x hxT hxV => (mem_sdiff.1 (hV hxV)).2 hxT
    refine ⟨⟨subset_univ _, ?_⟩, subset_union_left, hT⟩
    rw [card_union_of_disjoint hd, hT, hVc]
  · rintro ⟨W, T⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    obtain ⟨⟨_, hW⟩, hTW, hT⟩ := hx
    refine ⟨⟨subset_univ _, hT⟩, sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩
    rw [card_sdiff_of_subset hTW, hW, hT]
    omega
  · rintro ⟨T, V⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    obtain ⟨_, hV, _⟩ := hx
    have hd : Disjoint T V :=
      disjoint_left.2 fun x hxT hxV => (mem_sdiff.1 (hV hxV)).2 hxT
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨W, T⟩ hx
    simp only [mem_sigma, mem_powersetCard] at hx ⊢
    obtain ⟨_, hTW, _⟩ := hx
    simp only [union_sdiff_of_subset hTW]
  · intro x _
    rfl

end GwExponent.Algebra
