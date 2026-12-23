-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDefs
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.ESym
import GwExponent.Algebra.ValWalshOrth

/-!
# Frame and pointwise bounds for derivatives `∂_W a` (package `CutSetPoly`)

For `a` homogeneous of degree `d` and `u = d - |W|`: `∂_W a` is homogeneous of degree `u`, so
(1) `E_θ (∂_W a)(μ_θ)² ≤ K/u! · ‖∂_W a‖²` from a frame bound at length `u`, and
(2) `|(∂_W a)(y)| ≤ ‖∂_W a‖ √((∑ y²)^u / u!)` pointwise.
Source: CANCEL.md Lemma X, proof, bullet "(Each term)" (Lemma 1.4 and the pointwise bound of LOWER Lemma 1.5).

Proof plan.
1. Let `g := ofCoef (fun U' => if Disjoint U' W then walsh a (U' ∪ W) else 0)`; `walsh_ofCoef` gives its
   Walsh coefficients. Show `dPart a W y = degPart g u y` and `dNormSq a W = degNormSq g u`: reindex
   `U ↦ U \ W` between `{U ⊇ W}` and `{U' : Disjoint U' W}` (`Finset.sum_nbij'` with inverse
   `U' ↦ U' ∪ W`; `Finset.sdiff_union_of_subset`, `Finset.union_sdiff_cancel_right`); terms with
   `|U| ≠ d` vanish by `Homog`, and `|U \ W| = |U| - |W|` (`Finset.card_sdiff`).
2. (1): `degPart_eq_symWords g u`, `hK (symCoef g u)`, `symCoef_normSq`.
3. (2): `degPart_abs_le g u y`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Reindexing `U ↦ U \ W` between the sets `U ⊇ W` and the sets `S` of size `d - |W|` (`sum_bij_ne_zero`):
a sum over `{U ⊇ W}` equals the sum over `|S| = d - |W|` of `G S`, provided `F U = G (U \ W)`, the nonzero
`F U` sit on sets of size `d`, and the nonzero `G S` sit on sets disjoint from `W`. -/
private lemma cs_sum_reindex (W : Finset ι) (d : ℕ) (F G : Finset ι → ℝ)
    (hFG : ∀ U, W ⊆ U → F U = G (U \ W))
    (hF0 : ∀ U, W ⊆ U → F U ≠ 0 → U.card = d)
    (hG0 : ∀ S, G S ≠ 0 → Disjoint S W) :
    ∑ U ∈ (univ : Finset (Finset ι)).filter (fun U => W ⊆ U), F U
      = ∑ S ∈ (univ : Finset ι).powersetCard (d - W.card), G S := by
  refine Finset.sum_bij_ne_zero (fun U _ _ => U \ W) ?_ ?_ ?_ ?_
  · intro U hU hFU
    have hUW := (Finset.mem_filter.1 hU).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset hUW, hF0 U hUW hFU]
  · intro U1 h1 _ U2 h2 _ heq
    have e1 := Finset.sdiff_union_of_subset (Finset.mem_filter.1 h1).2
    have e2 := Finset.sdiff_union_of_subset (Finset.mem_filter.1 h2).2
    calc U1 = (U1 \ W) ∪ W := e1.symm
      _ = (U2 \ W) ∪ W := by rw [heq]
      _ = U2 := e2
  · intro S hS hGS
    have hdisj := hG0 S hGS
    have hsub : W ⊆ S ∪ W := fun x hx => Finset.mem_union_right _ hx
    have hFU : F (S ∪ W) ≠ 0 := by
      rw [hFG (S ∪ W) hsub, Finset.union_sdiff_cancel_right hdisj]
      exact hGS
    exact ⟨S ∪ W, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩, hFU,
      Finset.union_sdiff_cancel_right hdisj⟩
  · intro U hU _
    exact hFG U (Finset.mem_filter.1 hU).2

/-- Walsh coefficients of the auxiliary cube function `cutAux a W`: `ĝ(S) = â(S ∪ W)` for `S` disjoint
from `W`, and `0` otherwise. -/
private lemma cs_walsh_aux (a : (ι → Bool) → ℝ) (W S : Finset ι) :
    walsh (ofCoef (fun U' => if Disjoint U' W then walsh a (U' ∪ W) else 0)) S
      = if Disjoint S W then walsh a (S ∪ W) else 0 := by
  rw [walsh_ofCoef]

/-- `∂_W a` is the degree-`(d - |W|)` part of the auxiliary cube function `g` of the proof plan. -/
private lemma cs_dPart_eq (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d) (W : Finset ι) (y : ι → ℝ) :
    dPart a W y = degPart (ofCoef (fun U' => if Disjoint U' W then walsh a (U' ∪ W) else 0)) (d - W.card) y := by
  unfold dPart degPart
  refine cs_sum_reindex W d _ _ ?_ ?_ ?_
  · intro U hU
    simp [cs_walsh_aux, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hU]
  · intro U _ hF
    exact ha U (left_ne_zero_of_mul hF)
  · intro S hS
    by_contra hn
    apply hS
    simp [cs_walsh_aux, hn]

/-- `dNormSq a W = ‖∂_W a‖²` equals the squared norm of the degree-`(d - |W|)` part of the auxiliary `g`. -/
private lemma cs_dNormSq_eq (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d) (W : Finset ι) :
    dNormSq a W = degNormSq (ofCoef (fun U' => if Disjoint U' W then walsh a (U' ∪ W) else 0)) (d - W.card) := by
  unfold dNormSq degNormSq
  refine cs_sum_reindex W d _ _ ?_ ?_ ?_
  · intro U hU
    simp [cs_walsh_aux, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hU]
  · intro U _ hF
    apply ha U
    intro h0
    apply hF
    rw [h0]
    norm_num
  · intro S hS
    by_contra hn
    apply hS
    simp [cs_walsh_aux, hn]

theorem dPart_sq_frame (μ : Θ → ι → ℝ) (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d) (W : Finset ι)
    {K : ℝ} (hK : FrameBound μ (d - W.card) K) :
    eθ (fun θ => dPart a W (μ θ) ^ 2) ≤ K / ((d - W.card).factorial : ℝ) * dNormSq a W := by
  set g := ofCoef (fun U' => if Disjoint U' W then walsh a (U' ∪ W) else 0) with hg
  have hfun : (fun θ => dPart a W (μ θ) ^ 2)
      = fun θ => (∑ w : Fin (d - W.card) → ι, symCoef g (d - W.card) w * ∏ t, μ θ (w t)) ^ 2 := by
    funext θ
    rw [cs_dPart_eq a ha W (μ θ), degPart_eq_symWords]
  rw [hfun, cs_dNormSq_eq a ha W, ← hg]
  refine le_trans (hK (symCoef g (d - W.card))) ?_
  rw [symCoef_normSq]
  exact le_of_eq (by ring)

theorem dPart_abs_le (a : (ι → Bool) → ℝ) {d : ℕ} (ha : Homog a d) (W : Finset ι) (y : ι → ℝ) :
    |dPart a W y| ≤
      Real.sqrt (dNormSq a W) *
        Real.sqrt ((∑ i, y i ^ 2) ^ (d - W.card) / ((d - W.card).factorial : ℝ)) := by
  rw [cs_dPart_eq a ha W y, cs_dNormSq_eq a ha W]
  exact degPart_abs_le _ (d - W.card) y

end GwExponent.Algebra
