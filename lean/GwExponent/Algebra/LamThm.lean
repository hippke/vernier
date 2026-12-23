-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LamGreedy
import GwExponent.Algebra.LamOrient
import GwExponent.Algebra.CutNu

/-!
# QCANCEL Thm L: laminar cut decompositions (package `LamThm`, part Lam)

Statements. Let `T = ∑_k Ts k` be a cut decomposition (`IsCutDecomp R T Ts A`, any norms) on pairwise non-crossing cuts.
* `lam_decomp`: there is a cut decomposition `Ts'` **on the same cuts and rank** with `∑_k ‖Ts' k‖² = ‖T‖²`;
* `lam_decomp_norm`: hence one with `∑_k ‖Ts' k‖ ≤ √K ‖T‖`;
* `lam_nuR_le`: `ν_R(T) ≤ √K ‖T‖`;
* `card_le_of_injective_cuts`: distinct cuts (`A` injective) number at most `2^{|κ|}`.
QCANCEL states `√(L K)` with the nesting depth `L ≤ j/3 + 1`; the same construction gives `√K` (see LamDefs).

Proof plan.
* `lam_decomp`: case `isEmpty_or_nonempty κ`.
  - Nonempty: pick `c₀`; `exists_nestOrdered c₀ A hnc` gives `σ`; sides `X i := orient c₀ (A (σ i))`. Terms `Ts (σ i)` have
    `CutRankLE (X i) R` (`orient_eq` + `cutRankLE_compl`). `lam_greedy X hnest (Ts ∘ σ) _` gives `Ts''`. Put
    `Ts' k := Ts'' (σ.symm k)`. Sums: `Equiv.sum_comp σ` (twice) and `hdec.1`; ranks on `A k`: from `X (σ.symm k)`
    `= orient c₀ (A k)` (`Equiv.apply_symm_apply`) via `orient_eq`, `cutRankLE_compl`; `Balanced` unchanged (`hdec.2 k`);
    norms: `Equiv.sum_comp σ.symm`.
  - Empty `κ`: every `A k = ∅` (`Finset.eq_empty_of_isEmpty`), so `NestOrdered A` (`Finset.empty_subset`); apply `lam_greedy`
    directly with `X = A`, `σ = 1`.
* `lam_decomp_norm`: from `lam_decomp`; `∑ √(a_k) ≤ √(K ∑ a_k)` by `sq_sum_le_card_mul_sum_sq` applied to `x_k = tNorm (Ts' k)`
  (`tNorm = √tNormSq`, `Real.sq_sqrt (tNormSq ≥ 0)`, `Real.le_sqrt`, `Real.sqrt_mul`), `Finset.card_univ`, `Fintype.card_fin`.
* `lam_nuR_le`: `nuR_le_sum` (CutNu) on the decomposition of `lam_decomp_norm`.
* `card_le_of_injective_cuts`: `Fintype.card_le_of_injective A hA`, `Fintype.card_fin`, `Fintype.card_finset`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A cut's rank bound passes from `A` to its oriented side `orient c₀ A` (either `A` or `Aᶜ`). -/
private theorem cutRankLE_of_orient_side (c₀ : κ) (A : Finset κ) (R : ℕ) (T : (κ → ι) → ℝ)
    (h : CutRankLE A R T) : CutRankLE (orient c₀ A) R T := by
  rcases orient_eq c₀ A with h' | h'
  · rw [h']; exact h
  · rw [h']; exact (cutRankLE_compl A R T).2 h

/-- Conversely, a rank bound on the oriented side `orient c₀ A` gives one on `A`. -/
private theorem cutRankLE_of_side_orient (c₀ : κ) (A : Finset κ) (R : ℕ) (T : (κ → ι) → ℝ)
    (h : CutRankLE (orient c₀ A) R T) : CutRankLE A R T := by
  rcases orient_eq c₀ A with h' | h'
  · rw [h'] at h; exact h
  · rw [h'] at h; exact (cutRankLE_compl A R T).1 h

/-- The squared norm of a term is nonnegative (sum of squares). -/
private theorem tNormSq_nonneg' (S : (κ → ι) → ℝ) : 0 ≤ tNormSq S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lam_decomp {R K : ℕ} {T : (κ → ι) → ℝ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ)
    (hdec : IsCutDecomp R T Ts A) (hnc : ∀ k l, ¬ Crosses (A k) (A l)) :
    ∃ Ts' : Fin K → (κ → ι) → ℝ, IsCutDecomp R T Ts' A ∧ ∑ k, tNormSq (Ts' k) = tNormSq T := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨c₀⟩⟩
  · -- every cut is empty: the family is trivially nested
    have hA : ∀ k, A k = ∅ := fun k => Finset.eq_empty_of_isEmpty (A k)
    have hnest : NestOrdered A := fun k _ _ => Or.inl (by rw [hA k]; exact Finset.empty_subset _)
    obtain ⟨Ts', hsum, hrank, hnorm⟩ := lam_greedy A hnest Ts (fun k => (hdec.2 k).2)
    refine ⟨Ts', ⟨hdec.1.trans hsum.symm, fun k => ⟨(hdec.2 k).1, hrank k⟩⟩, ?_⟩
    rw [hnorm, ← hdec.1]
  · -- order the cuts by nesting of their sides (oriented away from `c₀`), then apply the greedy step
    obtain ⟨σ, hnest⟩ := exists_nestOrdered c₀ A hnc
    have hX : ∀ i, CutRankLE (orient c₀ (A (σ i))) R (Ts (σ i)) :=
      fun i => cutRankLE_of_orient_side c₀ _ R _ (hdec.2 (σ i)).2
    obtain ⟨Ts'', hsum, hrank, hnorm⟩ :=
      lam_greedy (fun i => orient c₀ (A (σ i))) hnest (fun i => Ts (σ i)) hX
    have e1 : ∑ i, Ts'' i = ∑ k, Ts k := hsum.trans (Equiv.sum_comp σ Ts)
    have hT : T = ∑ k, Ts'' (σ.symm k) := by
      rw [Equiv.sum_comp σ.symm Ts'']
      exact hdec.1.trans e1.symm
    have hR : ∀ k, CutRankLE (A k) R (Ts'' (σ.symm k)) := by
      intro k
      have h := hrank (σ.symm k)
      simp only [Equiv.apply_symm_apply] at h
      exact cutRankLE_of_side_orient c₀ _ R _ h
    have hn : ∑ k, tNormSq (Ts'' (σ.symm k)) = tNormSq T := by
      calc ∑ k, tNormSq (Ts'' (σ.symm k)) = ∑ i, tNormSq (Ts'' i) :=
            Equiv.sum_comp σ.symm (fun i => tNormSq (Ts'' i))
        _ = tNormSq (∑ k, Ts (σ k)) := hnorm
        _ = tNormSq (∑ k, Ts k) := by rw [Equiv.sum_comp σ Ts]
        _ = tNormSq T := by rw [hdec.1]
    exact ⟨fun k => Ts'' (σ.symm k), ⟨hT, fun k => ⟨(hdec.2 k).1, hR k⟩⟩, hn⟩

theorem lam_decomp_norm {R K : ℕ} {T : (κ → ι) → ℝ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ)
    (hdec : IsCutDecomp R T Ts A) (hnc : ∀ k l, ¬ Crosses (A k) (A l)) :
    ∃ Ts' : Fin K → (κ → ι) → ℝ, IsCutDecomp R T Ts' A ∧
      ∑ k, tNorm (Ts' k) ≤ Real.sqrt K * tNorm T := by
  obtain ⟨Ts', hdec', hsq⟩ := lam_decomp Ts A hdec hnc
  refine ⟨Ts', hdec', ?_⟩
  -- the sum of squares of the norms is `‖T‖²`
  have hsq' : ∑ k, tNorm (Ts' k) ^ 2 = tNormSq T := by
    rw [← hsq]
    exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (tNormSq_nonneg' (Ts' k))
  -- Cauchy-Schwarz over the `K` terms
  have hcs : (∑ k, tNorm (Ts' k)) ^ 2 ≤ (univ : Finset (Fin K)).card * ∑ k, tNorm (Ts' k) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ, Fintype.card_fin, hsq'] at hcs
  have h1 : ∑ k, tNorm (Ts' k) ≤ Real.sqrt (K * tNormSq T) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  rw [Real.sqrt_mul (Nat.cast_nonneg K)] at h1
  show _ ≤ Real.sqrt K * Real.sqrt (tNormSq T)
  exact h1

theorem lam_nuR_le {R K : ℕ} {T : (κ → ι) → ℝ} (Ts : Fin K → (κ → ι) → ℝ) (A : Fin K → Finset κ)
    (hdec : IsCutDecomp R T Ts A) (hnc : ∀ k l, ¬ Crosses (A k) (A l)) :
    nuR R T ≤ Real.sqrt K * tNorm T := by
  obtain ⟨Ts', hdec', hn⟩ := lam_decomp_norm Ts A hdec hnc
  exact (nuR_le_sum Ts' A hdec').trans hn

theorem card_le_of_injective_cuts {K : ℕ} (A : Fin K → Finset κ) (hA : Function.Injective A) :
    K ≤ 2 ^ Fintype.card κ := by
  have h := Fintype.card_le_of_injective A hA
  rw [Fintype.card_fin, Fintype.card_finset] at h
  exact h

end GwExponent.Algebra
