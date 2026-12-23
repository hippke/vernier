-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ROABPPrefix

/-!
# Residuals of the sorted series of an ROABP lie in the span of the vertex series (package `ROABPFactor`)

For every nonempty word `I`, the residual `J ↦ fullSorted pos f (I ++ J)` is a linear combination of the
vertex series `fullSorted pos (vfun v)`.

Source: LOWER.md Cor. 2.2, proof.

Proof plan.
1. If `I` is not `pos`-sorted, every `I ++ J` is unsorted (`List.IsChain` of an append, `List.isChain_append`),
   residual `= 0 ∈ span`.
2. Let `I` be sorted, `ℓ` its last letter (`List.getLast`), `t' = pos ℓ`.
   If `t' ≥ N` (`ℓ` unread), `f` does not depend on `x_ℓ` (`vfun_indep` at `src`), so `f̂(set (I ++ J)) = 0`
   (`walsh_eq_zero_of_indep`): residual `= 0`.
3. Else take `t = t' + 1 ≤ N` in `walsh_prefix` and coefficients `κ(set I, v)`, `v ∈ layer t`. For `J`:
   * `I ++ J` sorted ⇔ `J` sorted and (`J = []` or `pos (head J) > t'`); then `(set(I++J))_{<t} = set I`,
     `(set(I++J))_{≥t} = set J`, and the identity is `walsh_prefix`.
   * Otherwise the left side is `0`; on the right either `J` is unsorted (`fullSorted = 0`) or `J` is sorted
     with `pos (head J) ≤ t' < t`, so `J` contains a letter read at a layer `< t` or never read, and
     `f̂_v(set J) = 0` (`vfun_indep`, `walsh_eq_zero_of_indep`).
   Conclude with `Submodule.sum_mem`, `Submodule.smul_mem`, `Submodule.subset_span`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The chain condition of `fullSorted` is pairwise increase of the positions. -/
private theorem isChain_pos_iff (pos : ι → ℕ) (L : List ι) :
    List.IsChain (fun a b => pos a < pos b) L ↔ L.Pairwise (fun a b => pos a < pos b) := by
  have : Trans (fun a b : ι => pos a < pos b) (fun a b : ι => pos a < pos b)
      (fun a b : ι => pos a < pos b) := ⟨fun h1 h2 => lt_trans h1 h2⟩
  exact List.isChain_iff_pairwise

/-- On a pairwise increasing word, `fullSorted` is the Walsh coefficient of the underlying set. -/
private theorem fullSorted_of_pairwise (pos : ι → ℕ) (f : (ι → Bool) → ℝ) {L : List ι}
    (h : L.Pairwise (fun a b => pos a < pos b)) :
    fullSorted pos f L = walsh f L.toFinset := by
  unfold fullSorted
  rw [if_pos ((isChain_pos_iff pos L).2 h)]

/-- `fullSorted` vanishes on words that are not pairwise increasing. -/
private theorem fullSorted_of_not_pairwise (pos : ι → ℕ) (f : (ι → Bool) → ℝ) {L : List ι}
    (h : ¬ L.Pairwise (fun a b => pos a < pos b)) :
    fullSorted pos f L = 0 := by
  unfold fullSorted
  rw [if_neg (fun hc => h ((isChain_pos_iff pos L).1 hc))]

/-- A letter read at a layer `< lay v` does not influence `vfun v`: any Walsh coefficient of `vfun v`
whose set contains such a letter vanishes. -/
private theorem walsh_vfun_eq_zero_of_early (P : ROABP ι V) (hP : P.WF) (v : V) (S : Finset ι) (b : ι)
    (hb : b ∈ S) (hbt : P.pos b < P.lay v) : walsh (P.vfun v) S = 0 := by
  refine ROABP.walsh_eq_zero_of_indep (P.vfun v) b (fun x c => ?_) S hb
  refine P.vfun_indep hP v (Function.update x b c) x (fun s hs hsN => ?_)
  have hne : P.var s ≠ b := by
    intro h
    have hpos := P.pos_var hP s hsN
    rw [h] at hpos
    omega
  exact Function.update_of_ne hne c x

/-- If the last position of a word is unread, the cube function does not depend on that letter, so every
Walsh coefficient whose set contains the letter vanishes. -/
private theorem walsh_cubeFun_eq_zero_of_unread (P : ROABP ι V) (hP : P.WF) (ℓ : ι)
    (hℓ : P.N ≤ P.pos ℓ) (S : Finset ι) (hS : ℓ ∈ S) : walsh P.cubeFun S = 0 := by
  refine ROABP.walsh_eq_zero_of_indep P.cubeFun ℓ (fun x c => ?_) S hS
  refine P.vfun_indep hP P.src (Function.update x ℓ c) x (fun s _ hsN => ?_)
  have hne : P.var s ≠ ℓ := by
    intro h
    have hpos := P.pos_var hP s hsN
    rw [h] at hpos
    omega
  exact Function.update_of_ne hne c x

theorem ROABP.res_fullSorted_mem (P : ROABP ι V) (hP : P.WF) (I : List ι) (hI : I ≠ []) :
    res (fullSorted P.pos P.cubeFun) I ∈
      Submodule.span ℝ (Set.range (fun v : V => fullSorted P.pos (P.vfun v))) := by
  -- a letter `ℓ` of `I` with the largest position
  obtain ⟨ℓ, hℓI, hmax⟩ :=
    Finset.exists_max_image I.toFinset P.pos ((List.toFinset_nonempty_iff I).2 hI)
  rw [List.mem_toFinset] at hℓI
  have hmax' : ∀ a ∈ I, P.pos a ≤ P.pos ℓ := fun a ha => hmax a (List.mem_toFinset.2 ha)
  by_cases hsort : I.Pairwise (fun a b => P.pos a < P.pos b)
  · by_cases hN : P.N ≤ P.pos ℓ
    · -- `ℓ` is never read: the residual vanishes
      have h0 : res (fullSorted P.pos P.cubeFun) I = 0 := by
        funext J
        show fullSorted P.pos P.cubeFun (I ++ J) = (0 : ℝ)
        by_cases hJ : (I ++ J).Pairwise (fun a b => P.pos a < P.pos b)
        · rw [fullSorted_of_pairwise _ _ hJ]
          exact walsh_cubeFun_eq_zero_of_unread P hP ℓ hN _
            (List.mem_toFinset.2 (List.mem_append.2 (Or.inl hℓI)))
        · exact fullSorted_of_not_pairwise _ _ hJ
      rw [h0]
      exact Submodule.zero_mem _
    · -- `ℓ` is read at layer `pos ℓ < N`; take the prefix expansion at layer `t = pos ℓ + 1`
      obtain ⟨t, ht⟩ : ∃ t, t = P.pos ℓ + 1 := ⟨_, rfl⟩
      obtain ⟨κ, hκ⟩ := P.walsh_prefix hP t (by omega)
      have hmain : res (fullSorted P.pos P.cubeFun) I =
          ∑ v ∈ univ.filter (fun v => P.lay v = t), κ I.toFinset v • fullSorted P.pos (P.vfun v) := by
        funext J
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        show fullSorted P.pos P.cubeFun (I ++ J) = _
        by_cases hJ : (I ++ J).Pairwise (fun a b => P.pos a < P.pos b)
        · obtain ⟨-, hJs, hc⟩ := List.pairwise_append.1 hJ
          have hc' : ∀ a ∈ I, ∀ b ∈ J, P.pos a < P.pos b := hc
          have hS1 : (I ++ J).toFinset.filter (fun i => P.pos i < t) = I.toFinset := by
            ext i
            simp only [List.mem_toFinset, Finset.mem_filter, List.mem_append]
            constructor
            · rintro ⟨h | h, hlt⟩
              · exact h
              · have := hc' ℓ hℓI i h
                omega
            · intro h
              exact ⟨Or.inl h, by have := hmax' i h; omega⟩
          have hS2 : (I ++ J).toFinset.filter (fun i => t ≤ P.pos i) = J.toFinset := by
            ext i
            simp only [List.mem_toFinset, Finset.mem_filter, List.mem_append]
            constructor
            · rintro ⟨h | h, hle⟩
              · have := hmax' i h
                omega
              · exact h
            · intro h
              exact ⟨Or.inr h, by have := hc' ℓ hℓI i h; omega⟩
          rw [fullSorted_of_pairwise _ _ hJ, hκ, hS1, hS2]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [fullSorted_of_pairwise _ _ hJs]
        · -- `I ++ J` is not sorted: the right side vanishes as well
          rw [fullSorted_of_not_pairwise _ _ hJ]
          symm
          refine Finset.sum_eq_zero fun v hv => ?_
          have hvt : P.lay v = t := (Finset.mem_filter.1 hv).2
          have hz : fullSorted P.pos (P.vfun v) J = 0 := by
            by_cases hJs : J.Pairwise (fun a b => P.pos a < P.pos b)
            · have hex : ∃ b ∈ J, P.pos b < t := by
                by_contra hcon
                push_neg at hcon
                apply hJ
                rw [List.pairwise_append]
                refine ⟨hsort, hJs, fun a ha b hb => ?_⟩
                have h1 := hmax' a ha
                have h2 := hcon b hb
                omega
              obtain ⟨b, hb, hbt⟩ := hex
              rw [fullSorted_of_pairwise _ _ hJs]
              exact walsh_vfun_eq_zero_of_early P hP v J.toFinset b (List.mem_toFinset.2 hb) (by omega)
            · exact fullSorted_of_not_pairwise _ _ hJs
          rw [hz, mul_zero]
      rw [hmain]
      exact Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · -- `I` is not sorted, so no `I ++ J` is sorted: the residual vanishes
    have h0 : res (fullSorted P.pos P.cubeFun) I = 0 := by
      funext J
      show fullSorted P.pos P.cubeFun (I ++ J) = (0 : ℝ)
      exact fullSorted_of_not_pairwise _ _ (fun h => hsort (List.pairwise_append.1 h).1)
    rw [h0]
    exact Submodule.zero_mem _

end GwExponent.Algebra
