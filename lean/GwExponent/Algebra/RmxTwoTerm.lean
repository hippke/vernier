-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxTele
import GwExponent.Algebra.RmxProjAll
import GwExponent.Algebra.RmxPreserve
import GwExponent.Algebra.RmxCellT

/-!
# Rmx: Thm 2T core, squared form (package 11)

Source: `RECMIX.md` sect. 3, Thm 2T, proof steps (i)-(iii), in the mode model with general factors.
For a product `f` along `A` and a product `g` along `B` (cells = common refinement, `r = card ι`), with
`δ² = rmxN2 (f - g)`: there are rank-one tensors `f_hat`, `g_hat` (products along the refinement) and lists `QA`, `QB`
of at most `r` products along `A` resp. `B` with `∑ QA = f - f_hat`, `∑ QB = g - g_hat`, and
`rmxN2 (f - f_hat) ≤ r δ²`, `rmxN2 (g - g_hat) ≤ r δ²`. Whatever the cancellation between `f` and `g`.

## Proof plan
* For every cell `c` choose `a c` by `rmx_cell_tail A B hAB f g hf hg c` (`Classical.choose`, or `choose` tactic on
  `∀ c, ∃ a, ...`), and `b c` by `rmx_cell_tail B A hBA g f hg hf c` with `hBA : Injective fun j => (B j, A j)`
  (from `hAB` via `Prod.swap`) and `rmxN2 (g - f) = rmxN2 (f - g)` (`neg_sub`, `rmxN2` of a negation: `neg_sq`).
* `l := Finset.univ.toList` (`Finset.nodup_toList`, `Finset.mem_toList`, `Finset.length_toList`, `Finset.card_univ`).
* `f_hat := rmxRankOneProj a f = rmxProjList a l f` (`rmxProjList_all`), rank one by `rmxIsRankOne_rankOneProj`;
  `QA := rmxTele a l f`: length by `rmxTele_length`, products by `rmxTele_prodAlong`, sum by `rmxTele_sum`, norm by
  `rmxN2_sub_projList` with `δ2 := rmxN2 (f - g)`. Same for `g` with `b`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem rmx_two_term_core [∀ c, Nonempty (V c)] (A : ι → α) (B : ι → β)
    (hAB : Function.Injective fun j => (A j, B j)) (f g : (∀ j, V j) → ℝ)
    (hf : RmxIsProdAlong A f) (hg : RmxIsProdAlong B g) :
    ∃ (fh gh : (∀ j, V j) → ℝ) (QA QB : List ((∀ j, V j) → ℝ)),
      rmxIsRankOne fh ∧ rmxIsRankOne gh ∧
      QA.length ≤ Fintype.card ι ∧ QB.length ≤ Fintype.card ι ∧
      (∀ Q ∈ QA, RmxIsProdAlong A Q) ∧ (∀ Q ∈ QB, RmxIsProdAlong B Q) ∧
      QA.sum = f - fh ∧ QB.sum = g - gh ∧
      rmxN2 (f - fh) ≤ (Fintype.card ι : ℝ) * rmxN2 (f - g) ∧
      rmxN2 (g - gh) ≤ (Fintype.card ι : ℝ) * rmxN2 (f - g) := by
  have hBA : Function.Injective fun j => (B j, A j) := by
    intro i j h
    apply hAB
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  -- the cell choices for `f` (against `g`) and for `g` (against `f`)
  choose a ha hle using fun c => rmx_cell_tail A B hAB f g hf hg c
  choose b hb hleb using fun c => rmx_cell_tail B A hBA g f hg hf c
  have hgf : rmxN2 (g - f) = rmxN2 (f - g) := by
    rw [← neg_sub f g]
    simp only [rmxN2, Pi.neg_apply, neg_sq]
  -- a list of all cells, each once
  obtain ⟨L, hnd, hall, hlen⟩ : ∃ L : List ι, L.Nodup ∧ (∀ c, c ∈ L) ∧ L.length = Fintype.card ι :=
    ⟨(Finset.univ : Finset ι).toList, Finset.nodup_toList _,
      fun c => Finset.mem_toList.mpr (Finset.mem_univ c), by simp⟩
  have hδa : ∀ c ∈ L, rmxN2 (f - rmxMode c (a c) f) ≤ rmxN2 (f - g) := fun c _ => hle c
  have hδb : ∀ c ∈ L, rmxN2 (g - rmxMode c (b c) g) ≤ rmxN2 (f - g) := fun c _ => by
    rw [← hgf]
    exact hleb c
  have hfL : rmxProjList a L f = rmxRankOneProj a f := rmxProjList_all a L hnd hall f
  have hgL : rmxProjList b L g = rmxRankOneProj b g := rmxProjList_all b L hnd hall g
  have hNf := rmxN2_sub_projList a ha L f (rmxN2 (f - g)) hδa
  have hNg := rmxN2_sub_projList b hb L g (rmxN2 (f - g)) hδb
  rw [hfL, hlen] at hNf
  rw [hgL, hlen] at hNg
  refine ⟨rmxRankOneProj a f, rmxRankOneProj b g, rmxTele a L f, rmxTele b L g,
    rmxIsRankOne_rankOneProj a f, rmxIsRankOne_rankOneProj b g,
    (rmxTele_length a L f).trans_le hlen.le, (rmxTele_length b L g).trans_le hlen.le,
    rmxTele_prodAlong A a L f hf, rmxTele_prodAlong B b L g hg,
    ?_, ?_, hNf, hNg⟩
  · rw [rmxTele_sum, hfL]
  · rw [rmxTele_sum, hgL]

end GwExponent.Algebra
