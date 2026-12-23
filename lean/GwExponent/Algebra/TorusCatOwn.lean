-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusCatRun
import GwExponent.Algebra.NuDefs

/-!
# Own spaces of a prefix lie in the own spaces of the extended circuit (package `TorusCatOwn`)

Source: DEBORDER.md sect. 1, first fact ([known, NORMN Lemma 5 (a)]: "If every gate of `C` is a gate of `C'` (same
children), then `V_σ(C) ⊆ V_σ(C')` … the bond spaces are spans over all gates, and `A^{c,t}_g` depends only on the
subcircuit below `g`"). Here `C'` = `catCirc gs C` and the gates `gs` form a prefix of `C'`.

Statements (`G := ⟨gs, o⟩` any circuit with gates `gs`, output irrelevant).
* `torus_bondGen_cat`: `A^{c}_h(catCirc gs C) = A^{c}_h(G)` for `h < |gs|`.
* `torus_ownSpace_cat`: `V_c(G) ⊆ V_c(catCirc gs C)`.
* `torus_allDecomp_cat`: `AllDecomp G j d P N → AllDecomp (catCirc gs C) j d P N`.

Proof plan.
* `bondGen_cat`: `bondGen`, `Interp.val`; `pre_append_left (spI j) gs _ (h + 1 ≤ |gs|)` (`CircBAppend`).
* `ownSpace_cat`: unfold `ownSpace`, `InSpan`; from `⟨Q, hQ, hT⟩` (sum over `range |gs|`) build the witness
  `Q' h := if h < |gs| then Q h else 0` on `range (size (catCirc gs C))` (`torus_size_cat`: `|gs| ≤ size`);
  `Finset.sum_subset` (`range_subset`) for the extra indices (terms `0`), `Finset.sum_congr` with `torus_bondGen_cat`
  on `h < |gs|`; `RowsDep` of `0` trivially. (Equivalently `inSpan_mono` after rewriting the generators.)
* `allDecomp_cat`: same witness family, membership by `torus_ownSpace_cat`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- Value of a gate that is a prefix of the list is unchanged by appending gates on the right. -/
theorem val_append_left {V : Type*} (I : Interp ι V) (gs hs : List (Gate ι)) {h : ℕ} (hh : h < gs.length) :
    I.val (gs ++ hs) h = I.val gs h := by
  unfold Interp.val
  rw [pre_append_left I gs hs (by omega)]

omit [Fintype ι] in
theorem torus_bondGen_cat (gs : List (Gate ι)) (o : Opd ι) (C : Circuit ι) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) {h : ℕ} (hh : h < gs.length) :
    bondGen (catCirc gs C) S rest h = bondGen (⟨gs, o⟩ : Circuit ι) S rest h := by
  unfold bondGen catCirc
  rw [val_append_left (spI j) gs _ hh]

theorem torus_ownSpace_cat (gs : List (Gate ι)) (o : Opd ι) (C : Circuit ι) (c : List (Finset (Fin j)))
    {T : (Fin j → ι) → ℝ} (hT : ownSpace (⟨gs, o⟩ : Circuit ι) c T) : ownSpace (catCirc gs C) c T := by
  unfold ownSpace InSpan at hT ⊢
  obtain ⟨Q, hQ, hT'⟩ := hT
  have hle : gs.length ≤ (catCirc gs C).size := by
    rw [torus_size_cat]
    omega
  refine ⟨fun h => if h < gs.length then Q h else 0, fun h => ?_, fun w => ?_⟩
  · by_cases hh : h < gs.length
    · simp only [hh, ite_true]
      exact hQ h
    · simp only [hh, ite_false]
      intro w w' _
      rfl
  · refine (hT' w).trans ?_
    symm
    refine Eq.trans (Finset.sum_subset (Finset.range_subset_range.2 hle) ?_).symm ?_
    · intro x _ hx
      rw [Finset.mem_range] at hx
      simp [hx]
    · refine Finset.sum_congr rfl (fun h hh => ?_)
      have hlt : h < gs.length := Finset.mem_range.1 hh
      dsimp only
      simp only [hlt, ite_true, torus_bondGen_cat gs o C _ _ hlt]

theorem torus_allDecomp_cat (gs : List (Gate ι)) (o : Opd ι) (C : Circuit ι) {d : ℕ}
    {P : (Fin j → ι) → ℝ} {N : ℝ} (h : AllDecomp (⟨gs, o⟩ : Circuit ι) j d P N) :
    AllDecomp (catCirc gs C) j d P N := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, fun c hc => torus_ownSpace_cat gs o C c (h1 c hc), h2, h3⟩

end GwExponent.Algebra
