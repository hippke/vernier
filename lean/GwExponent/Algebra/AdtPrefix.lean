-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.CircInterp

/-!
# Prefix circuits: values, bond spaces and own decompositions (package `AdtPrefix`, for ADT Lemma 3.2)

Source: `ADT.md` Lemma 3.2 proof ("every gate of `Γ_g` is a gate of `Γ`, so `W_{c,t}(Γ_g) ⊆ W_{c,t}(Γ)`").
An oracle program queries nodes of the circuit built so far, a prefix `gs` of the final null-run circuit `gs ++ gs'`.

Statements.
* `pre_append`, `val_append`: appending gates does not change the values of earlier gates (any interpretation).
* `bondGen_append`: the bond generators `A^{c,t}_h` (Spine) of a gate `h < |gs|` are the same in `⟨gs, o⟩` and
  `⟨gs ++ gs', o'⟩` (the output is irrelevant: `bondGen` reads only the gate list).
* `ownSpace_append`, `ownDecomp_append`: the circuit's own chain spaces grow with the gate list, so (N_opt) for a
  node of the prefix circuit is (N_opt) in the final circuit's spaces, **with the same tensor `P` and cost `N`**.
* `cubeFn_prefix_cases`: the function of a node of the prefix circuit is the function of a gate of the final
  circuit, or of an input, or a constant (a reference to a gate `≥ |gs|` reads `0`).

Proof plan.
* `pre_append`: induction on `t`; `Interp.pre`; for `t < |gs|`: `(gs ++ gs')[t]? = gs[t]?`
  (`List.getElem?_append_left`). `val_append`: `Interp.val`, `pre_append` at `k + 1 ≤ |gs|`.
* `bondGen_append`: unfold `bondGen` (`spv ((spI j).val C.gates h) …`); `val_append (spI j)`.
* `ownSpace_append`: unfold `ownSpace`, `InSpan`: given `Q` for range `|gs|`, use `Q' h = if h < |gs| then Q h else 0`
  (`RowsDep` of `0` is trivial); `Finset.sum_subset` (`range |gs| ⊆ range (|gs| + |gs'|)`, extra terms `0`),
  `bondGen_append` on `range |gs|` (`Finset.sum_congr`). Sizes: `Circuit.size`, `List.length_append`.
* `ownDecomp_append`: keep `t`; `ownSpace_append` for each shape.
* `cubeFn_prefix_cases`: `cases o`: `var i` → second case (`cubeFn`, `evalR`, `Interp.run`, `Interp.opd` do not use the
  gates); `const c` → third; `gate k`: if `k < |gs|` → first case with `val_append` (`run_eq_opd`, `opd_pre_gate`,
  `pre_length`), `k < |gs ++ gs'|`; else the value is `0` (`opd_pre_gate`) → third case with `c = 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pre_append {V : Type*} (I : Interp ι V) (gs gs' : List (Gate ι)) {t : ℕ} (ht : t ≤ gs.length) :
    I.pre (gs ++ gs') t = I.pre gs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < gs.length := ht
    simp only [Interp.pre]
    rw [ih (Nat.le_of_lt ht'), List.getElem?_append_left ht']

theorem val_append {V : Type*} (I : Interp ι V) (gs gs' : List (Gate ι)) {k : ℕ} (hk : k < gs.length) :
    I.val (gs ++ gs') k = I.val gs k := by
  unfold Interp.val
  rw [pre_append I gs gs' (by omega : k + 1 ≤ gs.length)]

theorem bondGen_append (gs gs' : List (Gate ι)) (o o' : Opd ι) {j : ℕ} (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) {h : ℕ} (hh : h < gs.length) :
    bondGen (⟨gs ++ gs', o'⟩ : Circuit ι) S rest h = bondGen (⟨gs, o⟩ : Circuit ι) S rest h := by
  unfold bondGen
  rw [val_append (spI j) gs gs' hh]

theorem ownSpace_append (gs gs' : List (Gate ι)) (o o' : Opd ι) {j : ℕ} (c : List (Finset (Fin j)))
    (T : (Fin j → ι) → ℝ) (hT : ownSpace (⟨gs, o⟩ : Circuit ι) c T) :
    ownSpace (⟨gs ++ gs', o'⟩ : Circuit ι) c T := by
  unfold ownSpace InSpan at hT ⊢
  obtain ⟨Q, hQ, hTQ⟩ := hT
  simp only [Circuit.size] at hTQ ⊢
  have hsub : Finset.range gs.length ⊆ Finset.range (gs ++ gs').length := by
    intro h hh
    rw [Finset.mem_range] at hh ⊢
    rw [List.length_append]
    omega
  refine ⟨fun h => if h < gs.length then Q h else 0, fun h => ?_, fun w => ?_⟩
  · dsimp only
    by_cases hh : h < gs.length
    · simp only [hh, ite_true]
      exact hQ h
    · simp only [hh, ite_false]
      intro w w' _
      rfl
  · rw [hTQ w]
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · apply Finset.sum_congr rfl
      intro h hh
      have hh' : h < gs.length := Finset.mem_range.mp hh
      simp only [hh', ite_true]
      rw [bondGen_append gs gs' o o' _ _ hh']
    · intro h _ hnot
      have hh' : ¬ h < gs.length := fun hlt => hnot (Finset.mem_range.mpr hlt)
      simp only [hh', ite_false, Pi.zero_apply, mul_zero]

theorem ownDecomp_append (gs gs' : List (Gate ι)) (o o' : Opd ι) {j d : ℕ} {P : (Fin j → ι) → ℝ} {N : ℝ}
    (hP : OwnDecomp (⟨gs, o⟩ : Circuit ι) j d P N) : OwnDecomp (⟨gs ++ gs', o'⟩ : Circuit ι) j d P N := by
  obtain ⟨t, h1, h2, h3⟩ := hP
  exact ⟨t, fun σ hσ => ownSpace_append gs gs' o o' _ _ (h1 σ hσ), h2, h3⟩

/-- Running a circuit whose output is the gate `k < |gs|` gives the same value after appending gates. -/
private theorem run_gate_prefix (y : ι → ℝ) (gs gs' : List (Gate ι)) (k : ℕ) (hk : k < gs.length) :
    (realI y).run (⟨gs ++ gs', .gate k⟩ : Circuit ι) = (realI y).run (⟨gs, .gate k⟩ : Circuit ι) := by
  show (realI y).opd ((realI y).pre (gs ++ gs') (gs ++ gs').length) (.gate k) =
    (realI y).opd ((realI y).pre gs gs.length) (.gate k)
  have hk' : k < (gs ++ gs').length := by rw [List.length_append]; omega
  simp only [Interp.opd_pre_gate, hk', hk, ite_true]
  exact val_append (realI y) gs gs' hk

/-- Running a circuit whose output is a gate `k ≥ |gs|` (not yet built) gives `0`. -/
private theorem run_gate_zero (y : ι → ℝ) (gs : List (Gate ι)) (k : ℕ) (hk : ¬ k < gs.length) :
    (realI y).run (⟨gs, .gate k⟩ : Circuit ι) = 0 := by
  show (realI y).opd ((realI y).pre gs gs.length) (.gate k) = 0
  simp only [Interp.opd_pre_gate, hk, ite_false]
  rfl

theorem cubeFn_prefix_cases (gs gs' : List (Gate ι)) (o : Opd ι) :
    (∃ k < (gs ++ gs').length, cubeFn (⟨gs, o⟩ : Circuit ι) = cubeFn (⟨gs ++ gs', .gate k⟩ : Circuit ι)) ∨
      (∃ i : ι, cubeFn (⟨gs, o⟩ : Circuit ι) = cubeFn (⟨gs ++ gs', .var i⟩ : Circuit ι)) ∨
        (∃ c : ℝ, cubeFn (⟨gs, o⟩ : Circuit ι) = fun _ => c) := by
  cases o with
  | var i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | const c => exact Or.inr (Or.inr ⟨c, rfl⟩)
  | gate k =>
    by_cases hk : k < gs.length
    · refine Or.inl ⟨k, by rw [List.length_append]; omega, ?_⟩
      funext x
      exact (run_gate_prefix _ gs gs' k hk).symm
    · refine Or.inr (Or.inr ⟨0, ?_⟩)
      funext x
      exact run_gate_zero _ gs k hk

end GwExponent.Algebra
