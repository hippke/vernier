-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDefs

/-!
# A subspace of dimension at most `s` has a spanning family indexed by `Fin s` (package `SrSpan`)

Source: bookkeeping for BLOCKSYS Thm 2 → TREE Thm B: `tree_core` takes generator families `G k : Fin s → _`;
the closure spaces are given as subspaces with `finrank ≤ s`.

Statement. `W : Submodule ℝ ((Fin k → ι) → ℝ)`, `finrank W ≤ s` ⇒ `∃ G : Fin s → _, (∀ g, G g ∈ W) ∧
∀ x ∈ W, InSpanG G x`.

Proof plan. `let e := Module.finBasis ℝ W` (`Basis (Fin (finrank ℝ W)) ℝ W`; `W` is finite-dimensional as a subspace
of a finite-dimensional space: `FiniteDimensional` instance for `(Fin k → ι) → ℝ` with `Fintype` domain, then
`Submodule.finiteDimensional`/inferInstance). `G g := if h : g.val < finrank ℝ W then (e ⟨g.val, h⟩ : _) else 0`.
Membership: `split_ifs`, `Subtype.mem`, `Submodule.zero_mem`. Span: for `x ∈ W`, `e.sum_repr ⟨x, hx⟩`
(`∑ i, e.repr ⟨x,hx⟩ i • e i = ⟨x,hx⟩`), coerce to functions (`Submodule.coe_sum`, `Submodule.coe_smul`), evaluate at
`w` (`Finset.sum_apply`), and reindex `Fin (finrank W)` into `Fin s` (`c g := if h : g < finrank then
e.repr ⟨x,hx⟩ ⟨g, h⟩ else 0`; `Fin.sum_univ_eq_sum_range` or `Finset.sum_bij` on the `g < finrank` part, the other
terms are `0`).
-/

open Finset

namespace GwExponent.Algebra

/-- Summing `a` over the first `d` indices of `Fin s` (with `d ≤ s`), written with a dependent `if`. -/
private theorem sum_fin_dite_eq {s d : ℕ} (hs : d ≤ s) {M : Type*} [AddCommMonoid M] (a : Fin d → M) :
    ∑ g : Fin s, (if h : (g : ℕ) < d then a ⟨g, h⟩ else 0) = ∑ i : Fin d, a i := by
  calc ∑ g : Fin s, (if h : (g : ℕ) < d then a ⟨g, h⟩ else 0)
      = ∑ i ∈ range s, (if h : i < d then a ⟨i, h⟩ else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if h : i < d then a ⟨i, h⟩ else 0) s
    _ = ∑ i ∈ range d, (if h : i < d then a ⟨i, h⟩ else 0) := by
        symm
        apply Finset.sum_subset (range_subset_range.2 hs)
        intro i _ hi
        rw [mem_range] at hi
        simp [hi]
    _ = ∑ i : Fin d, a i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < d then a ⟨i, h⟩ else 0) d]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subspace `W` of dimension at most `s` is spanned by a family `G : Fin s → _` of vectors of `W`
(the basis of `W` padded by zeros). -/
theorem sr_exists_span {k s : ℕ} (W : Submodule ℝ ((Fin k → ι) → ℝ)) (hs : Module.finrank ℝ W ≤ s) :
    ∃ G : Fin s → (Fin k → ι) → ℝ, (∀ g, G g ∈ W) ∧ ∀ x ∈ W, InSpanG G x := by
  classical
  let e := Module.finBasis ℝ W
  refine ⟨fun g => if h : (g : ℕ) < Module.finrank ℝ W then ((e ⟨g, h⟩ : W) : (Fin k → ι) → ℝ) else 0,
    ?_, ?_⟩
  · intro g
    dsimp only
    split_ifs with h
    · exact (e ⟨g, h⟩).2
    · exact W.zero_mem
  · intro x hx
    let c : Fin (Module.finrank ℝ W) → ℝ := fun i => e.repr ⟨x, hx⟩ i
    refine ⟨fun g => if h : (g : ℕ) < Module.finrank ℝ W then c ⟨g, h⟩ else 0, fun w => ?_⟩
    have hsum : ((∑ i, e.repr ⟨x, hx⟩ i • e i : W) : (Fin k → ι) → ℝ) = x := by
      rw [e.sum_repr ⟨x, hx⟩]
    calc x w = ((∑ i, e.repr ⟨x, hx⟩ i • e i : W) : (Fin k → ι) → ℝ) w := by rw [hsum]
      _ = ∑ i, c i * ((e i : W) : (Fin k → ι) → ℝ) w := by
          rw [Submodule.coe_sum, Finset.sum_apply]
          rfl
      _ = ∑ g : Fin s, (if h : (g : ℕ) < Module.finrank ℝ W then
            c ⟨g, h⟩ * ((e ⟨g, h⟩ : W) : (Fin k → ι) → ℝ) w else 0) :=
          (sum_fin_dite_eq hs (fun i => c i * ((e i : W) : (Fin k → ι) → ℝ) w)).symm
      _ = ∑ g : Fin s, (if h : (g : ℕ) < Module.finrank ℝ W then c ⟨g, h⟩ else 0) *
            (if h : (g : ℕ) < Module.finrank ℝ W then ((e ⟨g, h⟩ : W) : (Fin k → ι) → ℝ) else 0) w := by
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> simp

end GwExponent.Algebra
