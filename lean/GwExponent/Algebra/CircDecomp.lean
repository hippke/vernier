-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircTermRank
import GwExponent.Algebra.CircTermSum
import GwExponent.Algebra.CircConvHom

/-!
# The balanced-cut decomposition of a circuit (package `CircDecomp`, hamilton Lemma 3.3)

For a circuit with `s` gates, `j ≥ 3` rows and a colouring `χ : ι → Fin j` (rows = colour classes), the
colourful coefficient tensor of the output is the sum of the canonical terms, one per balanced cut, each of
flattening rank at most `s` across its cut; there are at most `2^j` terms (`IsCutDecomp` of `CutDefs`).

Proof plan.
1. `colCoef_eq_sum_canon` (`2 ≤ j`): `colCoef C χ = compMap χ (sqCoef C) univ = (compI χ).run C univ`
   (`compI_run_eq`, CircConvHom) `= ((termI χ).run C).1 univ` (`termI_fst_run`) `= ∑_A canonTerm C χ A`
   (`termI_sum_run`, `Large j univ` since `2j < 3j` for `j ≥ 1`, `Finset.card_univ`, `Fintype.card_fin`).
   Restrict the sum to `balList j` (`Finset.sum_subset`; for unbalanced `A`, `termI_supp_run` gives `0`).
2. `nBal_le`: `Finset.card_le_univ` and `Fintype.card_finset`, `Fintype.card_fin`.
3. `balAt_mem`, `balAt_injective`: `Finset.equivFin` is an equivalence onto the subtype (`Subtype.ext`).
4. `sum_canonTs`: `Fintype.sum_equiv` with `(balList j).equivFin` and `Finset.sum_coe_sort`.
5. `canon_decomp` (`3 ≤ j`): `IsCutDecomp`: the sum identity is step 1 with step 4 (`funext`, `Finset.sum_apply`);
   balanced: step 3 (`Finset.mem_filter`); rank: `cutRankLE_of_inSpan` (CircSpan) with `canonTerm_inSpan`
   (CircTermRank) and `RowsDep A (cval C χ h A)` (`compI_val_rowsDep`, CircRows).
6. `circ_decomp`: `K = nBal j`, steps 2, 3, 5.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- A set of rows is in `balList j` exactly when the cut is balanced. -/
theorem mem_balList {A : Finset (Fin j)} : A ∈ balList j ↔ Balanced A := by
  unfold balList
  simp

theorem colCoef_eq_sum_canon (C : Circuit ι) (χ : ι → Fin j) (hj : 2 ≤ j) (w : Fin j → ι) :
    colCoef C χ w = ∑ A ∈ balList j, canonTerm C χ A w := by
  have hL : Large j univ := by
    unfold Large
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have h1 : colCoef C χ w = ((termI χ).run C).1 univ w := by
    unfold colCoef
    rw [termI_fst_run, compI_run_eq]
  have h2 : ((termI χ).run C).1 univ w = ∑ A, ((termI χ).run C).2 univ A w :=
    termI_sum_run χ hj C univ hL w
  have h3 : ∑ A ∈ balList j, canonTerm C χ A w = ∑ A, ((termI χ).run C).2 univ A w := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro A _ hA
    have hn : ¬ (Large j univ ∧ A ⊆ univ ∧ Balanced A) := by
      rintro ⟨_, _, hb⟩
      exact hA (mem_balList.mpr hb)
    unfold canonTerm
    rw [termI_supp_run χ C univ A hn]
    rfl
  rw [h1, h2, h3]

theorem nBal_le (j : ℕ) : nBal j ≤ 2 ^ j := by
  unfold nBal
  calc (balList j).card ≤ Fintype.card (Finset (Fin j)) := Finset.card_le_univ _
    _ = 2 ^ j := by rw [Fintype.card_finset, Fintype.card_fin]

theorem balAt_mem (j : ℕ) (k : Fin (nBal j)) : balAt j k ∈ balList j := by
  exact ((balList j).equivFin.symm k).2

theorem balAt_injective (j : ℕ) : Function.Injective (balAt j) := by
  intro k1 k2 h
  have h' : (balList j).equivFin.symm k1 = (balList j).equivFin.symm k2 := Subtype.ext h
  exact (balList j).equivFin.symm.injective h'

theorem sum_canonTs {β : Type*} [AddCommMonoid β] (C : Circuit ι) (χ : ι → Fin j)
    (F : ((Fin j → ι) → ℝ) → β) :
    ∑ k, F (canonTs C χ k) = ∑ A ∈ balList j, F (canonTerm C χ A) := by
  calc ∑ k, F (canonTs C χ k)
      = ∑ x : {A // A ∈ balList j}, F (canonTerm C χ x.1) :=
        Fintype.sum_equiv (balList j).equivFin.symm _ _ (fun _ => rfl)
    _ = ∑ A ∈ balList j, F (canonTerm C χ A) :=
        Finset.sum_coe_sort (balList j) (fun A => F (canonTerm C χ A))

theorem canon_decomp (C : Circuit ι) (χ : ι → Fin j) (hj : 3 ≤ j) :
    IsCutDecomp C.size (colCoef C χ) (canonTs C χ) (balAt j) := by
  refine ⟨?_, ?_⟩
  · funext w
    rw [Finset.sum_apply]
    have h := sum_canonTs C χ (fun g : (Fin j → ι) → ℝ => g w)
    rw [h, colCoef_eq_sum_canon C χ (by omega) w]
  · intro k
    have hb : Balanced (balAt j k) := mem_balList.mp (balAt_mem j k)
    refine ⟨hb, ?_⟩
    exact cutRankLE_of_inSpan (U := cval C χ) (fun h => compI_val_rowsDep χ C.gates h (balAt j k))
      (canonTerm_inSpan C χ hj (balAt j k))

/-- **hamilton Lemma 3.3** (rows = colour classes): at most `2^j` terms, at most one per balanced cut, each of
flattening rank at most `s` (the number of gates) across its cut. -/
theorem circ_decomp (C : Circuit ι) (χ : ι → Fin j) (hj : 3 ≤ j) :
    ∃ (K : ℕ) (Ts : Fin K → (Fin j → ι) → ℝ) (A : Fin K → Finset (Fin j)),
      K ≤ 2 ^ j ∧ Function.Injective A ∧ IsCutDecomp C.size (colCoef C χ) Ts A := by
  exact ⟨nBal j, canonTs C χ, balAt j, nBal_le j, balAt_injective j, canon_decomp C χ hj⟩

end GwExponent.Algebra
