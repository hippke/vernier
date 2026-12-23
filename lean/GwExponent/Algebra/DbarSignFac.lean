-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarGraph

/-!
# Dbar: exchanging the parts of two permutations across a row-aligned split (Laplace sign rule)

Statement (`dbar_rows_mix`): if `σ, τ` send the same column set `C` onto the rows `R` (equal weights of
`graph ∩ rows R`), then the "mixed" letter sets `(graph σ ∩ rows R) ∪ (graph τ \ rows R)` and
`(graph τ ∩ rows R) ∪ (graph σ \ rows R)` are graphs of permutations `ρ, ρ'`, and
`sign σ · sign τ = sign ρ · sign ρ'`. This is the content of the generalised Laplace expansion used for the
row-aligned rank: the flattening restricted to one weight block is rank one.

Proof plan (about 120 lines).
* Let `C = σ⁻¹ R`; the hypothesis gives `τ⁻¹ R = C` (column parts of the weights; `mem_dbarGraph`).
* `ρ i = if σ i ∈ R then σ i else τ i`, inverse `ρ⁻¹ a = if a ∈ R then σ⁻¹ a else τ⁻¹ a`; check both
  compositions (use `σ i ∈ R ↔ τ i ∈ R`, i.e. `i ∈ C`). Build with `Equiv.mk`. Same for `ρ'` (swap `σ, τ`).
* Graph identities: `Finset.ext`, `mem_dbarGraph`, `mem_union`, `mem_inter`, `mem_sdiff`, `dbarRows` (`mem_filter`).
* Signs: `ρ⁻¹ * σ = τ⁻¹ * ρ'` (both are the identity on `C` and `τ⁻¹ σ` off `C`; `Equiv.ext`, case split
  `i ∈ C`). Apply `Equiv.Perm.sign` (`map_mul`, `map_inv`), then multiply out with `Int.units_mul_self`
  / `Int.units_sq` (units of `ℤ` square to `1`), and cast to `ℤ` (`Units.val_mul`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

/-- The column part of the `R`-rows block of `graph σ` is `{i : σ i ∈ R}`. -/
private lemma mem_snd_dbarBlock_rows (R : Finset (Fin j)) (σ : Equiv.Perm (Fin j)) (i : Fin j) :
    i ∈ (dbarBlock (dbarGraph σ ∩ dbarRows R)).2 ↔ σ i ∈ R := by
  simp only [dbarBlock, dbarGraph, dbarRows, mem_image, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨⟨x, rfl⟩, hR⟩, rfl⟩
    exact hR
  · intro hR
    exact ⟨(σ i, i), ⟨⟨i, rfl⟩, hR⟩, rfl⟩

/-- The permutation equal to `σ` on the columns `i` with `σ i ∈ R` and to `τ` on the others.
The hypothesis `hC` says that `σ` and `τ` send the same columns into `R`. -/
private def dbarMix (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (hC : ∀ i, σ i ∈ R ↔ τ i ∈ R) : Equiv.Perm (Fin j) where
  toFun i := if σ i ∈ R then σ i else τ i
  invFun a := if a ∈ R then σ.symm a else τ.symm a
  left_inv i := by
    by_cases hs : σ i ∈ R
    · simp [hs]
    · have ht : τ i ∉ R := fun h => hs ((hC i).2 h)
      simp [hs, ht]
  right_inv a := by
    by_cases ha : a ∈ R
    · simp [ha]
    · have hc : σ (τ.symm a) ∉ R := fun h => ha (by simpa using (hC (τ.symm a)).1 h)
      simp [ha, hc]

/-- Values of `dbarMix`. -/
private lemma dbarMix_apply (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (hC : ∀ i, σ i ∈ R ↔ τ i ∈ R) (i : Fin j) :
    dbarMix R σ τ hC i = if σ i ∈ R then σ i else τ i := rfl

/-- Inverse of `dbarMix`. -/
private lemma dbarMix_symm_apply (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (hC : ∀ i, σ i ∈ R ↔ τ i ∈ R) (a : Fin j) :
    (dbarMix R σ τ hC).symm a = if a ∈ R then σ.symm a else τ.symm a := rfl

/-- The letter set of `dbarMix` is the mixed letter set. -/
private lemma dbarGraph_mix (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (hC : ∀ i, σ i ∈ R ↔ τ i ∈ R) :
    dbarGraph (dbarMix R σ τ hC) = (dbarGraph σ ∩ dbarRows R) ∪ (dbarGraph τ \ dbarRows R) := by
  ext ⟨a, i⟩
  simp only [mem_union, mem_inter, mem_sdiff, mem_dbarGraph, dbarRows, mem_filter, mem_univ,
    true_and, dbarMix_apply]
  by_cases hs : σ i ∈ R
  · have ht := (hC i).1 hs
    rw [if_pos hs]
    constructor
    · intro h
      exact Or.inl ⟨h, by rw [h]; exact hs⟩
    · rintro (⟨h, _⟩ | ⟨h, h'⟩)
      · exact h
      · exact absurd (by rw [h]; exact ht) h'
  · have ht : τ i ∉ R := fun h => hs ((hC i).2 h)
    rw [if_neg hs]
    constructor
    · intro h
      exact Or.inr ⟨h, by rw [h]; exact ht⟩
    · rintro (⟨h, h'⟩ | ⟨h, _⟩)
      · exact absurd (by rw [← h]; exact h') hs
      · exact h

/-- Sign bookkeeping: `ρ⁻¹ σ = τ⁻¹ ρ'` for the two mixed permutations. -/
private lemma dbarMix_inv_mul (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (hC : ∀ i, σ i ∈ R ↔ τ i ∈ R) :
    (dbarMix R σ τ hC)⁻¹ * σ = τ⁻¹ * dbarMix R τ σ (fun i => (hC i).symm) := by
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, dbarMix_symm_apply, dbarMix_apply]
  by_cases hs : σ i ∈ R
  · have ht := (hC i).1 hs
    simp [hs, ht]
  · have ht : τ i ∉ R := fun h => hs ((hC i).2 h)
    simp [hs, ht]

/-- Units of `ℤ`: from `a⁻¹ b = c⁻¹ d` follows `b c = a d`. -/
private lemma units_int_cross (a b c d : ℤˣ) (h : a⁻¹ * b = c⁻¹ * d) : b * c = a * d := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;>
    simp_all [Units.ext_iff]

theorem dbar_rows_mix (R : Finset (Fin j)) (σ τ : Equiv.Perm (Fin j))
    (h : dbarBlock (dbarGraph σ ∩ dbarRows R) = dbarBlock (dbarGraph τ ∩ dbarRows R)) :
    ∃ ρ ρ' : Equiv.Perm (Fin j),
      dbarGraph ρ = (dbarGraph σ ∩ dbarRows R) ∪ (dbarGraph τ \ dbarRows R) ∧
      dbarGraph ρ' = (dbarGraph τ ∩ dbarRows R) ∪ (dbarGraph σ \ dbarRows R) ∧
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) =
        ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) * ((Equiv.Perm.sign ρ' : ℤˣ) : ℤ) := by
  have hC : ∀ i, σ i ∈ R ↔ τ i ∈ R := by
    intro i
    rw [← mem_snd_dbarBlock_rows R σ i, ← mem_snd_dbarBlock_rows R τ i, h]
  refine ⟨dbarMix R σ τ hC, dbarMix R τ σ (fun i => (hC i).symm),
    dbarGraph_mix R σ τ hC, dbarGraph_mix R τ σ (fun i => (hC i).symm), ?_⟩
  have hs := congrArg Equiv.Perm.sign (dbarMix_inv_mul R σ τ hC)
  rw [map_mul, map_mul, map_inv, map_inv] at hs
  have key := units_int_cross _ _ _ _ hs
  rw [← Units.val_mul, ← Units.val_mul]
  exact congrArg Units.val key

end GwExponent.Algebra
