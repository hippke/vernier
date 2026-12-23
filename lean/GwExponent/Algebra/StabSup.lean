-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDefs

/-!
# The stability constant as a maximum (package `StabSup`)

Source: STABLE.md sect. 1, Definition (stability constant). `stabNum C j = sSup (stabVals C j)` is a maximum over finitely many norms.

Statements: `stab_vals_finite`, `stab_num_nonneg`, `stab_bound_num` (`StabBound C j (stabNum C j)`), `stab_num_le` (`StabBound C j T`,
`0 ≤ T` ⇒ `stabNum C j ≤ T`), `stab_bound_stabC` (for `σ_0 > 0`: every term `≤ Stab_j √(j!) σ_0`).

Proof plan. Finite: the two index sets are subsets of `range size ×ˢ range (j+1)` resp. `range size ×ˢ (range (j+1) ×ˢ range (j+1))`
(`Set.Finite.subset`, `Set.Finite.image`, `Set.finite_singleton`, `Set.Finite.union`). Nonempty (contains `0`), so
`le_csSup (Set.Finite.bddAbove _)` gives `stab_bound_num` and `stab_num_nonneg`; `csSup_le` gives `stab_num_le`
(all elements are `0` or norms bounded by `T`). `stab_bound_stabC`: `stabC * √(j!) σ_0 = stabNum` (`div_mul_cancel₀`, `√(j!) > 0`
by `Nat.factorial_pos`, `σ_0 > 0` by `Real.sqrt_pos`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `0` is one of the values entering the stability constant. -/
private lemma zero_mem_stabVals (C : Circuit ι) (j : ℕ) : (0 : ℝ) ∈ stabVals C j := by
  unfold stabVals
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton 0))

/-- A homogenised gate term norm `‖E(g, k)‖` (with `g < size`, `k ≤ j`) is one of the values. -/
private lemma eg_mem_stabVals (C : Circuit ι) (j g k : ℕ) (hg : g < C.size) (hk : k ≤ j) :
    tNorm (Eg C j g k) ∈ stabVals C j := by
  unfold stabVals
  exact Set.mem_union_left _ (Set.mem_union_right _ ⟨(g, k), ⟨hg, hk⟩, rfl⟩)

/-- A product-gate term norm `‖E(π; ka, kb)‖` (with `t < size`, `ka + kb ≤ j`) is one of the values. -/
private lemma epi_mem_stabVals (C : Circuit ι) (j t ka kb : ℕ) (ht : t < C.size) (hk : ka + kb ≤ j) :
    tNorm (Epi C j t ka kb) ∈ stabVals C j := by
  unfold stabVals
  exact Set.mem_union_right _ ⟨(t, ka, kb), ⟨ht, hk⟩, rfl⟩

theorem stab_vals_finite (C : Circuit ι) (j : ℕ) : (stabVals C j).Finite := by
  have h1 : {q : ℕ × ℕ | q.1 < C.size ∧ q.2 ≤ j}.Finite := by
    refine Set.Finite.subset (Finset.range C.size ×ˢ Finset.range (j + 1) : Finset (ℕ × ℕ)).finite_toSet ?_
    rintro ⟨g, k⟩ ⟨hg, hk⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨hg, by omega⟩
  have h2 : {q : ℕ × ℕ × ℕ | q.1 < C.size ∧ q.2.1 + q.2.2 ≤ j}.Finite := by
    refine Set.Finite.subset
      (Finset.range C.size ×ˢ (Finset.range (j + 1) ×ˢ Finset.range (j + 1)) : Finset (ℕ × ℕ × ℕ)).finite_toSet ?_
    rintro ⟨t, ka, kb⟩ ⟨ht, hk⟩
    dsimp only at ht hk
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨ht, by omega, by omega⟩
  unfold stabVals
  exact ((Set.finite_singleton 0).union (h1.image _)).union (h2.image _)

theorem stab_num_nonneg (C : Circuit ι) (j : ℕ) : 0 ≤ stabNum C j := by
  unfold stabNum
  exact le_csSup (stab_vals_finite C j).bddAbove (zero_mem_stabVals C j)

theorem stab_bound_num (C : Circuit ι) (j : ℕ) : StabBound C j (stabNum C j) := by
  have hbdd := (stab_vals_finite C j).bddAbove
  unfold StabBound stabNum
  refine ⟨fun g hg k hk => le_csSup hbdd (eg_mem_stabVals C j g k hg hk),
    fun t ht ka kb hk => le_csSup hbdd (epi_mem_stabVals C j t ka kb ht hk)⟩

theorem stab_num_le (C : Circuit ι) (j : ℕ) {T : ℝ} (hT : 0 ≤ T) (h : StabBound C j T) : stabNum C j ≤ T := by
  unfold StabBound at h
  obtain ⟨h1, h2⟩ := h
  unfold stabNum
  apply csSup_le ⟨0, zero_mem_stabVals C j⟩
  intro b hb
  unfold stabVals at hb
  rcases hb with ((hb | ⟨⟨g, k⟩, ⟨hg, hk⟩, rfl⟩) | ⟨⟨t, ka, kb⟩, ⟨ht, hk⟩, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hb]
    exact hT
  · exact h1 g hg k hk
  · exact h2 t ht ka kb hk

theorem stab_bound_stabC (C : Circuit ι) (j : ℕ) (hσ : 0 < nullVar (cubeFn C)) :
    StabBound C j (stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hs : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  have hab : Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) ≠ 0 := (mul_pos hf hs).ne'
  have key : stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) = stabNum C j := by
    unfold stabC
    calc stabNum C j / (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))
          * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))
        = stabNum C j / (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))
          * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by ring
      _ = stabNum C j := div_mul_cancel₀ _ hab
  rw [key]
  exact stab_bound_num C j

end GwExponent.Algebra
