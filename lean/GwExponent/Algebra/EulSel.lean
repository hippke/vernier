-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs

/-!
# The three choices of `S_1(π)` (package `EulSel`, CONJS Thm 1' (ii))

Source: CONJS.md Thm 1': `S_1(π) ∈ {π, a, b}`; the Euler term factors as `Pol(S_1) ⊗ (complement)`.

Statements.
* `eul_sel_mul`: `selF · selG = balTerm C j t (da t) (db t)`.
* `eul_selK_le`: `da t + db t ≤ j ⇒ selK ≤ j`.
* `eul_selF_hom`: `selF` is homogeneous of degree `selK` (no hypothesis: homogeneous components).
* `eul_selG_hom`: `da t + db t ≤ j ⇒ selG` is homogeneous of degree `j - selK`.
* `eul_mem_eulSet`: `t ∈ eulSet C j da db ⇒ t < size ∧ da t + db t ≤ j`.

Proof plan. Unfold `selF selG selK balTerm`; `cases h : mulOps C t` (`none`: `0 * 0 = 0`, `isHomogeneous_zero`);
`split_ifs` and `ring` for `eul_sel_mul`. Homogeneity: `MvPolynomial.homogeneousComponent_isHomogeneous`, `IsHomogeneous.mul`,
degrees by `omega` (`da + (j - da - db) = j - db` etc. under `da + db ≤ j`). `eul_mem_eulSet`: `Finset.mem_filter`,
`balSet` filter (`q.1 + q.2 ≤ j`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The three selector values give the same product: `selF · selG = balTerm`. -/
theorem eul_sel_mul (C : Circuit ι) (j : ℕ) (da db : ℕ → ℕ) (s : ℕ → Fin 3) (t : ℕ) :
    selF C da db s t * selG C j da db s t = balTerm C j t (da t) (db t) := by
  unfold selF selG balTerm
  rcases hm : mulOps C t with _ | ⟨a, b⟩
  · simp
  · split_ifs <;> ring

/-- The selected degree is at most `j` when the balanced condition `da + db ≤ j` holds. -/
theorem eul_selK_le {j : ℕ} (da db : ℕ → ℕ) (s : ℕ → Fin 3) {t : ℕ} (h : da t + db t ≤ j) :
    selK da db s t ≤ j := by
  unfold selK
  split_ifs <;> omega

/-- `selF` is homogeneous of degree `selK` (a product of homogeneous components). -/
theorem eul_selF_hom (C : Circuit ι) (da db : ℕ → ℕ) (s : ℕ → Fin 3) (t : ℕ) :
    (selF C da db s t).IsHomogeneous (selK da db s t) := by
  unfold selF selK
  rcases hm : mulOps C t with _ | ⟨a, b⟩
  · simp only []
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · split_ifs
    · exact (MvPolynomial.homogeneousComponent_isHomogeneous _ _).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    · exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    · exact MvPolynomial.homogeneousComponent_isHomogeneous _ _

/-- `selG` is homogeneous of degree `j - selK` under `da + db ≤ j`. -/
theorem eul_selG_hom (C : Circuit ι) (j : ℕ) (da db : ℕ → ℕ) (s : ℕ → Fin 3) {t : ℕ} (h : da t + db t ≤ j) :
    (selG C j da db s t).IsHomogeneous (j - selK da db s t) := by
  unfold selG selK
  rcases hm : mulOps C t with _ | ⟨a, b⟩
  · simp only []
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · split_ifs with h0 h1
    · rw [show j - da t - db t = j - (da t + db t) by omega]
      exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    · have hh := (MvPolynomial.homogeneousComponent_isHomogeneous (db t) (opdP C t b)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (j - da t - db t) (ctx C t))
      rw [show db t + (j - da t - db t) = j - da t by omega] at hh
      exact hh
    · have hh := (MvPolynomial.homogeneousComponent_isHomogeneous (da t) (opdP C t a)).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous (j - da t - db t) (ctx C t))
      rw [show da t + (j - da t - db t) = j - db t by omega] at hh
      exact hh

/-- Membership in `eulSet` gives `t < size` and `da t + db t ≤ j` (from the `balSet` filter). -/
theorem eul_mem_eulSet (C : Circuit ι) {j : ℕ} (da db : ℕ → ℕ) {t : ℕ} (ht : t ∈ eulSet C j da db) :
    t < C.size ∧ da t + db t ≤ j := by
  simp only [eulSet, Finset.mem_filter, Finset.mem_range] at ht
  obtain ⟨hlt, _, hbal⟩ := ht
  simp only [balSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hbal
  exact ⟨hlt, by omega⟩

end GwExponent.Algebra
