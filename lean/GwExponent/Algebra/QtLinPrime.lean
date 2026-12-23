-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtLinBasic

/-!
# Nonzero linear forms are prime in `MvPolynomial σ k` (part `Qt`)

Source: QTERM.md sect. 1, proof of Lemma E3 (a) ("the irreducible linear factors").

Plan. `qtLin_irreducible`: `Irreducible.mk` / `irreducible_iff`: not a unit (a unit of `MvPolynomial σ k` has total degree 0:
`MvPolynomial.isUnit_iff_eq_C_of_isReduced` or: `IsUnit f → f * g = 1 → totalDegree f + totalDegree g = 0` by
`totalDegree_mul_of_isDomain`, contradicting `qtLin_totalDegree = 1`). If `qtLin u = f * g` then `f, g ≠ 0` and
`f.totalDegree + g.totalDegree = 1`, so one of them has degree 0, hence is `C c` with `c ≠ 0` (`totalDegree_eq_zero_iff_eq_C`),
hence a unit (`isUnit_C`, `IsUnit.mk0`).
`qtLin_prime`: `Irreducible.prime` (the UFD `MvPolynomial σ k` is a `DecompositionMonoid`; the instance is found by `inferInstance`).

## `qtLin_dvd_lin`
Source: QTERM.md sect. 1, proof of Lemma E3 (b), last step ("all unchanged factors are proportional to b - mu l").

Plan for `qtLin_dvd_lin`: write `qtLin v = qtLin u * h`. `h ≠ 0` (else `qtLin v = 0`, contradicting `qtLin_ne_zero hv`).
`totalDegree_mul_of_isDomain` and `qtLin_totalDegree` give `1 = 1 + h.totalDegree`, so `h.totalDegree = 0` and
`h = C r` with `r = h.coeff 0` (`totalDegree_eq_zero_iff_eq_C`). Then `qtLin v = C r * qtLin u = qtLin (r • u)`
(`qtLin_smul`, `mul_comm`), and `qtLin_injective` gives `v = r • u`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- A nonzero linear form is not a unit: a unit has total degree `0`, while `qtLin u` has total degree `1`. -/
private theorem qtLin_not_isUnit {u : σ → k} (hu : u ≠ 0) : ¬ IsUnit (qtLin u) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_right_inv
  have hu0 : qtLin u ≠ 0 := qtLin_ne_zero hu
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hdeg := totalDegree_mul_of_isDomain hu0 hg0
  rw [hg, totalDegree_one, qtLin_totalDegree hu] at hdeg
  omega

omit [Fintype σ] [DecidableEq σ] in
/-- A nonzero polynomial of total degree `0` is a unit: it is a nonzero constant. -/
private theorem isUnit_of_totalDegree_zero {c : MvPolynomial σ k} (hc : c ≠ 0) (hc0 : c.totalDegree = 0) :
    IsUnit c := by
  rw [totalDegree_eq_zero_iff_eq_C] at hc0
  have hk : c.coeff 0 ≠ 0 := fun h => hc (by rw [hc0, h, map_zero])
  rw [hc0]
  exact (IsUnit.mk0 _ hk).map C

/-- `qtLin u` is irreducible for `u ≠ 0`: it is not a unit, and in a factorisation one factor has total degree `0`. -/
theorem qtLin_irreducible {u : σ → k} (hu : u ≠ 0) : Irreducible (qtLin u) := by
  refine ⟨qtLin_not_isUnit hu, fun a b hab => ?_⟩
  have ha : a ≠ 0 := by rintro rfl; exact qtLin_ne_zero hu (by simpa using hab)
  have hb : b ≠ 0 := by rintro rfl; exact qtLin_ne_zero hu (by simpa using hab)
  have hdeg := totalDegree_mul_of_isDomain ha hb
  rw [← hab, qtLin_totalDegree hu] at hdeg
  rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with h | h
  · exact Or.inl (isUnit_of_totalDegree_zero ha h)
  · exact Or.inr (isUnit_of_totalDegree_zero hb h)

theorem qtLin_prime {u : σ → k} (hu : u ≠ 0) : Prime (qtLin u) := by
  exact (qtLin_irreducible hu).prime

theorem qtLin_dvd_lin {u v : σ → k} (hu : u ≠ 0) (hv : v ≠ 0) (h : qtLin u ∣ qtLin v) :
    ∃ r : k, v = r • u := by
  obtain ⟨g, hg⟩ := h
  have hu0 : qtLin u ≠ 0 := qtLin_ne_zero hu
  have hg0 : g ≠ 0 := by rintro rfl; exact qtLin_ne_zero hv (by simpa using hg)
  have hdeg := totalDegree_mul_of_isDomain hu0 hg0
  rw [← hg, qtLin_totalDegree hv, qtLin_totalDegree hu] at hdeg
  have hg1 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hg1
  refine ⟨g.coeff 0, qtLin_injective ?_⟩
  rw [qtLin_smul, hg]
  conv_lhs => rw [hg1]
  exact mul_comm _ _

end GwExponent.Algebra
