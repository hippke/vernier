-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwExponent.Algebra.NegCoeff
import GwExponent.Algebra.NegNorm
import GwExponent.Algebra.NegRank

/-!
# Part `Neg`, package 6: the distance bound of Thm CE (c)

Source: `LSH3.md` sect. 1, Thm CE (c).
For every exact configuration `Q₁ + Q₂ + Q₃ = 0` with `Q_t` a term along `π_t`: `‖P₁ - Q₁‖ ≥ min(η, s)`.
(The notes' bound `dist ≥ ‖P₁ - Q₁‖` with `dist = ∑_t ‖P_t - Q_t‖` is then immediate; we freeze the `t = 1` summand.)

Plan.
* `neg_ev_coeff_zero`: the monomial `e v = negMon 1 3`: in `Q₂` it vanishes (`1, 3 ∈ negPi2`: `neg_along_coeff_same`),
  in `Q₃` it vanishes (`1, 3 ∉ negPi3`); take `coeff (negMon 1 3)` of `h0` (`congrArg`, `coeff_add`, `coeff_zero`) to get it `0` in `Q₁`.
* `neg_six_inj`: `intro k l h; fin_cases k <;> fin_cases l <;> simp_all [negMon_eq_iff]` (each `negMon_eq_iff` needs `i ≠ j`, by `decide`);
  fallback: evaluate both sides at the letters with `negMon_apply`.
* `neg_dist`: obtain `⟨a, b, ha, hb, rfl⟩ := h1`. By `neg_ev_coeff_zero` and `neg_along_coeff_cross` (`1 ∈ negPi1`, `3 ∉ negPi1`): `a 1 * b 3 = 0`.
  `negNormSq_ge_fin (negP1 η s - qtLin a * qtLin b) negSix neg_six_inj`; expand the six coefficients with `coeff_sub`,
  `negP1` + `neg_coeff_qtLin_mul` (pairs `(0,2),(0,3),(1,2),(1,3),(4,2),(4,3)`, all `i ≠ j`) and `neg_along_coeff_cross` for the competitor;
  `Fin.sum_univ_six`, `simp` the vector entries; the sum is exactly the right side of `neg_rank_one hη hs (a 0) (a 1) (a 4) (b 2) (b 3)`.
  So `min η s ^ 2 ≤ negNormSq (P₁ - Q₁)`; conclude with `Real.le_sqrt (le_min hη hs)` (or `Real.sqrt_le_sqrt` + `Real.sqrt_sq`).
-/

open MvPolynomial

namespace GwExponent.Algebra

/-- The six monomials `r c`, `r ∈ {g, e, w}`, `c ∈ {u, v}` (the coefficient matrix of a term along `π₁`). -/
noncomputable def negSix : Fin 6 → (Fin 5 →₀ ℕ) :=
  ![negMon 0 2, negMon 0 3, negMon 1 2, negMon 1 3, negMon 4 2, negMon 4 3]

/-- The six monomials of `negSix` are pairwise distinct. -/
theorem neg_six_inj : Function.Injective negSix := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [negSix, negMon_eq_iff]

theorem neg_ev_coeff_zero {Q₁ Q₂ Q₃ : MvPolynomial (Fin 5) ℝ} (h2 : NegAlong negPi2 Q₂) (h3 : NegAlong negPi3 Q₃)
    (h0 : Q₁ + Q₂ + Q₃ = 0) : Q₁.coeff (negMon 1 3) = 0 := by
  -- the monomial `e v` is invisible to `Q₂` (`1, 3 ∈ π₂`) and to `Q₃` (`1, 3 ∉ π₃`)
  have hQ2 := neg_along_coeff_same h2 (i := 1) (j := 3) (by decide)
    (Or.inl ⟨by simp [negPi2], by simp [negPi2]⟩)
  have hQ3 := neg_along_coeff_same h3 (i := 1) (j := 3) (by decide)
    (Or.inr ⟨by simp [negPi3], by simp [negPi3]⟩)
  have h : (Q₁ + Q₂ + Q₃).coeff (negMon 1 3) = 0 := by
    rw [h0, MvPolynomial.coeff_zero]
    simp
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, hQ2, hQ3] at h
  linarith

theorem neg_dist {η s : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) {Q₁ Q₂ Q₃ : MvPolynomial (Fin 5) ℝ}
    (h1 : NegAlong negPi1 Q₁) (h2 : NegAlong negPi2 Q₂) (h3 : NegAlong negPi3 Q₃) (h0 : Q₁ + Q₂ + Q₃ = 0) :
    min η s ≤ negNorm (negP1 η s - Q₁) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h1
  -- the cross monomial `e v` of the competitor vanishes
  have h13 := neg_ev_coeff_zero h2 h3 h0
  rw [neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1])] at h13
  -- the six coefficients of `P₁ - Q₁` along `negSix`
  have c0 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 0 2) = 1 - a 0 * b 2 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (0 : Fin 5) ≠ 2)]
    simp
  have c1 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 0 3) = s - a 0 * b 3 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (0 : Fin 5) ≠ 3)]
    simp
  have c2 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 1 2) = η - a 1 * b 2 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (1 : Fin 5) ≠ 2)]
    simp
  have c3 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 1 3) = η * s - a 1 * b 3 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (1 : Fin 5) ≠ 3)]
    simp
  have c4 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 4 2) = 0 - a 4 * b 2 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (4 : Fin 5) ≠ 2)]
    simp
  have c5 : (negP1 η s - qtLin a * qtLin b).coeff (negMon 4 3) = 0 - a 4 * b 3 := by
    rw [MvPolynomial.coeff_sub, neg_along_coeff_cross a b ha (by simp [negPi1]) (by simp [negPi1]),
      negP1, neg_coeff_qtLin_mul _ _ (by decide : (4 : Fin 5) ≠ 3)]
    simp
  have hsum : ∑ k, (negP1 η s - qtLin a * qtLin b).coeff (negSix k) ^ 2 =
      (1 - a 0 * b 2) ^ 2 + (s - a 0 * b 3) ^ 2 + (η - a 1 * b 2) ^ 2 + (η * s - a 1 * b 3) ^ 2
        + (0 - a 4 * b 2) ^ 2 + (0 - a 4 * b 3) ^ 2 := by
    have e0 : negSix 0 = negMon 0 2 := rfl
    have e1 : negSix 1 = negMon 0 3 := rfl
    have e2 : negSix 2 = negMon 1 2 := rfl
    have e3 : negSix 3 = negMon 1 3 := rfl
    have e4 : negSix 4 = negMon 4 2 := rfl
    have e5 : negSix 5 = negMon 4 3 := rfl
    rw [Fin.sum_univ_six, e0, e1, e2, e3, e4, e5, c0, c1, c2, c3, c4, c5]
  have hr := neg_rank_one hη hs (a 0) (a 1) (a 4) (b 2) (b 3) h13
  have key : min η s ^ 2 ≤ negNormSq (negP1 η s - qtLin a * qtLin b) := by
    have hf := negNormSq_ge_fin (negP1 η s - qtLin a * qtLin b) negSix neg_six_inj
    rw [hsum] at hf
    linarith
  calc min η s = Real.sqrt (min η s ^ 2) := (Real.sqrt_sq (le_min hη hs)).symm
    _ ≤ Real.sqrt (negNormSq (negP1 η s - qtLin a * qtLin b)) := Real.sqrt_le_sqrt key
    _ = negNorm (negP1 η s - qtLin a * qtLin b) := rfl

end GwExponent.Algebra
