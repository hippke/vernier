-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtLinPrime

/-!
# Terms: nonvanishing, prime divisors, a divisor of two summands, letters (part `Qt`)

Source: QTERM.md sect. 1, Lemma E3 (a) and the first lines of the proof of (b).

Plan.
* `qt_dvd_third`: `c = -(a + b)` from `a + b + c = 0` (`eq_neg_of_add_eq_zero_right` / `linear_combination`), then
  `dvd_neg.mpr (dvd_add ha hb)`. Valid in any commutative ring.
* `qtProd_ne_zero`: `Finset.prod_ne_zero_iff` and `qtLin_ne_zero` (the factors are nonzero by `QtTerm`).
* `qt_prime_dvd_prod`: `Prime.dvd_finsetProd_iff` on `Finset.univ` (`qtProd` unfolds to `∏ i ∈ univ, qtLin (w i)`).
* `qtLin_dvd_prod`: `Finset.dvd_prod_of_mem _ (Finset.mem_univ i)`.
* `qt_two_free`: at most one factor contains a given letter, so for `3 ≤ m` there are two different indices `i ≠ j` with
  `w i x = 0` and `w j x = 0`. Proof: among the three indices `0, 1, 2 : Fin m` at most one has `w _ x ≠ 0` (if two had,
  `QtTerm` disjointness gives a contradiction); pick the other two by `by_cases` on `w 0 x = 0`, `w 1 x = 0`.
* `qt_unique_letter`: `by_contra hij`; `hw.2 i j hij x hi` contradicts `hj`.
* `qt_not_prop_disjoint`: pick `y` with `a y ≠ 0` (`Function.ne_iff`); then `b y = 0` (`hw.2 i j hij y`); evaluating
  `v = r • a`, `v = r' • b` at `y` (`congrFun`, `Pi.smul_apply`, `smul_eq_mul`) gives `r * a y = 0`, so `r = 0`
  (`mul_eq_zero`), so `v = 0` (`zero_smul`), contradicting `hv`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- If `a + b + c = 0` and `p` divides `a` and `b`, then `p` divides `c`. -/
theorem qt_dvd_third {R : Type*} [CommRing R] {p a b c : R} (hs : a + b + c = 0) (ha : p ∣ a) (hb : p ∣ b) :
    p ∣ c := by
  have hc : c = -(a + b) := by linear_combination hs
  rw [hc]
  exact dvd_neg.mpr (dvd_add ha hb)

/-- A term (product of nonzero linear forms, `QtTerm`) is nonzero. -/
theorem qtProd_ne_zero {m : ℕ} {w : Fin m → σ → k} (hw : QtTerm w) : qtProd w ≠ 0 := by
  unfold qtProd
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact qtLin_ne_zero (hw.1 i)

/-- A prime dividing a product of linear forms divides one of the factors. -/
theorem qt_prime_dvd_prod {m : ℕ} (w : Fin m → σ → k) {p : MvPolynomial σ k} (hp : Prime p)
    (h : p ∣ qtProd w) : ∃ i, p ∣ qtLin (w i) := by
  unfold qtProd at h
  obtain ⟨i, _, hi⟩ := (hp.dvd_finsetProd_iff _).mp h
  exact ⟨i, hi⟩

/-- Each linear factor of a term divides the term. -/
theorem qtLin_dvd_prod {m : ℕ} (w : Fin m → σ → k) (i : Fin m) : qtLin (w i) ∣ qtProd w := by
  unfold qtProd
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- For a term with at least three factors, every letter `x` is absent from two different factors. -/
theorem qt_two_free {m : ℕ} {w : Fin m → σ → k} (hw : QtTerm w) (hm : 3 ≤ m) (x : σ) :
    ∃ i j : Fin m, i ≠ j ∧ w i x = 0 ∧ w j x = 0 := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  have hab : a ≠ b := fun h => by
    have := congrArg Fin.val h
    simp [a, b] at this
  have hac : a ≠ c := fun h => by
    have := congrArg Fin.val h
    simp [a, c] at this
  have hbc : b ≠ c := fun h => by
    have := congrArg Fin.val h
    simp [b, c] at this
  by_cases h0 : w a x = 0
  · by_cases h1 : w b x = 0
    · exact ⟨a, b, hab, h0, h1⟩
    · by_cases h2 : w c x = 0
      · exact ⟨a, c, hac, h0, h2⟩
      · exact absurd (hw.2 b c hbc x h1) h2
  · by_cases h1 : w b x = 0
    · by_cases h2 : w c x = 0
      · exact ⟨b, c, hbc, h1, h2⟩
      · exact absurd (hw.2 a c hac x h0) h2
    · exact absurd (hw.2 a b hab x h0) h1

/-- A letter occurs in at most one factor of a term. -/
theorem qt_unique_letter {m : ℕ} {w : Fin m → σ → k} (hw : QtTerm w) {x : σ} {i j : Fin m}
    (hi : w i x ≠ 0) (hj : w j x ≠ 0) : i = j := by
  by_contra hij
  exact hj (hw.2 i j hij x hi)

/-- A nonzero vector cannot be a nonzero multiple of two factors of a term with different indices. -/
theorem qt_not_prop_disjoint {m : ℕ} {w : Fin m → σ → k} (hw : QtTerm w) {i j : Fin m} (hij : i ≠ j)
    {v : σ → k} (hv : v ≠ 0) {r r' : k} (hr : v = r • w i) (hr' : v = r' • w j) : False := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (hw.1 i)
  have hy' : w i y ≠ 0 := hy
  have hj0 : w j y = 0 := hw.2 i j hij y hy'
  have e1 : v y = r * w i y := by rw [hr, Pi.smul_apply, smul_eq_mul]
  have e2 : v y = 0 := by rw [hr', Pi.smul_apply, smul_eq_mul, hj0, mul_zero]
  have hr0 : r = 0 := by
    rcases mul_eq_zero.mp (e1.symm.trans e2) with h | h
    · exact h
    · exact absurd h hy'
  exact hv (by rw [hr, hr0, zero_smul])

end GwExponent.Algebra
