-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtMatch
import GwExponent.Algebra.QtLinPrime

/-!
# Key step of Lemma E3: no common linear factor and a term with >= 3 factors is impossible (part `Qt`)

Source: QTERM.md sect. 1, proof of Lemma E3 (b), with `G = 1` (the common factor already divided out).

Statement: terms `w1, w2, w3` with `P1 + P2 + P3 = 0`, no nonzero linear form dividing all three, `1 ≤ m1` and `3 ≤ m2`: False.

Plan (write `P_t = qtProd w_t`).
1. `u := w1 ⟨0, _⟩`, `u ≠ 0` (`h1.1`); pick `x` with `u x ≠ 0` (`Function.ne_iff`). `hl1 : qtLin u ∣ P1` (`qtLin_dvd_prod`).
2. `¬ qtLin u ∣ P2`: else `qtLin u ∣ P3` by `qt_dvd_third hsum`, contradicting `hfree u`. Likewise `¬ qtLin u ∣ P3`
   (use `qt_dvd_third` with the sum rearranged, `by linear_combination hsum`).
3. `φ := qtSubst u x`. `φ P1 = 0`: `map_dvd φ hl1` and `qtSubst_self hux` give `0 ∣ φ P1` (`zero_dvd_iff`).
   Applying `φ` to `hsum` (`congrArg`, `map_add`, `map_zero`): `φ P2 = - φ P3`.
4. `φ P2 ≠ 0`, `φ P3 ≠ 0` (`qt_subst_prod_ne_zero` with step 2).
5. `qt_two_free h2 hm2 x` gives `i ≠ j` with `w2 i x = 0 = w2 j x`. For `a ∈ {w2 i, w2 j}`: `qtLin a ∣ P2` (`qtLin_dvd_prod`), so
   `qtLin a = φ (qtLin a) ∣ φ P2 = -φ P3` (`qtSubst_lin_of_eq_zero`, `map_dvd`), so `qtLin a ∣ φ P3` (`dvd_neg`).
   `¬ qtLin a ∣ P3` (else `qtLin a ∣ P1` by `qt_dvd_third`, contradicting `hfree a`).
   `qt_match hux (h2.1 _)` gives `j3` with `w3 j3 x ≠ 0` and `qtLin a ∣ qtLin v0`, `v0 := w3 j3 - (w3 j3 x / u x) • u`.
   The two indices `j3` obtained for `w2 i` and `w2 j` coincide (`qt_unique_letter h3`).
6. `v0 ≠ 0`: else the factor `j3` of `φ P3 = qtProd (fun i => ...)` (`qtSubst_prod`) is `qtLin 0 = 0` (`qtLin_zero`), so
   `φ P3 = 0` (`Finset.prod_eq_zero`), contradicting step 4.
7. `qtLin_dvd_lin` twice: `v0 = r • w2 i` and `v0 = r' • w2 j`; `qt_not_prop_disjoint h2 hij` closes.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

theorem qt_core_step {m1 m2 m3 : ℕ} {w1 : Fin m1 → σ → k} {w2 : Fin m2 → σ → k} {w3 : Fin m3 → σ → k}
    (h1 : QtTerm w1) (h2 : QtTerm w2) (h3 : QtTerm w3)
    (hsum : qtProd w1 + qtProd w2 + qtProd w3 = 0)
    (hfree : ∀ v : σ → k, v ≠ 0 →
      ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w2 ∧ qtLin v ∣ qtProd w3))
    (hm1 : 1 ≤ m1) (hm2 : 3 ≤ m2) : False := by
  -- step 1: a nonzero first factor `u` and a letter `x` with `u x ≠ 0`
  obtain ⟨u, hu0, hl1⟩ : ∃ u : σ → k, u ≠ 0 ∧ qtLin u ∣ qtProd w1 :=
    ⟨w1 ⟨0, hm1⟩, h1.1 _, qtLin_dvd_prod w1 _⟩
  obtain ⟨x, hux⟩ : ∃ x, u x ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hu0
    exact ⟨x, hx⟩
  -- step 2: `qtLin u` does not divide the third term
  have h3not : ¬ qtLin u ∣ qtProd w3 := fun h =>
    hfree u hu0 ⟨hl1, qt_dvd_third (a := qtProd w1) (b := qtProd w3) (c := qtProd w2)
      (by linear_combination hsum) hl1 h, h⟩
  -- step 3: eliminate `x` modulo `qtLin u`; `φ P1 = 0` and `φ P2 + φ P3 = 0`
  have hφ1 : qtSubst u x (qtProd w1) = 0 := by
    have h' := map_dvd (qtSubst u x) hl1
    rw [qtSubst_self hux] at h'
    exact zero_dvd_iff.mp h'
  have hφsum : qtSubst u x (qtProd w2) + qtSubst u x (qtProd w3) = 0 := by
    have h' := congrArg (qtSubst u x) hsum
    rw [map_add, map_add, map_zero, hφ1, zero_add] at h'
    exact h'
  have hneg : qtSubst u x (qtProd w2) = -qtSubst u x (qtProd w3) :=
    eq_neg_of_add_eq_zero_left hφsum
  -- step 4: the image of the third term is nonzero
  have hφ3 : qtSubst u x (qtProd w3) ≠ 0 := qt_subst_prod_ne_zero hux h3 h3not
  -- step 5: a factor `w2 t` through the letter `x` divides a factor `v` of the third term
  have hpart : ∀ t : Fin m2, w2 t x = 0 → ∃ j3 : Fin m3, w3 j3 x ≠ 0 ∧
      qtLin (w2 t) ∣ qtLin (w3 j3 - (w3 j3 x / u x) • u) := by
    intro t ht
    have ht0 : w2 t ≠ 0 := h2.1 t
    have hdP2 : qtLin (w2 t) ∣ qtProd w2 := qtLin_dvd_prod w2 t
    have hdφ2 : qtLin (w2 t) ∣ qtSubst u x (qtProd w2) := by
      have h' := map_dvd (qtSubst u x) hdP2
      rwa [qtSubst_lin_of_eq_zero hux ht] at h'
    have hdφ3 : qtLin (w2 t) ∣ qtSubst u x (qtProd w3) := by
      rw [hneg] at hdφ2
      exact dvd_neg.mp hdφ2
    have hn3 : ¬ qtLin (w2 t) ∣ qtProd w3 := fun h =>
      hfree (w2 t) ht0 ⟨qt_dvd_third (a := qtProd w2) (b := qtProd w3) (c := qtProd w1)
        (by linear_combination hsum) hdP2 h, hdP2, h⟩
    exact qt_match (w := w3) hux ht0 hdφ3 hn3
  -- step 6: the two factors through `x` in the second term meet the same factor of the third term
  obtain ⟨i, j, hij, hi, hj⟩ := qt_two_free h2 hm2 x
  obtain ⟨j3, hx3, hd3⟩ := hpart i hi
  obtain ⟨j3', hx3', hd3'⟩ := hpart j hj
  have hj3 : j3' = j3 := qt_unique_letter h3 hx3' hx3
  rw [hj3] at hd3'
  -- the common factor `v0` is nonzero, since its vanishing would make `φ P3` vanish
  have hv0 : w3 j3 - (w3 j3 x / u x) • u ≠ 0 := by
    intro h0
    have hzero : qtSubst u x (qtProd w3) = 0 := by
      rw [qtSubst_prod hux w3]
      unfold qtProd
      refine Finset.prod_eq_zero (Finset.mem_univ j3) ?_
      show qtLin (w3 j3 - (w3 j3 x / u x) • u) = 0
      rw [h0, qtLin_zero]
    exact hφ3 hzero
  -- step 7: `v0` is proportional to both `w2 i` and `w2 j`, which contradicts disjointness
  obtain ⟨r, hr⟩ := qtLin_dvd_lin (h2.1 i) hv0 hd3
  obtain ⟨r', hr'⟩ := qtLin_dvd_lin (h2.1 j) hv0 hd3'
  exact qt_not_prop_disjoint h2 hij hv0 hr hr'

end GwExponent.Algebra
