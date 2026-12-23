-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtTermBasic
import GwExponent.Algebra.QtSubst

/-!
# Factor matching modulo a form (part `Qt`)

Source: QTERM.md sect. 1, proof of Lemma E3 (b): "Neither side vanishes" and "each unchanged factor a' of R_2 is associate to
a factor of R_3|_(l=0): to an unchanged b' (impossible ...) or to b - mu l".

Plan.
* `qt_subst_prod_ne_zero`: `qtSubst_prod`; `Finset.prod_ne_zero_iff`; if the factor `qtLin (w i - c • u)` vanished then
  `w i = c • u` (`qtLin_injective`/`qtLin_zero`, `sub_eq_zero`), so `qtLin (w i) = C c * qtLin u` (`qtLin_smul`), hence
  `qtLin u ∣ qtLin (w i) ∣ qtProd w` (`Dvd.intro_left`, `qtLin_dvd_prod`), contradicting `hn`.
* `qt_match`: rewrite `h` with `qtSubst_prod`; `qt_prime_dvd_prod _ (qtLin_prime hv)` gives `j` with
  `qtLin v ∣ qtLin (w j - (w j x / u x) • u)`. If `w j x = 0` the vector is `w j` (`zero_div`, `zero_smul`, `sub_zero`), so
  `qtLin v ∣ qtLin (w j) ∣ qtProd w` (`dvd_trans`, `qtLin_dvd_prod`), contradicting `hn`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- Substituting into a product whose factors avoid `qtLin u` keeps it nonzero: a vanishing substituted factor
forces `w i = c • u`, which makes `qtLin u ∣ qtLin (w i) ∣ qtProd w`. -/
theorem qt_subst_prod_ne_zero {u : σ → k} {x : σ} (hux : u x ≠ 0) {m : ℕ} {w : Fin m → σ → k}
    (hw : QtTerm w) (hn : ¬ qtLin u ∣ qtProd w) : qtSubst u x (qtProd w) ≠ 0 := by
  rw [qtSubst_prod hux]
  unfold qtProd
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  have h1 : w i - (w i x / u x) • u = 0 := qtLin_injective (h0.trans qtLin_zero.symm)
  have h2 : w i = (w i x / u x) • u := sub_eq_zero.mp h1
  have h3 : C (w i x / u x) * qtLin u = qtLin (w i) := by
    have h4 := qtLin_smul (w i x / u x) u
    rw [← h2] at h4
    exact h4.symm
  exact hn (dvd_trans (Dvd.intro_left _ h3) (qtLin_dvd_prod w i))

/-- A prime linear form dividing the substituted product divides one of the substituted factors; if that factor
has no `x`-letter it is the original `w j`, which would contradict `hn`. -/
theorem qt_match {u v : σ → k} {x : σ} (hux : u x ≠ 0) (hv : v ≠ 0) {m : ℕ} {w : Fin m → σ → k}
    (h : qtLin v ∣ qtSubst u x (qtProd w)) (hn : ¬ qtLin v ∣ qtProd w) :
    ∃ j, w j x ≠ 0 ∧ qtLin v ∣ qtLin (w j - (w j x / u x) • u) := by
  rw [qtSubst_prod hux] at h
  obtain ⟨j, hj⟩ := qt_prime_dvd_prod _ (qtLin_prime hv) h
  refine ⟨j, ?_, hj⟩
  intro hwx
  apply hn
  refine dvd_trans ?_ (qtLin_dvd_prod w j)
  simpa [hwx] using hj

end GwExponent.Algebra
