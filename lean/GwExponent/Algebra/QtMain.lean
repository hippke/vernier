-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtCore
import GwExponent.Algebra.QtDeg
import GwExponent.Algebra.QtQuadSharp
import GwExponent.Algebra.QtW1

/-!
# Lemma E3: exact three-term identities of multilinear products of linear forms have degree <= 2 cores (part `Qt`)

Source: `QTERM.md` sect. 1 (Lemma E3) and sect. 6 item 1 (`QTerm.exact3_core`).

Headline `qt_exact3_core` (any field `k`, finite letter set `σ`): if `P1 + P2 + P3 = 0` where each `P_t` is a product of nonzero
linear forms with pairwise disjoint supports (`QtTerm`), and no nonzero linear form divides all three, then every term has at most
2 factors. (The general case of Lemma E3, "P_t = G R_t with G the common factor", reduces to this after dividing by the common
linear factors; that reduction is NOT formalised here, see the report.)

`qt_exact3_pairwise`: under the same hypotheses no nonzero linear form divides two of the terms (Lemma E3 (a), coprimality of cores).
`qt_exact3_sharp`: the quadratic identity `(x1+x2)(x3+x4) - (x1+x3)(x2+x4) - (x1-x4)(x3-x2) = 0` satisfies all hypotheses with
`m = 2` in every field (non-vacuity; the bound 2 is attained).
`qt_main_walsh_det` (SIGNDET.md Lemma W1): the Walsh coefficient at `S` of the sign Hankel determinant `x ↦ det (sgn x_(a+b))`
is the signed count of permutations whose odd-multiplicity anti-diagonal set is `S`.

Plan.
* `qt_exact3_core`: `qt_deg_eq` gives `m1 = m2 = m3 =: m`; if `3 ≤ m`, `qt_core_step` (with `1 ≤ m1`) gives False; `omega`.
* `qt_exact3_pairwise`: `qt_dvd_third` with the sum in the three rotations (`linear_combination hsum`) and `hfree`.
* `qt_main_walsh_det`: `qt_walsh_det_signHankel d S` (Lemma W1 of SIGNDET.md, package `QtW1`).
* `qt_exact3_sharp`: `⟨qtQ1, qtQ2, qtQ3, qt_quad_term1, qt_quad_term2, qt_quad_term3, qt_quad_sum, qt_quad_free⟩`.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

theorem qt_exact3_core {m1 m2 m3 : ℕ} {w1 : Fin m1 → σ → k} {w2 : Fin m2 → σ → k} {w3 : Fin m3 → σ → k}
    (h1 : QtTerm w1) (h2 : QtTerm w2) (h3 : QtTerm w3)
    (hsum : qtProd w1 + qtProd w2 + qtProd w3 = 0)
    (hfree : ∀ v : σ → k, v ≠ 0 →
      ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w2 ∧ qtLin v ∣ qtProd w3)) :
    m1 = m2 ∧ m2 = m3 ∧ m1 ≤ 2 := by
  obtain ⟨e12, e23⟩ := qt_deg_eq h1 h2 h3 hsum
  refine ⟨e12, e23, ?_⟩
  by_contra hlt
  exact qt_core_step h1 h2 h3 hsum hfree (by omega) (by omega)

theorem qt_exact3_pairwise {m1 m2 m3 : ℕ} {w1 : Fin m1 → σ → k} {w2 : Fin m2 → σ → k} {w3 : Fin m3 → σ → k}
    (hsum : qtProd w1 + qtProd w2 + qtProd w3 = 0)
    (hfree : ∀ v : σ → k, v ≠ 0 →
      ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w2 ∧ qtLin v ∣ qtProd w3)) (v : σ → k) (hv : v ≠ 0) :
    ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w2) ∧ ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w3) ∧
      ¬ (qtLin v ∣ qtProd w2 ∧ qtLin v ∣ qtProd w3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hfree v hv ⟨h.1, h.2, qt_dvd_third hsum h.1 h.2⟩
  · have h2 : qtLin v ∣ qtProd w2 :=
      qt_dvd_third (a := qtProd w1) (b := qtProd w3) (c := qtProd w2) (by linear_combination hsum) h.1 h.2
    exact hfree v hv ⟨h.1, h2, h.2⟩
  · have h1 : qtLin v ∣ qtProd w1 :=
      qt_dvd_third (a := qtProd w2) (b := qtProd w3) (c := qtProd w1) (by linear_combination hsum) h.1 h.2
    exact hfree v hv ⟨h1, h.1, h.2⟩

theorem qt_exact3_sharp :
    ∃ w1 w2 w3 : Fin 2 → Fin 4 → k, QtTerm w1 ∧ QtTerm w2 ∧ QtTerm w3 ∧
      qtProd w1 + qtProd w2 + qtProd w3 = 0 ∧
      ∀ v : Fin 4 → k, v ≠ 0 →
        ¬ (qtLin v ∣ qtProd w1 ∧ qtLin v ∣ qtProd w2 ∧ qtLin v ∣ qtProd w3) := by
  exact ⟨qtQ1, qtQ2, qtQ3, qt_quad_term1, qt_quad_term2, qt_quad_term3, qt_quad_sum, qt_quad_free⟩

theorem qt_main_walsh_det (d : ℕ) (S : Finset (Fin (2 * d - 1))) :
    walsh (fun x => (qtSignHankel d x).det) S =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => qtOddSet d σ = S), (Equiv.Perm.sign σ : ℝ) := by
  exact qt_walsh_det_signHankel d S

end GwExponent.Algebra
