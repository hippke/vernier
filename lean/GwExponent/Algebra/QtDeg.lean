-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.QtTermBasic

/-!
# The three terms of an exact identity have the same degree (part `Qt`)

Source: QTERM.md sect. 1, Lemma E3 (implicit: "terms of degree m"; the notes assume equal degrees, here it is derived).

Plan.
* `qtProd_isHomogeneous`: `IsHomogeneous.prod Finset.univ _ (fun _ => 1)` with `qtLin_isHomogeneous`; the degree
  `∑ i : Fin m, 1 = m` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul`, `mul_one`).
* `qt_deg_eq`: apply `homogeneousComponent n` (a linear map, `map_add`, `map_zero`) to `P1 + P2 + P3 = 0` for `n = m1, m2, m3`.
  `homogeneousComponent_of_mem` (membership in `homogeneousSubmodule` is `qtProd_isHomogeneous`, `mem_homogeneousSubmodule`)
  turns the component of `P_s` into `if n = m_s then P_s else 0`. Case analysis: if `m1 ≠ m2` and `m1 ≠ m3` the component
  `m1` gives `P1 = 0`, contradicting `qtProd_ne_zero`. So `m1 ∈ {m2, m3}`, likewise `m2 ∈ {m1, m3}`, `m3 ∈ {m1, m2}`; if exactly two
  agree, the component at the third degree isolates the third term (= 0, contradiction). `omega` after collecting the cases.
-/

open MvPolynomial

namespace GwExponent.Algebra

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-- A product of `m` linear forms is homogeneous of degree `m`. -/
theorem qtProd_isHomogeneous {m : ℕ} (w : Fin m → σ → k) : (qtProd w).IsHomogeneous m := by
  unfold qtProd
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin m)) (fun i => qtLin (w i)) (fun _ => 1)
    (fun i _ => qtLin_isHomogeneous (w i))
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using h

omit [Fintype σ] [DecidableEq σ] in
/-- Taking the homogeneous component of degree `n` of a homogeneous polynomial of degree `d`:
it is the polynomial itself if `n = d` and zero otherwise. -/
private theorem homComp_of_isHom {d n : ℕ} {p : MvPolynomial σ k} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent n p = if n = d then p else 0 :=
  MvPolynomial.homogeneousComponent_of_mem hp

theorem qt_deg_eq {m1 m2 m3 : ℕ} {w1 : Fin m1 → σ → k} {w2 : Fin m2 → σ → k} {w3 : Fin m3 → σ → k}
    (h1 : QtTerm w1) (h2 : QtTerm w2) (h3 : QtTerm w3)
    (hsum : qtProd w1 + qtProd w2 + qtProd w3 = 0) : m1 = m2 ∧ m2 = m3 := by
  -- the degree-`n` component of the identity, for every `n`
  have key : ∀ n : ℕ, (if n = m1 then qtProd w1 else 0) + (if n = m2 then qtProd w2 else 0)
      + (if n = m3 then qtProd w3 else 0) = 0 := by
    intro n
    have hc := congrArg (MvPolynomial.homogeneousComponent (σ := σ) (R := k) n) hsum
    rw [map_add, map_add, map_zero, homComp_of_isHom (qtProd_isHomogeneous w1),
      homComp_of_isHom (qtProd_isHomogeneous w2), homComp_of_isHom (qtProd_isHomogeneous w3)] at hc
    exact hc
  have n1 := qtProd_ne_zero h1
  have n2 := qtProd_ne_zero h2
  have n3 := qtProd_ne_zero h3
  have k1 := key m1
  have k2 := key m2
  have k3 := key m3
  by_cases e12 : m1 = m2 <;> by_cases e13 : m1 = m3 <;> by_cases e23 : m2 = m3
  · exact ⟨e12, e23⟩
  · omega
  · omega
  · -- m1 = m2, m3 different: the component at m3 is P3 alone
    subst e12
    simp [Ne.symm e23] at k3
    exact absurd k3 n3
  · omega
  · -- m1 = m3, m2 different: the component at m2 is P2 alone
    subst e13
    simp [Ne.symm e12] at k2
    exact absurd k2 n2
  · -- m2 = m3, m1 different: the component at m1 is P1 alone
    simp [e12, e13] at k1
    exact absurd k1 n1
  · -- all three different: the component at m1 is P1 alone
    simp [e12, e13] at k1
    exact absurd k1 n1

end GwExponent.Algebra
