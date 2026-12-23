-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrOpd
import GwExponent.Algebra.CircPolyHom

/-!
# Structured circuits compute multilinear polynomials at every gate (package `StrML`)

SPLIT.md Cor 1: "H1 holds because syntactic multilinearity gives a multilinear output". In the semantic form: if every
pair of nonempty letter sets carried by the two operands of a product gate is disjoint, then every gate polynomial is
multilinear (induction over the gates).

Proof plan.
- `sqVal_eq_coeff`: `Interp.val_map polyI sqI (fun p T => p.coeff (sqMono T))` exactly as in `coeff_toPoly`
  (CircPolyHom: `coeff_sqMono_mul`, `coeff_sqMono_X`, `coeff_sqMono_C`). Same for operands (`sqOpd_eq_coeff`, with `pre_map`).
- `gate_ML`: strong induction on `g`; `g ≥ size`: value `0`. add: `IsML` closed under `+` (support of a sum ⊆ union,
  `MvPolynomial.support_add`). mul with ML operands `p, q`: write `p = ∑_{S} p_S X^S`, `q = ∑_T q_T X^T` over squarefree
  monomials (`MvPolynomial.as_sum`, ML ⇒ every monomial is `sqMono` of its support); `p q = ∑ p_S q_T X^S X^T`; a term with
  `S ∩ T ≠ ∅` and `p_S q_T ≠ 0` has `S, T` nonempty, so `Structured` (with `sqOpd_eq_coeff`) forces `Disjoint S T`: a
  contradiction. Hence every monomial in the support of `p q` lies in `{X^S X^T : S ∩ T = ∅}` = squarefree
  (`MvPolynomial.support_mul` ⊆ sums of supports).
- `out_ML`: cases on `C.out` (`var`: `X i`; `const`: `C c`; `gate k`: `gate_ML`, invalid reference: `0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The zero polynomial is multilinear. -/
private theorem isML_zero : IsML (0 : MvPolynomial ι ℝ) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  simp at hm

/-- A sum of multilinear polynomials is multilinear (the support of a sum lies in the union of the supports). -/
private theorem isML_add {p q : MvPolynomial ι ℝ} (hp : IsML p) (hq : IsML q) : IsML (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

/-- A variable is multilinear. -/
private theorem isML_X (i : ι) : IsML (MvPolynomial.X i : MvPolynomial ι ℝ) := by
  intro m hm j
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- A constant is multilinear. -/
private theorem isML_C (c : ℝ) : IsML (MvPolynomial.C c : MvPolynomial ι ℝ) := by
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h
    simp
  · exact absurd rfl hm

/-- Every operand read at position `t` is multilinear when all earlier gates `k < t` are. -/
private theorem isML_opd (gs : List (Gate ι)) (t : ℕ) (hind : ∀ k < t, IsML (polyI.val gs k))
    (o : Opd ι) : IsML (polyI.opd (polyI.pre gs t) o) := by
  cases o with
  | var i => exact isML_X i
  | const c => exact isML_C c
  | gate k =>
    rw [Interp.opd_pre_gate polyI gs t k]
    split_ifs with h
    · exact hind k h
    · exact isML_zero

/-- A multilinear exponent vector is the squarefree monomial on its own support. -/
private theorem sqMono_support_of_ML (m : ι →₀ ℕ) (hm : ∀ j, m j ≤ 1) : sqMono m.support = m := by
  ext j
  rw [sqMono_apply]
  have := hm j
  by_cases h : j ∈ m.support
  · rw [if_pos h]
    rw [Finsupp.mem_support_iff] at h
    omega
  · rw [if_neg h]
    rw [Finsupp.mem_support_iff] at h
    omega

/-- Product of two multilinear polynomials is multilinear when every two nonempty letter sets carried by the
factors (nonzero squarefree coefficients) are disjoint: a monomial `X^S X^T` with `i ∈ S ∩ T` would be a square. -/
private theorem isML_mul_of_disj {p q : MvPolynomial ι ℝ} (hp : IsML p) (hq : IsML q)
    (hdisj : ∀ S T : Finset ι, p.coeff (sqMono S) ≠ 0 → q.coeff (sqMono T) ≠ 0 →
      S.Nonempty → T.Nonempty → Disjoint S T) :
    IsML (p * q) := by
  intro m hm i
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [Finsupp.add_apply]
  by_contra hlt
  have h1 := hp m1 hm1 i
  have h2 := hq m2 hm2 i
  have hi1 : i ∈ m1.support := Finsupp.mem_support_iff.mpr (by omega)
  have hi2 : i ∈ m2.support := Finsupp.mem_support_iff.mpr (by omega)
  have hc1 : p.coeff (sqMono m1.support) ≠ 0 := by
    rw [sqMono_support_of_ML m1 (hp m1 hm1)]
    exact MvPolynomial.mem_support_iff.mp hm1
  have hc2 : q.coeff (sqMono m2.support) ≠ 0 := by
    rw [sqMono_support_of_ML m2 (hq m2 hm2)]
    exact MvPolynomial.mem_support_iff.mp hm2
  exact Finset.disjoint_left.mp (hdisj _ _ hc1 hc2 ⟨i, hi1⟩ ⟨i, hi2⟩) hi1 hi2

theorem sqVal_eq_coeff (C : Circuit ι) (g : ℕ) (S : Finset ι) :
    sqVal C g S = (polyI.val C.gates g).coeff (sqMono S) := by
  have h := Interp.val_map polyI sqI (fun p T => p.coeff (sqMono T))
    (fun a b => funext fun T => MvPolynomial.coeff_add _ _ _)
    (fun a b => funext fun T => coeff_sqMono_mul a b T)
    (fun i => funext fun T => coeff_sqMono_X i T)
    (fun c => funext fun T => coeff_sqMono_C c T)
    (funext fun T => by simp [polyI, sqI]) C.gates g
  exact congrFun h S

theorem sqOpd_eq_coeff (C : Circuit ι) (t : ℕ) (o : Opd ι) (S : Finset ι) :
    sqOpd C t o S = (polyI.opd (polyI.pre C.gates t) o).coeff (sqMono S) := by
  unfold sqOpd
  cases o with
  | var i => exact (coeff_sqMono_X i S).symm
  | const c => exact (coeff_sqMono_C c S).symm
  | gate k =>
    rw [Interp.opd_pre_gate sqI C.gates t k, Interp.opd_pre_gate polyI C.gates t k]
    split_ifs with h
    · exact sqVal_eq_coeff C k S
    · simp [polyI, sqI]

theorem gate_ML {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) (g : ℕ) :
    IsML (polyI.val C.gates g) := by
  refine Nat.strong_induction_on g ?_
  intro g ih
  by_cases hg : C.gates.length ≤ g
  · rw [Interp.val_of_le polyI C.gates hg]
    exact isML_zero
  · have hlt : g < C.gates.length := by omega
    have hind : ∀ k < g, IsML (polyI.val C.gates k) := fun k hk => ih k hk
    cases hgate : C.gates[g] with
    | add a b =>
      have hv : polyI.val C.gates g =
          polyI.opd (polyI.pre C.gates g) a + polyI.opd (polyI.pre C.gates g) b := by
        rw [Interp.val_eq_step polyI C.gates hlt, hgate]
        rfl
      rw [hv]
      exact isML_add (isML_opd C.gates g hind a) (isML_opd C.gates g hind b)
    | mul a b =>
      have hv : polyI.val C.gates g =
          polyI.opd (polyI.pre C.gates g) a * polyI.opd (polyI.pre C.gates g) b := by
        rw [Interp.val_eq_step polyI C.gates hlt, hgate]
        rfl
      rw [hv]
      have hmulg : C.gates[g]? = some (Gate.mul a b) := by
        rw [List.getElem?_eq_getElem hlt, hgate]
      apply isML_mul_of_disj (isML_opd C.gates g hind a) (isML_opd C.gates g hind b)
      intro S T h1 h2 hS' hT'
      have e1 : sqOpd C g a S ≠ 0 := by
        rw [sqOpd_eq_coeff]
        exact h1
      have e2 : sqOpd C g b T ≠ 0 := by
        rw [sqOpd_eq_coeff]
        exact h2
      exact (hS.2 g a b hmulg S T hS' hT' e1 e2).1

theorem out_ML {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) : IsML (toPoly C) := by
  exact isML_opd C.gates C.gates.length (fun k _ => gate_ML hS k) C.out

end GwExponent.Algebra
