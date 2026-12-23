-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDefs
import GwExponent.Algebra.SpinePolHom
import GwExponent.Algebra.CircBGradHom

/-!
# Homogeneous components and polarisation (package `StabHomog`)

Source: STABLE.md sect. 1 (Lemma 1.2: homogenised gates) and sect. 2 (Prop 2.1). Algebra of `hc k = homogeneousComponent k`.

Statements.
* `stab_hc_mul_sum`: `hc K (p q) = ∑_{a + b = K} hc a p · hc b q`.
* `stab_hc_hc_mul`: `hc j (hc k p · q) = hc k p · hc (j-k) q` for `k ≤ j`.
* `stab_polMap_univ_hc`: `P_j(p) = P_j(hc j p)` (the polarised component on all `j` rows sees only degree `j`).
* `stab_hc_X`, `stab_hc_C`: components of inputs and constants; `stab_polMap_sum`: linearity of `polMap` over finite sums.

Proof plan.
* `stab_hc_mul_sum`: write `p = ∑_{a ≤ deg p} hc a p`, `q = ∑_b hc b q` (`MvPolynomial.sum_homogeneousComponent`); expand the product
  (`Finset.sum_mul_sum`); each `hc a p * hc b q` is homogeneous of degree `a + b` (`IsHomogeneous.mul`,
  `homogeneousComponent_isHomogeneous`), so `hc K` of it is itself if `a + b = K` and `0` otherwise
  (`homogeneousComponent_of_mem`, `homogeneousComponent_eq_zero'`); regroup by `Finset.sum_filter` onto `antidiagonal K`
  (terms with `a > deg p` or `b > deg q` are `0` by `homogeneousComponent_eq_zero`).
* `stab_hc_hc_mul`: `stab_hc_mul_sum` with `hc a (hc k p) = if a = k then hc k p else 0`; the only surviving pair is `(k, j-k)`.
* `stab_polMap_univ_hc`: `polMap j p univ w` is the coefficient of the squarefree monomial `sqMono (univ.image (k ↦ (w k, k)))`, which has
  degree `j` (the map is injective). `aeval polSub` maps a homogeneous polynomial of degree `a` to a homogeneous one of degree `a`
  (`IsHomogeneous.aeval`-type argument: each `X i ↦ ∑_k X (i,k)` is homogeneous of degree 1; prove by `induction` on monomials or via
  `MvPolynomial.IsHomogeneous.eval₂`). So only `hc j p` contributes to a degree-`j` coefficient (`IsHomogeneous.coeff_eq_zero`).
* `stab_hc_X`, `stab_hc_C`: `homogeneousComponent_of_mem` (`isHomogeneous_X`, `isHomogeneous_C`), `homogeneousComponent_eq_zero'`.
* `stab_polMap_sum`: induction on the finset with `polMap_add`, `map_zero`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The substitution variable `polSub j i = ∑_k x_{(i,k)}` is homogeneous of degree `1`. -/
private lemma polSub_isHomogeneous (j : ℕ) (i : ι) : (polSub j i).IsHomogeneous 1 := by
  unfold polSub
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun k _ => MvPolynomial.isHomogeneous_X (R := ℝ) _)

/-- The substitution `polSub j` maps the degree-`k` component of `p` to a homogeneous polynomial of degree `k`. -/
private lemma aeval_polSub_hc_isHomogeneous (j k : ℕ) (p : MvPolynomial ι ℝ) :
    (MvPolynomial.aeval (polSub j) (MvPolynomial.homogeneousComponent k p)).IsHomogeneous k := by
  have h := (MvPolynomial.homogeneousComponent_isHomogeneous k p).aeval (polSub j)
    (fun i => polSub_isHomogeneous j i)
  simpa only [one_mul] using h

/-- The squarefree monomial on the rows `univ.image (k ↦ (w k, k))` (one row per `k : Fin j`) has degree `j`. -/
private lemma degree_sqMono_rows (j : ℕ) (w : Fin j → ι) :
    (sqMono (univ.image (fun k : Fin j => (w k, k)))).degree = j := by
  have hinj : Function.Injective (fun k : Fin j => (w k, k)) := fun a b h => (Prod.ext_iff.mp h).2
  unfold sqMono
  rw [map_sum]
  simp [Finsupp.degree_single, Finset.card_image_of_injective _ hinj]

theorem stab_hc_mul_sum (p q : MvPolynomial ι ℝ) (K : ℕ) :
    hc K (p * q) = ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal K : Finset (ℕ × ℕ)), hc x.1 p * hc x.2 q := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact homogeneousComponent_mul_eq p q K

theorem stab_hc_hc_mul (p q : MvPolynomial ι ℝ) {k j : ℕ} (hk : k ≤ j) :
    hc j (hc k p * q) = hc k p * hc (j - k) q := by
  have hmul : hc j (hc k p * q) = ∑ i ∈ range (j + 1), hc i (hc k p) * hc (j - i) q :=
    homogeneousComponent_mul_eq (hc k p) q j
  have hself : ∀ i, hc i (hc k p) = if i = k then hc k p else 0 := fun i =>
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous k p)
  rw [hmul]
  simp only [hself, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]

theorem stab_polMap_univ_hc (j : ℕ) (p : MvPolynomial ι ℝ) :
    polMap j p univ = polMap j (hc j p) univ := by
  funext w
  unfold polMap
  -- every degree-`k` piece with `k ≠ j` has no coefficient on the squarefree monomial of degree `j`
  have hkill : ∀ k, k ≠ j →
      (MvPolynomial.aeval (polSub j) (MvPolynomial.homogeneousComponent k p)).coeff
        (sqMono (univ.image (fun k : Fin j => (w k, k)))) = 0 := by
    intro k hk
    apply (aeval_polSub_hc_isHomogeneous j k p).coeff_eq_zero
    rw [degree_sqMono_rows]
    exact fun h => hk h.symm
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · intro k _ hk
    exact hkill k hk
  · intro hj
    have h0 : MvPolynomial.homogeneousComponent j p = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      rw [Finset.mem_range, not_lt] at hj
      omega
    simp [h0]

theorem stab_hc_X (i : ι) (k : ℕ) :
    hc k (MvPolynomial.X i : MvPolynomial ι ℝ) = if k = 1 then MvPolynomial.X i else 0 := by
  exact MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (R := ℝ) i)

theorem stab_hc_C (c : ℝ) (k : ℕ) :
    hc k (MvPolynomial.C c : MvPolynomial ι ℝ) = if k = 0 then MvPolynomial.C c else 0 := by
  exact MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (σ := ι) c)

theorem stab_polMap_sum (j : ℕ) {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℝ) :
    polMap j (∑ a ∈ s, f a) = fun I w => ∑ a ∈ s, polMap j (f a) I w := by
  funext I w
  unfold polMap
  rw [map_sum, MvPolynomial.coeff_sum]

end GwExponent.Algebra
