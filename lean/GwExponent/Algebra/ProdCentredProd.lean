-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdKProd
import GwExponent.Algebra.SpreadCriteria

/-!
# FACTORS Thm 2.2 (i): centred products of `k ≥ 1` factors on disjoint blocks (package `ProdCentredProd`)

`T = ∏_{t ∈ s} (q_t - E₀ q_t)` with `q_t` depending only on `B t`, blocks pairwise disjoint, `s` nonempty:
  `E₀ T = 0`, `u_T(θ) = ∏_t u_{q_t}(θ)` for every label (any mean family), `σ_T² = ∏_t σ_t²`.
`s` must be nonempty: for `s = ∅`, `T = 1` has `u_T = 0 ≠ 1 = ∏_∅` and `σ_T = 0 ≠ 1`.
Source: FACTORS.md Thm 2.2 (i) (= DEGREE Lemma 2.1 (i) by induction; `CutProduct` has `k = 2`).

Proof plan.
1. `mlExt_centre_sq`: `E₀ (q - E₀ q)² = σ_q²`: expand the square, `mlExt` is linear in `f`
   (unfold `mlExt`, `expect`, `Finset.sum_add_distrib`, `Finset.mul_sum`), `∑ₓ nullLaw x = 1`
   (`prodLaw_sum_one`), and compare with `nullVar` (unfold; `ring`).
2. `prod_centre_mean`: `mlExt_prod_of_depOn` at `y = 0` with `g t = centre (q t)` (`depOn_centre`); each factor
   is `mlExt_centre q 0 = 0`; `Finset.prod_eq_zero` at some `t ∈ s` (`hs`).
3. `prod_centre_shift`: `shift μ T θ = mlExt T (μ θ) - mlExt T 0 = ∏_t mlExt (centre q_t) (μ θ) - 0`
   (`mlExt_prod_of_depOn`, step 2) and `mlExt (centre q) y = shift`-value by `mlExt_centre`.
4. `prod_centre_nullVar`: `nullVar T = E₀ T² - (E₀ T)² = E₀ ∏_t centre(q_t)² - 0` (`Finset.prod_pow`);
   `mlExt_prod_of_depOn` with `g t = centre(q t)²` (`depOn_sq ∘ depOn_centre`) and step 1.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- `nullVar` written as a multilinear extension at `0`: `σ² = E₀ f² - (E₀ f)²`. Holds by unfolding, since
`nullLaw` is `prodLaw 0`. -/
private theorem nullVar_eq_mlExt (f : (ι → Bool) → ℝ) :
    nullVar f = mlExt (fun x => f x ^ 2) 0 - mlExt f 0 ^ 2 := rfl

/-- The centred square has multilinear extension at `0` equal to the null variance:
`E₀ (q - E₀ q)² = E₀ q² - (E₀ q)² = σ_q²`. -/
theorem mlExt_centre_sq (q : (ι → Bool) → ℝ) : mlExt (fun x => centre q x ^ 2) 0 = nullVar q := by
  have hsum : ∑ x : ι → Bool, prodLaw (0 : ι → ℝ) x = 1 := prodLaw_sum_one 0
  rw [nullVar_eq_mlExt]
  show mlExt (fun x => (q x - mlExt q 0) ^ 2) 0 = mlExt (fun x => q x ^ 2) 0 - mlExt q 0 ^ 2
  unfold mlExt GwExponent.Streaming.expect
  generalize hM : ∑ y, prodLaw (0 : ι → ℝ) y * q y = M
  have e : ∀ x, prodLaw (0 : ι → ℝ) x * (q x - M) ^ 2
      = prodLaw (0 : ι → ℝ) x * q x ^ 2 - 2 * M * (prodLaw (0 : ι → ℝ) x * q x)
        + M ^ 2 * prodLaw (0 : ι → ℝ) x := fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hM]
  ring

/-- Mean zero: the product of centred factors has `E₀ = 0`, since by factorisation over the disjoint
blocks it equals the product of the factor means, and each centred factor has `E₀ = 0`. -/
theorem prod_centre_mean (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t)) :
    mlExt (fun x => ∏ t ∈ s, centre (q t) x) 0 = 0 := by
  have h : mlExt (fun x => ∏ t ∈ s, centre (q t) x) 0 = ∏ t ∈ s, mlExt (centre (q t)) 0 :=
    mlExt_prod_of_depOn s B hdisj (fun t => centre (q t)) (fun t ht => depOn_centre (hq t ht)) 0
  obtain ⟨t, ht⟩ := hs
  have hfac : mlExt (centre (q t)) 0 = 0 := by
    rw [mlExt_centre]
    ring
  rw [h]
  exact Finset.prod_eq_zero ht hfac

/-- Shift of a product of centred factors: it is the product of the factor shifts. -/
theorem prod_centre_shift (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t))
    (θ : Θ) : shift μ (fun x => ∏ t ∈ s, centre (q t) x) θ = ∏ t ∈ s, shift μ (q t) θ := by
  have hmean := prod_centre_mean s hs B hdisj q hq
  have h1 : mlExt (fun x => ∏ t ∈ s, centre (q t) x) (μ θ) = ∏ t ∈ s, mlExt (centre (q t)) (μ θ) :=
    mlExt_prod_of_depOn s B hdisj (fun t => centre (q t)) (fun t ht => depOn_centre (hq t ht)) (μ θ)
  unfold shift
  rw [hmean, h1, sub_zero]
  exact Finset.prod_congr rfl fun t _ => mlExt_centre (q t) (μ θ)

/-- Null variance of a product of centred factors on disjoint blocks: the product of the null variances. -/
theorem prod_centre_nullVar (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (q : κ → (ι → Bool) → ℝ) (hq : ∀ t ∈ s, DepOn (B t) (q t)) :
    nullVar (fun x => ∏ t ∈ s, centre (q t) x) = ∏ t ∈ s, nullVar (q t) := by
  have hmean := prod_centre_mean s hs B hdisj q hq
  have h2 : mlExt (fun x => (∏ t ∈ s, centre (q t) x) ^ 2) 0 = ∏ t ∈ s, nullVar (q t) := by
    have e : (fun x => (∏ t ∈ s, centre (q t) x) ^ 2) = fun x => ∏ t ∈ s, centre (q t) x ^ 2 :=
      funext fun x => (Finset.prod_pow _ _ _).symm
    have h : mlExt (fun x => ∏ t ∈ s, centre (q t) x ^ 2) 0
        = ∏ t ∈ s, mlExt (fun x => centre (q t) x ^ 2) 0 :=
      mlExt_prod_of_depOn s B hdisj (fun t x => centre (q t) x ^ 2)
        (fun t ht => depOn_sq (depOn_centre (hq t ht))) 0
    rw [e, h]
    exact Finset.prod_congr rfl fun t _ => mlExt_centre_sq (q t)
  rw [nullVar_eq_mlExt, h2, hmean]
  ring

end GwExponent.Algebra
