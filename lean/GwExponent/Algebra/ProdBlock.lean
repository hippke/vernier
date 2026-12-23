-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdLR
import GwExponent.Algebra.ProdFI

/-!
# ATTACK2 Prop 1.1: the fully-interacting block bound (package `ProdBlock`)

Let `B_t` (`t ∈ s`, `s ≠ ∅`) be pairwise disjoint sets of sign bits, `Z` a cube function depending only on
`⋃_t B_t` and centred in each block (`CentredIn`, ATTACK2 (FI)). Then for every real `y`
  `|E_y Z| ≤ σ_Z ∏_t √(χ²_t(y))`,  `χ²_t(y) = ∏_{i ∈ B_t} (1 + yᵢ²) - 1`,
and `E₀ Z = 0`, so the same bound holds for the response `shift μ Z θ` at every label (any mean family).
`s ≠ ∅` is needed (for `s = ∅`, `Z` is a constant `c` with `σ_Z = 0`); the blocks may be empty; `σ_Z = 0` is allowed.
Source: ATTACK2.md sect. 1.1, Prop 1.1 and proof. Checked numerically (`prod_numerics/test_prod.py`,
300 random cases with up to 3 blocks, |y| ≤ 1.5).

Proof plan.
1. `mlExt_eq_null_blocks`: `mlExt_eq_null_lr`, `lrFun_eq_blockLR_mul` with `U = s.biUnion B`,
   `blockLR_biUnion`. The function `Z · ∏_t L_t` is `DepOn U` (`depOn_prod`, product of `DepOn U` functions) and
   `L_{Uᶜ}` is `DepOn Uᶜ` (`blockLR_depOn`); `mlExt_mul_of_depOn` at `y = 0` (`disjoint_compl_right`) and
   `mlExt_blockLR` (`= 1`).
2. `block_bound`: write `∏_t L_t = ∏_t (1 + (L_t - 1)) = ∑_{S ⊆ s} ∏_{t ∈ S} (L_t - 1)` (`Finset.prod_one_add`).
   By linearity of `mlExt`, `E_y Z = ∑_{S ⊆ s} E₀[Z ∏_{t ∈ S}(L_t - 1)]`. For `S ≠ s` pick `t ∈ s \ S`;
   `∏_{t' ∈ S}(L_{t'} - 1)` is `DepOn (S.biUnion B)` (`depOn_prod`), and `S.biUnion B ⊆ (B t)ᶜ` (pairwise
   disjoint), so `null_mul_eq_zero` (with `depOn_mono`) kills the term (`Finset.sum_eq_single s`).
   For `S = s`: `null_cs` gives `(E₀[Z G])² ≤ E₀ Z² · E₀ G²` with `G = ∏_t (L_t - 1)`, and
   `E₀ G² = ∏_t E₀ (L_t - 1)² = ∏_t χ²_t` (`Finset.prod_pow`, `mlExt_prod_of_depOn` with `g t = (L_t - 1)²`,
   `mlExt_blockLR_sub_sq`). `E₀ Z = 0` (`centredIn_mean` at any `t ∈ s`), so `E₀ Z² = nullVar Z` (unfold).
   Take square roots (`Real.abs_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_prod`-style `Finset.prod` of `√`:
   prove `√(∏ a_t) = ∏ √a_t` for `a_t ≥ 0` by induction, `χ² ≥ 0` from `1 ≤ ∏ (1 + y²)`).
3. `block_shift_bound`: `shift μ Z θ = mlExt Z (μ θ) - mlExt Z 0 = mlExt Z (μ θ)` (`centredIn_mean`), then step 2.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]

/-- Product of two functions that depend only on `A` depends only on `A`. -/
private theorem depOn_mul' {A : Finset ι} {f g : (ι → Bool) → ℝ} (hf : DepOn A f) (hg : DepOn A g) :
    DepOn A (fun x => f x * g x) := by
  intro x x' h
  simp only [hf x x' h, hg x x' h]

/-- `f - 1` depends only on `A` when `f` does. -/
private theorem depOn_sub_one {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) :
    DepOn A (fun x => f x - 1) := by
  intro x x' h
  simp only [hf x x' h]

/-- `(f - 1)²` depends only on `A` when `f` does. -/
private theorem depOn_sq_sub_one {A : Finset ι} {f : (ι → Bool) → ℝ} (hf : DepOn A f) :
    DepOn A (fun x => (f x - 1) ^ 2) := by
  intro x x' h
  simp only [hf x x' h]

/-- `mlExt` is additive in the integrand over a finite sum. -/
private theorem mlExt_sum' {α : Type*} (s : Finset α) (f : α → (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt (fun x => ∑ r ∈ s, f r x) y = ∑ r ∈ s, mlExt (f r) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `∏_{t ∈ s} L_t ≥ 1` for the block factors `1 + yᵢ²`, so `χ²_B ≥ 0`. -/
private lemma one_le_prod_one_add_sq (y : ι → ℝ) (B : Finset ι) : 1 ≤ ∏ i ∈ B, (1 + y i ^ 2) := by
  have h := Finset.prod_le_prod₀ (s := B) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + y i ^ 2)
    (fun i _ => zero_le_one) (fun i _ => by show (1 : ℝ) ≤ 1 + y i ^ 2; linarith [sq_nonneg (y i)])
  simpa using h

/-- The block chi-square is nonnegative. -/
private lemma blockChi2_nonneg (y : ι → ℝ) (B : Finset ι) : 0 ≤ blockChi2 y B := by
  unfold blockChi2
  linarith [one_le_prod_one_add_sq y B]

/-- The fair-law expansion of the block product: the unnormalised block likelihood ratio, written as
a sum over subsets of `s` of products of `L_t - 1`. -/
private lemma prod_blockLR_expand (s : Finset κ) (B : κ → Finset ι) (y : ι → ℝ) (Z : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    Z x * ∏ t ∈ s, blockLR y (B t) x = ∑ S ∈ s.powerset, Z x * ∏ t ∈ S, (blockLR y (B t) x - 1) := by
  have h1 : ∏ t ∈ s, blockLR y (B t) x = ∏ t ∈ s, (1 + (blockLR y (B t) x - 1)) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [h1, Finset.prod_one_add, Finset.mul_sum]

/-- Block likelihood ratios reduce the multilinear extension to the fair law (`E_y Z = E₀[Z ∏_t L_t]`). -/
theorem mlExt_eq_null_blocks (s : Finset κ) (B : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint B)
    (Z : (ι → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z) (y : ι → ℝ) :
    mlExt Z y = mlExt (fun x => Z x * ∏ t ∈ s, blockLR y (B t) x) 0 := by
  have hU : DepOn (s.biUnion B) (fun x => Z x * ∏ t ∈ s, blockLR y (B t) x) :=
    depOn_mul' hZ (depOn_prod s B (fun t => blockLR y (B t)) fun t _ => blockLR_depOn y (B t))
  have hC : DepOn (s.biUnion B)ᶜ (blockLR y (s.biUnion B)ᶜ) := blockLR_depOn y _
  have hfun : (fun x => Z x * lrFun y x)
      = fun x => (Z x * ∏ t ∈ s, blockLR y (B t) x) * blockLR y (s.biUnion B)ᶜ x := by
    funext x
    rw [lrFun_eq_blockLR_mul y (s.biUnion B) x, blockLR_biUnion y s B hdisj x]
    ring
  rw [mlExt_eq_null_lr Z y, hfun, mlExt_mul_of_depOn disjoint_compl_right hU hC 0, mlExt_blockLR, mul_one]

/-- Block bound (ATTACK2 Prop 1.1): `|E_y Z| ≤ σ_Z ∏_t √(χ²_t(y))` for blockwise centred `Z`. -/
theorem block_bound (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (Z : (ι → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z)
    (hFI : ∀ t ∈ s, CentredIn (B t) Z) (y : ι → ℝ) :
    |mlExt Z y| ≤ Real.sqrt (nullVar Z) * ∏ t ∈ s, Real.sqrt (blockChi2 y (B t)) := by
  obtain ⟨t0, ht0⟩ := hs
  rw [mlExt_eq_null_blocks s B hdisj Z hZ y]
  -- expand `∏_t L_t = ∑_{S ⊆ s} ∏_{t ∈ S} (L_t - 1)` and kill every term with `S ≠ s`
  have hzero : ∀ S ∈ s.powerset, S ≠ s →
      mlExt (fun x => Z x * ∏ t ∈ S, (blockLR y (B t) x - 1)) 0 = 0 := by
    intro S hS hne
    obtain ⟨t, ht, htS⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hS, hne⟩)
    have hsub : S.biUnion B ⊆ (B t)ᶜ := by
      refine Finset.biUnion_subset.2 fun t' ht' => ?_
      have hne' : t' ≠ t := by
        intro h
        subst h
        exact htS ht'
      have hd : Disjoint (B t') (B t) :=
        hdisj (Finset.mem_coe.2 (Finset.mem_powerset.1 hS ht')) (Finset.mem_coe.2 ht) hne'
      intro i hi
      rw [Finset.mem_compl]
      exact Finset.disjoint_left.1 hd hi
    have hdep : DepOn (B t)ᶜ (fun x => ∏ t' ∈ S, (blockLR y (B t') x - 1)) :=
      depOn_mono hsub (depOn_prod S B (fun t' x => blockLR y (B t') x - 1)
        fun t' _ => depOn_sub_one (blockLR_depOn y (B t')))
    exact null_mul_eq_zero (hFI t ht) hdep
  have key : mlExt (fun x => Z x * ∏ t ∈ s, blockLR y (B t) x) 0
      = mlExt (fun x => Z x * ∏ t ∈ s, (blockLR y (B t) x - 1)) 0 := by
    simp only [prod_blockLR_expand s B y Z]
    rw [mlExt_sum']
    refine Finset.sum_eq_single_of_mem s (Finset.mem_powerset_self s) ?_
    intro S hS hne
    exact hzero S hS hne
  rw [key]
  -- the top term: Cauchy-Schwarz under the fair law
  have hZ0 : mlExt Z 0 = 0 := centredIn_mean (hFI t0 ht0)
  have hnv : mlExt (fun x => Z x ^ 2) 0 = nullVar Z := by
    have h : nullVar Z = mlExt (fun x => Z x ^ 2) 0 - (mlExt Z 0) ^ 2 := rfl
    rw [hZ0] at h
    linarith
  have hG2 : mlExt (fun x => (∏ t ∈ s, (blockLR y (B t) x - 1)) ^ 2) 0
      = ∏ t ∈ s, blockChi2 y (B t) := by
    simp only [← Finset.prod_pow]
    rw [mlExt_prod_of_depOn s B hdisj (fun t x => (blockLR y (B t) x - 1) ^ 2)
      (fun t _ => depOn_sq_sub_one (blockLR_depOn y (B t))) 0]
    exact Finset.prod_congr rfl fun t _ => mlExt_blockLR_sub_sq y (B t)
  have hbound : mlExt (fun x => Z x * ∏ t ∈ s, (blockLR y (B t) x - 1)) 0 ^ 2
      ≤ nullVar Z * ∏ t ∈ s, blockChi2 y (B t) := by
    have hcs : mlExt (fun x => Z x * ∏ t ∈ s, (blockLR y (B t) x - 1)) 0 ^ 2
        ≤ mlExt (fun x => Z x ^ 2) 0 * mlExt (fun x => (∏ t ∈ s, (blockLR y (B t) x - 1)) ^ 2) 0 :=
      null_cs Z _
    rw [hnv, hG2] at hcs
    exact hcs
  have hP : 0 ≤ ∏ t ∈ s, blockChi2 y (B t) :=
    Finset.prod_nonneg fun t _ => blockChi2_nonneg y (B t)
  have habs := Real.abs_le_sqrt hbound
  rw [Real.sqrt_mul' _ hP, Real.sqrt_prod s (fun t _ => blockChi2_nonneg y (B t))] at habs
  exact habs

/-- Shift bound (ATTACK2 Prop 1.1 for the response): `|shift μ Z θ| ≤ σ_Z ∏_t √(χ²_t(μ θ))`. -/
theorem block_shift_bound (μ : Θ → ι → ℝ) (s : Finset κ) (hs : s.Nonempty) (B : κ → Finset ι)
    (hdisj : (s : Set κ).PairwiseDisjoint B) (Z : (ι → Bool) → ℝ) (hZ : DepOn (s.biUnion B) Z)
    (hFI : ∀ t ∈ s, CentredIn (B t) Z) (θ : Θ) :
    |shift μ Z θ| ≤ Real.sqrt (nullVar Z) * ∏ t ∈ s, Real.sqrt (blockChi2 (μ θ) (B t)) := by
  obtain ⟨t0, ht0⟩ := hs
  have h0 : mlExt Z 0 = 0 := centredIn_mean (hFI t0 ht0)
  have hshift : shift μ Z θ = mlExt Z (μ θ) := by
    unfold shift
    rw [h0, sub_zero]
  rw [hshift]
  exact block_bound s ⟨t0, ht0⟩ B hdisj Z hZ hFI (μ θ)

end GwExponent.Algebra
