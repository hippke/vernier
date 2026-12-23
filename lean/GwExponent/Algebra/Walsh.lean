-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Walsh expansion of cube functions (package `Walsh`)

Statements. For `f : (ι → Bool) → ℝ` and any `y : ι → ℝ`:
* `mlExt f y = ∑_S f̂(S) ∏_{i∈S} yᵢ` (the multilinear extension is the Walsh polynomial);
* `mlExt f y = ∑_{j ≤ |ι|} F_j(y)`, `F_0 = F(0)`, `F_j = 0` for `j > |ι|`;
* `ΔF(θ) = ∑_{1 ≤ j ≤ |ι|} F_j(μ_θ)`;
* Parseval: `Var₀ f = ∑_{S ≠ ∅} f̂(S)² = ∑_{j ≥ 1} ‖f_j‖²`, hence `‖f_j‖² ≤ σ²` for `j ≥ 1`.

Source: LOWER.md sect. 1 (notation block), standard Fourier analysis on the cube.

Proof plan.
1. `prodLaw y x = ∏ᵢ (1 + yᵢ sgn xᵢ)/2 = 2^{-|ι|} ∑_S ∏_{i∈S} yᵢ sgn xᵢ` by `Finset.prod_add`
   (or `Finset.prod_one_add`), `Finset.prod_mul_distrib`, `Finset.prod_div_distrib`.
2. Swap sums (`Finset.sum_comm`) and identify `2^{-|ι|} ∑ₓ f x χ_S x = walsh f S`
   (`nullLaw x = 2^{-|ι|}`: `prodLaw` at `0`, `Finset.prod_const`, `Finset.card_univ`).
3. Group `∑_S` by cardinality: `Finset.sum_powerset` style, or
   `Finset.sum_fiberwise` with `S ↦ S.card` (`Finset.mem_powersetCard`, `Finset.card_le_univ`).
4. Orthogonality `E₀[χ_S χ_T] = [S = T]`: `χ_S χ_T = χ_{S Δ T}` (`sgn_sq = 1`) and
   `∑ₓ χ_U x = 0` for `U ≠ ∅` (pair `x` with the flip of one coordinate of `U`, `Function.update`,
   or `Fintype.sum_pow`/`Finset.prod_univ_sum` on `(ι → Bool)` = `Fintype.piFinset`).
5. Parseval: `E₀ f² = ∑_S f̂(S)²` from 1-4 applied to `f = ∑ f̂(S) χ_S` (pointwise, from step 1 with
   `y = sgn x`... simpler: `f x = ∑_S f̂(S) χ_S(x)` (inversion, from orthogonality), then expand).
   `E₀ f = f̂(∅)`, so `nullVar f = ∑_{S≠∅} f̂(S)²`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-! ### Private helpers: characters, Fourier inversion, Parseval -/

/-- `sgn b * sgn b = 1`. -/
private lemma wal_sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- `sgn b * sgn c = -1` when `b ≠ c`. -/
private lemma wal_sgn_mul_of_ne {b c : Bool} (h : b ≠ c) : sgn b * sgn c = -1 := by
  cases b <;> cases c <;> simp_all [sgn]

/-- The uniform weight `nullLaw x = 2^{-|ι|}` does not depend on `x`. -/
private lemma wal_nullLaw (x : ι → Bool) : nullLaw x = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  simp [nullLaw, prodLaw, Finset.prod_const, Finset.card_univ]

/-- Product law as a sum of characters: `prodLaw y x = 2^{-|ι|} ∑_S (∏_{i∈S} yᵢ) χ_S(x)`. -/
private lemma wal_prodLaw_eq (y : ι → ℝ) (x : ι → Bool) :
    prodLaw y x = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ S : Finset ι, (∏ i ∈ S, y i) * chi S x := by
  have h1 : ∏ i, (1 + y i * sgn (x i)) = ∑ S : Finset ι, (∏ i ∈ S, y i) * chi S x := by
    rw [Finset.prod_one_add (f := fun i => y i * sgn (x i)) univ, Finset.powerset_univ]
    simp [chi, Finset.prod_mul_distrib]
  unfold prodLaw
  rw [Finset.prod_div_distrib, h1]
  simp [Finset.prod_const, Finset.card_univ, div_eq_inv_mul]

/-- Walsh coefficient as a plain sum over the cube. -/
private lemma wal_walsh_eq (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh f S = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, f x * chi S x := by
  unfold walsh GwExponent.Streaming.expect
  simp only [wal_nullLaw, Finset.mul_sum]

/-- `∏_i (1 + sgn yᵢ sgn xᵢ)` is `2^{|ι|}` if `y = x` and `0` otherwise. -/
private lemma wal_prod_one_add_sgn (x y : ι → Bool) :
    ∏ i, (1 + sgn (y i) * sgn (x i)) = if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h
    simp [wal_sgn_mul_self, Finset.prod_const, Finset.card_univ, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [wal_sgn_mul_of_ne hi]; norm_num)

/-- Orthogonality sum: `∑_S χ_S(y) χ_S(x) = 2^{|ι|} [y = x]`. -/
private lemma wal_sum_chi_mul (x y : ι → Bool) :
    ∑ S : Finset ι, chi S y * chi S x = if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h : ∀ S : Finset ι, chi S y * chi S x = ∏ i ∈ S, (sgn (y i) * sgn (x i)) := by
    intro S
    simp [chi, Finset.prod_mul_distrib]
  simp only [h]
  rw [← wal_prod_one_add_sgn x y]
  rw [Finset.prod_one_add (f := fun i => sgn (y i) * sgn (x i)) univ, Finset.powerset_univ]

/-- Fourier inversion on the cube: `f x = ∑_S f̂(S) χ_S(x)`. -/
private lemma wal_inv (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, walsh f S * chi S x := by
  have h1 : ∀ S : Finset ι, walsh f S * chi S x
      = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y : ι → Bool, f y * (chi S y * chi S x) := by
    intro S
    rw [wal_walsh_eq, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [Finset.sum_congr rfl fun S _ => h1 S, ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, wal_sum_chi_mul]
  simp [mul_ite]
  field_simp

/-- Parseval on the cube: `E₀ f² = ∑_S f̂(S)²`. -/
private lemma wal_parseval (f : (ι → Bool) → ℝ) :
    ∑ x : ι → Bool, nullLaw x * f x ^ 2 = ∑ S : Finset ι, walsh f S ^ 2 := by
  calc ∑ x : ι → Bool, nullLaw x * f x ^ 2
      = ∑ x : ι → Bool, nullLaw x * (f x * ∑ S : Finset ι, walsh f S * chi S x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← wal_inv f x]
        ring
    _ = ∑ S : Finset ι, walsh f S * ∑ x : ι → Bool, nullLaw x * (f x * chi S x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ S : Finset ι, walsh f S ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold walsh GwExponent.Streaming.expect
        ring

/-- Splitting a sum over all subsets by cardinality. -/
private lemma wal_sum_eq_sum_powersetCard (F : Finset ι → ℝ) :
    ∑ S : Finset ι, F S
      = ∑ j ∈ range (Fintype.card ι + 1), ∑ S ∈ (univ : Finset ι).powersetCard j, F S := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (Fintype.card ι + 1))
    (g := Finset.card) (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]

/-- Sum over cardinalities `1 ≤ j ≤ |ι|` equals the sum over nonempty subsets. -/
private lemma wal_sum_Icc_powersetCard (F : Finset ι → ℝ) :
    ∑ j ∈ Icc 1 (Fintype.card ι), ∑ S ∈ (univ : Finset ι).powersetCard j, F S
      = ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty), F S := by
  simp only [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_eq]
  have hc : S.card ∈ Icc 1 (Fintype.card ι) ↔ S.Nonempty := by
    rw [Finset.mem_Icc, ← Finset.card_pos]
    exact ⟨fun h => by omega, fun h => ⟨h, Finset.card_le_univ S⟩⟩
  by_cases h : S.Nonempty
  · simp [h, hc.2 h]
  · simp [h, mt hc.1 h]


theorem mlExt_eq_walsh (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt f y = ∑ S : Finset ι, walsh f S * ∏ i ∈ S, y i := by
  calc mlExt f y = ∑ x : ι → Bool, prodLaw y x * f x := rfl
    _ = ∑ x : ι → Bool, ∑ S : Finset ι, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((∏ i ∈ S, y i) * (chi S x * f x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [wal_prodLaw_eq, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
    _ = ∑ S : Finset ι, ∑ x : ι → Bool, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ((∏ i ∈ S, y i) * (chi S x * f x)) :=
        Finset.sum_comm
    _ = ∑ S : Finset ι, walsh f S * ∏ i ∈ S, y i := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [wal_walsh_eq]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

theorem degPart_zero (f : (ι → Bool) → ℝ) (y : ι → ℝ) : degPart f 0 y = mlExt f 0 := by
  rw [mlExt_eq_walsh]
  unfold degPart
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_eq_single (∅ : Finset ι)]
  · simp
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [Finset.prod_eq_zero hi (by simp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem degPart_eq_zero_of_gt (f : (ι → Bool) → ℝ) {j : ℕ} (hj : Fintype.card ι < j) (y : ι → ℝ) :
    degPart f j y = 0 := by
  unfold degPart
  rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_univ]; exact hj)]
  simp

theorem mlExt_eq_sum_degPart (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    mlExt f y = ∑ j ∈ range (Fintype.card ι + 1), degPart f j y := by
  rw [mlExt_eq_walsh]
  exact wal_sum_eq_sum_powersetCard (fun S => walsh f S * ∏ i ∈ S, y i)

theorem shift_eq_sum_degPart (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (θ : Θ) :
    shift μ f θ = ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ) := by
  unfold shift
  rw [mlExt_eq_sum_degPart f (μ θ), ← degPart_zero f (μ θ)]
  have hI : Icc 1 (Fintype.card ι) = (range (Fintype.card ι + 1)).erase 0 := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have h : degPart f 0 (μ θ) + ∑ j ∈ (range (Fintype.card ι + 1)).erase 0, degPart f j (μ θ)
      = ∑ j ∈ range (Fintype.card ι + 1), degPart f j (μ θ) :=
    Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.succ_pos _))
  rw [hI]
  linarith

theorem nullVar_eq_sum_walsh (f : (ι → Bool) → ℝ) :
    nullVar f = ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.Nonempty), walsh f S ^ 2 := by
  have h0 : GwExponent.Streaming.expect nullLaw f = walsh f ∅ := by
    simp [GwExponent.Streaming.expect, walsh, chi]
  have hsq : GwExponent.Streaming.expect nullLaw (fun x => f x ^ 2) = ∑ S : Finset ι, walsh f S ^ 2 :=
    wal_parseval f
  have hfilt : (univ : Finset (Finset ι)).filter (fun S => S.Nonempty) = univ.erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact Finset.nonempty_iff_ne_empty
  rw [nullVar, hsq, h0, hfilt, ← Finset.add_sum_erase univ (fun S => walsh f S ^ 2) (Finset.mem_univ ∅)]
  ring

theorem nullVar_eq_sum_degNormSq (f : (ι → Bool) → ℝ) :
    nullVar f = ∑ j ∈ Icc 1 (Fintype.card ι), degNormSq f j := by
  rw [nullVar_eq_sum_walsh]
  exact (wal_sum_Icc_powersetCard (fun S => walsh f S ^ 2)).symm

theorem degNormSq_nonneg (f : (ι → Bool) → ℝ) (j : ℕ) : 0 ≤ degNormSq f j := by
  unfold degNormSq
  exact Finset.sum_nonneg fun S _ => sq_nonneg _

theorem nullVar_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ nullVar f := by
  rw [nullVar_eq_sum_walsh]
  exact Finset.sum_nonneg fun S _ => sq_nonneg _

theorem degNormSq_le_nullVar (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 1 ≤ j) : degNormSq f j ≤ nullVar f := by
  rw [nullVar_eq_sum_degNormSq]
  by_cases hj' : j ≤ Fintype.card ι
  · exact Finset.single_le_sum (f := fun j => degNormSq f j) (fun i _ => degNormSq_nonneg f i)
      (Finset.mem_Icc.2 ⟨hj, hj'⟩)
  · have h0 : degNormSq f j = 0 := by
      unfold degNormSq
      rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_univ]; omega)]
      simp
    rw [h0]
    exact Finset.sum_nonneg fun i _ => degNormSq_nonneg f i

end GwExponent.Algebra
