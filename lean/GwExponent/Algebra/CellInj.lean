-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# The injective norm and the null conditional probabilities (package `CellInj`)

Source: CELL.md sect. 1 (definition of `‖r‖_inj`), sect. 9 ("the injective-norm hypothesis is stated for all real f_c
with E₀ f_c² ≤ 1; scaling covers the general case, and f_c = 0 is trivial"), Thm 6.1 coverage ("exact rectangle
messages: ρ = 0").

* `cell_injBound_of_injLe`, `cell_injLe_of_injBound`: the notes' definition and the homogeneous form agree for `ρ ≥ 0`.
* `cell_injBound_mono`: monotone in `ρ`.
* `cell_cellCond_nonneg`, `cell_cellCond_sum`: `P₀(g = · | I = I x)` is a probability vector at every realised atom.
* `cell_cellRem_dep`: the remainder reads only `B` if `I` and `g` do.
* `cell_cellRem_zero`, `cell_injBound_const`: if `g` is constant on the atoms of `I`, the remainder vanishes and
  `InjBound … 0` holds (non-vacuity of the hypothesis class of Thm 6.1 / Cor 6.2).

Proof plan. (⇐ of the equivalence) given local `f`, if some `E₀ f_c² = 0` then `f_c = 0` pointwise (`nullLaw > 0`,
`Finset.sum_eq_zero_iff_of_nonneg`), so both sides vanish (`Finset.prod_eq_zero`); otherwise apply `InjLe` to
`f_c / l2Null f_c` (`CellDep` is preserved by scalar multiples; `E₀ (f/‖f‖)² = 1`; `Finset.prod_div_distrib`,
`abs_div`, `div_le_iff₀`). (⇒) for normalised `f`, `∏ l2Null f_c ≤ 1` (`Finset.prod_le_one`, `Real.sqrt_le_one`).
`cell_cellCond_sum`: `Σ_a 1[g x = a] = 1` (`Finset.sum_ite_eq'`), linearity of `condE0` in `f` (unfold, `Finset.sum_div`,
`Finset.sum_comm`), and `condE0 I 1 (I x) = 1` since `tLaw nullLaw I (I x) ≥ nullLaw x > 0` (`div_self`).
`cell_cellCond_nonneg`: numerator and denominator nonnegative. `cell_cellRem_zero`: on the atom of `x` the indicator
`1[g = a]` is constant, so `condE0 = 1[g x = a]` (factor out of the filtered sum, `div_self`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Helpers on the fair null law -/

omit [DecidableEq ι] in
/-- The fair null law charges every input positively. -/
private lemma cellInj_nullLaw_pos (x : ι → Bool) : 0 < nullLaw x := by
  unfold nullLaw prodLaw
  exact Finset.prod_pos fun j _ => by norm_num

/-- The fair null law is nonnegative. -/
private lemma cellInj_nullLaw_nonneg (x : ι → Bool) : 0 ≤ nullLaw x :=
  (cellInj_nullLaw_pos x).le

/-- Null second moments are nonnegative. -/
private lemma cellInj_expect_sq_nonneg (f : (ι → Bool) → ℝ) :
    0 ≤ expect nullLaw (fun x => f x ^ 2) :=
  Finset.sum_nonneg fun x _ => mul_nonneg (cellInj_nullLaw_nonneg x) (sq_nonneg _)

/-- The null `L²` norm is nonnegative. -/
private lemma cellInj_l2Null_nonneg (f : (ι → Bool) → ℝ) : 0 ≤ l2Null f :=
  Real.sqrt_nonneg _

/-- A function with zero null second moment vanishes pointwise (the null law is positive). -/
private lemma cellInj_eq_zero_of_expect_sq (f : (ι → Bool) → ℝ)
    (h : expect nullLaw (fun x => f x ^ 2) = 0) (x : ι → Bool) : f x = 0 := by
  simp only [GwExponent.Streaming.expect] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (cellInj_nullLaw_nonneg y) (sq_nonneg (f y)))).mp h x (Finset.mem_univ x)
  have hsq : f x ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left (cellInj_nullLaw_pos x).ne'
  exact (pow_eq_zero_iff two_ne_zero).mp hsq

/-- The null mass of a realised atom is positive. -/
private lemma cellInj_tLaw_pos {Ι : Type*} [DecidableEq Ι] (I : (ι → Bool) → Ι) (x : ι → Bool) :
    0 < tLaw nullLaw I (I x) := by
  unfold tLaw
  exact lt_of_lt_of_le (cellInj_nullLaw_pos x)
    (Finset.single_le_sum (fun y _ => cellInj_nullLaw_nonneg y)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))

/-! ### The injective norm: the two forms agree -/

theorem cell_injBound_of_injLe (B : Finset ι) (col : ι → κ) (r : (ι → Bool) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : InjLe B col r ρ) : InjBound B col r ρ := by
  unfold InjLe at h
  unfold InjBound
  intro f hf
  by_cases hz : ∃ c, l2Null (f c) = 0
  · -- some cell has zero null norm: then `f c ≡ 0` and both sides vanish
    obtain ⟨c, hc⟩ := hz
    have hprod : ∏ d, l2Null (f d) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hc
    have hsq : expect nullLaw (fun x => f c x ^ 2) = 0 := by
      unfold l2Null at hc
      exact (Real.sqrt_eq_zero (cellInj_expect_sq_nonneg (f c))).mp hc
    have hzero : ∀ x, r x * ∏ d, f d x = 0 := fun x => by
      rw [Finset.prod_eq_zero (Finset.mem_univ c) (cellInj_eq_zero_of_expect_sq (f c) hsq x), mul_zero]
    rw [hprod, mul_zero]
    simp [GwExponent.Streaming.expect, hzero]
  · -- all cell norms are positive: normalise each cell and apply `InjLe`
    have hz' : ∀ c, l2Null (f c) ≠ 0 := fun c hc => hz ⟨c, hc⟩
    have hP : 0 ≤ ∏ d, l2Null (f d) := Finset.prod_nonneg fun d _ => cellInj_l2Null_nonneg (f d)
    have hsq : ∀ c, expect nullLaw (fun x => f c x ^ 2) = l2Null (f c) ^ 2 := fun c => by
      unfold l2Null
      rw [Real.sq_sqrt (cellInj_expect_sq_nonneg (f c))]
    have hg : ∀ c, CellDep (cellSet B col c) (fun x => f c x / l2Null (f c)) := fun c y z hyz => by
      simp only [hf c y z hyz]
    have hgn : ∀ c, expect nullLaw (fun x => (f c x / l2Null (f c)) ^ 2) ≤ 1 := fun c => by
      have e : expect nullLaw (fun x => (f c x / l2Null (f c)) ^ 2)
          = expect nullLaw (fun x => f c x ^ 2) / l2Null (f c) ^ 2 := by
        unfold GwExponent.Streaming.expect
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [e, hsq c]
      exact (div_self (pow_ne_zero 2 (hz' c))).le
    have key : |expect nullLaw (fun x => r x * ∏ d, f d x / l2Null (f d))| ≤ ρ :=
      h (fun c x => f c x / l2Null (f c)) hg hgn
    have hPne : (∏ d, l2Null (f d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hz' d
    have e2 : expect nullLaw (fun x => r x * ∏ d, f d x)
        = (∏ d, l2Null (f d)) * expect nullLaw (fun x => r x * ∏ d, f d x / l2Null (f d)) := by
      unfold GwExponent.Streaming.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [Finset.prod_div_distrib]
      field_simp
    rw [e2, abs_mul, abs_of_nonneg hP]
    calc (∏ d, l2Null (f d)) * |expect nullLaw (fun x => r x * ∏ d, f d x / l2Null (f d))|
        ≤ (∏ d, l2Null (f d)) * ρ := mul_le_mul_of_nonneg_left key hP
      _ = ρ * ∏ d, l2Null (f d) := mul_comm _ _

theorem cell_injLe_of_injBound (B : Finset ι) (col : ι → κ) (r : (ι → Bool) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : InjBound B col r ρ) : InjLe B col r ρ := by
  unfold InjBound at h
  unfold InjLe
  intro f hf hfn
  have hN : ∀ c, l2Null (f c) ≤ 1 := fun c => Real.sqrt_le_one.mpr (hfn c)
  have hP : ∏ c, l2Null (f c) ≤ 1 :=
    Finset.prod_le_one₀ (fun c _ => cellInj_l2Null_nonneg (f c)) (fun c _ => hN c)
  calc |expect nullLaw (fun x => r x * ∏ c, f c x)|
      ≤ ρ * ∏ c, l2Null (f c) := h f hf
    _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hP hρ
    _ = ρ := mul_one ρ

theorem cell_injBound_mono (B : Finset ι) (col : ι → κ) (r : (ι → Bool) → ℝ) {ρ ρ' : ℝ} (hρ : ρ ≤ ρ')
    (h : InjBound B col r ρ) : InjBound B col r ρ' := by
  unfold InjBound at h ⊢
  intro f hf
  exact le_trans (h f hf)
    (mul_le_mul_of_nonneg_right hρ (Finset.prod_nonneg fun c _ => cellInj_l2Null_nonneg (f c)))

/-! ### Null conditional probabilities over the atoms -/

theorem cell_cellCond_nonneg {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (a : α) (i : Ι) : 0 ≤ cellCond I g a i := by
  unfold cellCond condE0 tLaw
  refine div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (cellInj_nullLaw_nonneg x) ?_)
    (Finset.sum_nonneg fun x _ => cellInj_nullLaw_nonneg x)
  dsimp only
  split_ifs <;> norm_num

theorem cell_cellCond_sum {α Ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq Ι] (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (x : ι → Bool) : ∑ a, cellCond I g a (I x) = 1 := by
  have hinner : ∀ y, ∑ a, nullLaw y * (if g y = a then 1 else 0) = nullLaw y := fun y => by
    rw [← Finset.mul_sum]
    simp
  have hT : tLaw nullLaw I (I x) ≠ 0 := (cellInj_tLaw_pos I x).ne'
  unfold cellCond condE0
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [hinner]
  exact div_self hT

theorem cell_cellRem_dep {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (B : Finset ι) (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (hI : CellDep B I) (hg : CellDep B g) (a : α) : CellDep B (cellRem I g a) := by
  intro x y hxy
  unfold cellRem
  rw [hI x y hxy, hg x y hxy]

theorem cell_cellRem_zero {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (I : (ι → Bool) → Ι)
    (g : (ι → Bool) → α) (hc : ∀ x y, I x = I y → g x = g y) (a : α) (x : ι → Bool) : cellRem I g a x = 0 := by
  have hsum : ∑ y ∈ univ.filter (fun y => I y = I x), nullLaw y * (if g y = a then 1 else 0)
      = (if g x = a then 1 else 0) * tLaw nullLaw I (I x) := by
    unfold tLaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hIy : I y = I x := (Finset.mem_filter.mp hy).2
    rw [hc y x hIy]
    ring
  unfold cellRem cellCond condE0
  rw [hsum, mul_div_assoc, div_self (cellInj_tLaw_pos I x).ne', mul_one, sub_self]

theorem cell_injBound_const {α Ι : Type*} [DecidableEq α] [DecidableEq Ι] (B : Finset ι) (col : ι → κ)
    (I : (ι → Bool) → Ι) (g : (ι → Bool) → α) (hc : ∀ x y, I x = I y → g x = g y) (a : α) :
    InjBound B col (cellRem I g a) 0 := by
  unfold InjBound
  intro f _
  simp [GwExponent.Streaming.expect, cell_cellRem_zero I g hc a]

end GwExponent.Algebra
