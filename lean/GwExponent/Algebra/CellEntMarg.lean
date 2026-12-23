-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Marginal entropies over cells: basics (package `CellEntMarg`)

Source: CELL.md sect. 3 (Fact 3.1 proof: `D(ν‖U) = |B| ln 2 - H(ν)`, `D(ν_c‖U_c) = |D_c| ln 2 - H(ν_c)`).

* `cell_restrictTo_univ`, `cell_margEnt_univ`: the marginal on all cells is the law itself.
* `cell_margEnt_empty`: the marginal on no cell is a point mass, entropy `0` (for a probability vector).
* `cell_margEnt_unif`: `H(unif A) = log |A|` (`A` nonempty).
* `cell_unifOn_isProb`.
* `cell_kl_cell`: `D(ν_c ‖ U_c) = |D_c| log 2 - H(ν_c)` for a probability vector `ν`, `D_c = univ.filter (col · = c)`.

Proof plan. `restrictTo col univ = id` (`funext`, `Finset.mem_univ`), so `tLaw p id y = p y` (filter is the singleton).
Empty: `restrictTo col ∅ x = fun _ => false` for all `x`, so `tLaw = Σ p = 1` at `y = const false` and `0` elsewhere;
`Real.negMulLog_one`, `Real.negMulLog_zero`, `Finset.sum_ite_eq'`. Uniform: `negMulLog (1/|A|) = log |A| / |A|`, `|A|` terms.
`cell_kl_cell`: `tLaw nullLaw (restrictTo col {c}) y = 2^{-|D_c|}` if `y` vanishes off `D_c`, else `0`
(count the fibre: `2^{|ι| - |D_c|}` inputs, `Fintype.card_fun`, an `Equiv` between the fibre and `{j // col j ≠ c} → Bool`);
the planted marginal vanishes where the null one does (fibre empty), so `klFin = Σ p log p - Σ p log 2^{-|D_c|}`
(`Real.log_div`, `Real.log_pow`, `Real.log_inv`); `Σ_y p_c(y) = 1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Helpers -/

/-- Restriction to all cells is the identity. -/
theorem cell_restrictTo_univ (col : ι → κ) : restrictTo col univ = id := by
  funext x j
  simp [restrictTo]

/-- The law of the identity transcript is the law itself. -/
private lemma tLaw_id (p : (ι → Bool) → ℝ) (y : ι → Bool) : tLaw p id y = p y := by
  simp [tLaw, Finset.filter_eq']

/-- Restriction to no cell is the constant `false` input. -/
private lemma restrictTo_empty (col : ι → κ) (x : ι → Bool) :
    restrictTo col ∅ x = fun _ => false := by
  funext j
  simp [restrictTo]

/-- Restriction to one cell keeps only the bits of that cell. -/
private lemma restrictTo_singleton_apply (col : ι → κ) (c : κ) (x : ι → Bool) (j : ι) :
    restrictTo col {c} x j = if col j = c then x j else false := by
  simp [restrictTo]

/-- The null law is the uniform law on `(ι → Bool)`. -/
private lemma nullLaw_eq (x : ι → Bool) : nullLaw x = ∏ _j : ι, (1 / 2 : ℝ) := by
  simp [nullLaw, prodLaw]

/-! ### Marginal entropies -/

theorem cell_margEnt_univ (p : (ι → Bool) → ℝ) (col : ι → κ) :
    margEnt p col univ = ∑ x, Real.negMulLog (p x) := by
  unfold margEnt
  rw [cell_restrictTo_univ]
  simp only [tLaw_id]

theorem cell_margEnt_empty (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) : margEnt p col ∅ = 0 := by
  have hfun : restrictTo col ∅ = fun _ => (fun _ => false) := funext (restrictTo_empty col)
  have hz : ∀ y : ι → Bool,
      tLaw p (restrictTo col ∅) y = if y = (fun _ => false) then 1 else 0 := by
    intro y
    rw [hfun]
    by_cases hy : y = (fun _ => false)
    · subst hy
      simp [tLaw, hp.2]
    · simp [tLaw, Ne.symm hy, hy]
  unfold margEnt
  apply Finset.sum_eq_zero
  intro y _
  rw [hz y]
  split_ifs <;> simp

/-- The uniform law on a nonempty set of inputs is a probability vector. -/
theorem cell_unifOn_isProb (A : Finset (ι → Bool)) (hA : A.Nonempty) : IsProb (unifOn A) := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine ⟨fun x => ?_, ?_⟩
  · unfold unifOn
    split_ifs <;> positivity
  · unfold unifOn
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- Entropy of the uniform law on a nonempty set `A` is `log |A|`. -/
theorem cell_margEnt_unif (A : Finset (ι → Bool)) (hA : A.Nonempty) (col : ι → κ) :
    margEnt (unifOn A) col univ = Real.log A.card := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h : ∀ x, Real.negMulLog (unifOn A x) =
      if x ∈ A then Real.log A.card / A.card else 0 := by
    intro x
    unfold unifOn
    split_ifs with hx
    · simp only [Real.negMulLog, one_div, Real.log_inv]
      ring
    · simp [Real.negMulLog]
  rw [cell_margEnt_univ]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Indicator factor of the coordinate `j` for the fibre of the output `y` under `restrictTo col {c}`. -/
private def cellInd (col : ι → κ) (c : κ) (y : ι → Bool) (j : ι) (b : Bool) : ℝ :=
  if (if col j = c then b else false) = y j then 1 else 0

/-- A sum of a product over Boolean inputs factorises coordinatewise. -/
private lemma sum_prod_bool (g : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ∏ j, g j (x j) = ∏ j, (g j true + g j false) := by
  rw [← Fintype.prod_sum g]
  simp

/-- The null fibre count: `tLaw nullLaw` of the restriction to the cell `c` is `2^{-|D_c|}` on the outputs that vanish
off `D_c`, and `0` elsewhere. -/
private lemma tLaw_null_restrict (col : ι → κ) (c : κ) (y : ι → Bool) :
    tLaw nullLaw (restrictTo col {c}) y =
      if (∀ j, col j ≠ c → y j = false) then (1 / 2 : ℝ) ^ (univ.filter (fun j => col j = c)).card else 0 := by
  -- the summand is a product over the coordinates
  have hfac : ∀ x : ι → Bool,
      (if restrictTo col {c} x = y then nullLaw x else 0) = ∏ j, (1 / 2 * cellInd col c y j (x j)) := by
    intro x
    have hprod : ∏ j, cellInd col c y j (x j) = if restrictTo col {c} x = y then 1 else 0 := by
      have hiff : restrictTo col {c} x = y ↔ ∀ j, (if col j = c then x j else false) = y j := by
        constructor
        · intro h j
          have := congrFun h j
          rwa [restrictTo_singleton_apply] at this
        · intro h
          funext j
          rw [restrictTo_singleton_apply]
          exact h j
      simp only [cellInd]
      rw [Finset.prod_boole]
      simp [hiff]
    rw [Finset.prod_mul_distrib, hprod, nullLaw_eq]
    split_ifs <;> simp
  -- one factor per coordinate
  have hj : ∀ j, (1 / 2 * cellInd col c y j true + 1 / 2 * cellInd col c y j false) =
      if col j = c then 1 / 2 else if y j = false then 1 else 0 := by
    intro j
    simp only [cellInd]
    by_cases hc : col j = c <;> cases hy : y j <;> norm_num [hc, hy]
  unfold tLaw
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun x _ => hfac x), sum_prod_bool (fun j b => (1 / 2 : ℝ) * cellInd col c y j b),
    Finset.prod_congr rfl (fun j _ => hj j)]
  split_ifs with hall
  · have h1 : ∀ j, (if col j = c then (1 / 2 : ℝ) else if y j = false then 1 else 0) =
        if col j = c then 1 / 2 else 1 := by
      intro j
      by_cases hc : col j = c
      · simp [hc]
      · simp [hc, hall j hc]
    simp only [h1]
    rw [Finset.prod_ite]
    simp [Finset.prod_const]
  · push_neg at hall
    obtain ⟨j, hj1, hj2⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj1, hj2])

/-- Entropy identity for the cell `c`: the marginal divergence is `|D_c| log 2 - H(ν_c)`. -/
theorem cell_kl_cell (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → κ) (c : κ) :
    klFin (tLaw p (restrictTo col {c})) (tLaw nullLaw (restrictTo col {c})) =
      ((univ.filter (fun j => col j = c)).card : ℝ) * Real.log 2 - margEnt p col {c} := by
  have hsum : ∑ y, tLaw p (restrictTo col {c}) y = 1 := by
    unfold tLaw
    rw [Finset.sum_fiberwise]
    exact hp.2
  -- per-output identity: on the support of the planted marginal the null mass is `2^{-|D_c|}`
  have key : ∀ y : ι → Bool,
      tLaw p (restrictTo col {c}) y * Real.log (tLaw p (restrictTo col {c}) y / tLaw nullLaw (restrictTo col {c}) y) =
        -Real.negMulLog (tLaw p (restrictTo col {c}) y) +
          tLaw p (restrictTo col {c}) y * (((univ.filter (fun j => col j = c)).card : ℝ) * Real.log 2) := by
    intro y
    by_cases hP : tLaw p (restrictTo col {c}) y = 0
    · simp [hP, Real.negMulLog]
    · have hall : ∀ j, col j ≠ c → y j = false := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨j, hj1, hj2⟩ := hcon
        apply hP
        unfold tLaw
        apply Finset.sum_eq_zero
        intro x hx
        exfalso
        have hxj := congrFun (Finset.mem_filter.1 hx).2 j
        rw [restrictTo_singleton_apply, if_neg hj1] at hxj
        exact hj2 hxj.symm
      rw [tLaw_null_restrict, if_pos hall]
      rw [Real.log_div hP (pow_ne_zero _ (by norm_num)), Real.log_pow, one_div, Real.log_inv]
      simp only [Real.negMulLog]
      ring
  unfold klFin margEnt
  rw [Finset.sum_congr rfl (fun y _ => key y)]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum]
  ring

end GwExponent.Algebra
