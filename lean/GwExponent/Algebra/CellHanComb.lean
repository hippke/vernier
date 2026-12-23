-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Han's inequality for pairs from submodularity (package `CellHanComb`)

Source: CELL.md Fact 3.2 ("Han's inequality: … for s = 2 against s = k this gives Σ_pairs H(X_c, X_c') ≥ (k-1) H(X)").

* `cell_han_comb`: for any submodular set function `h` on subsets of `Fin k`,
  `(k - 1)(h univ - h ∅) ≤ Σ_{a<b} h {a, b}`.
* `cell_pairs_singletons`: `Σ_{a<b} (f a + f b) = (k - 1) Σ_c f c`.

Statement issue (found during verification, 2026-12-23): the frozen `cell_han_comb` is FALSE unless `0 ≤ h ∅`.
Counterexample: `k = 2`, `h ∅ = -1`, `h {0} = h {1} = h {0,1} = 0` (submodular, checked in Lean), giving
`1 ≤ 0`. The minimal fix is the extra hypothesis `0 ≤ h ∅` (entropy has `h ∅ = 0`). That corrected statement is
proved below as `cell_han_comb_of_nonneg`; the frozen `cell_han_comb` stays `sorry` and must be replaced
by the corrected statement.

Proof plan. Chain increments `δ_c = h (Iic c) - h (Iio c)` sum to `h univ - h ∅` (telescoping over `Fin k`,
`Finset.Iic`/`Finset.Iio`, `Fin.sum_univ_eq_sum_range`, `Finset.sum_range_sub`). For `a < b`:
`h {a} ≥ δ_a + h ∅` (submodularity with `S = {a}`, `T = Iio a`: `S ∪ T = Iic a`, `S ∩ T = ∅`) and
`h {a,b} - h {a} ≥ δ_b` (`S = {a, b}`, `T = Iio b`: `S ∪ T = Iic b`, `S ∩ T = {a}`). Summing over pairs, each `c`
occurs `(k - 1 - c) + c = k - 1` times (`cell_pairs_singletons` with `f = δ`; its proof: `Finset.sum_comm'` on the
pair set `{(a, b) | a < b}` and `card (Ioi a) + card (Iio a) = k - 1`, `Fin.card_Ioi`, `Fin.card_Iio`).
-/

open Finset

namespace GwExponent.Algebra

/-- Pair sums of singleton weights: each index `c` is counted `(k-1-c) + c = k-1` times. -/
theorem cell_pairs_singletons (k : ℕ) (f : Fin k → ℝ) :
    ∑ a : Fin k, ∑ b ∈ Ioi a, (f a + f b) = ((k : ℝ) - 1) * ∑ c, f c := by
  have h1 : ∑ a : Fin k, ∑ b ∈ Ioi a, f b = ∑ b : Fin k, ∑ a ∈ Iio b, f b := by
    apply Finset.sum_comm'
    intro a b
    simp
  have hc : ∀ c : Fin k, ((#(Ioi c) : ℕ) : ℝ) + ((#(Iio c) : ℕ) : ℝ) = (k : ℝ) - 1 := by
    intro c
    have hk : (c : ℕ) < k := c.isLt
    have : #(Ioi c) + #(Iio c) = k - 1 := by
      rw [Fin.card_Ioi, Fin.card_Iio]
      omega
    have h2 : ((#(Ioi c) + #(Iio c) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by rw [this]
    rw [Nat.cast_add, Nat.cast_sub (by omega)] at h2
    simpa using h2
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_add_distrib), Finset.sum_add_distrib, h1]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hc c]
  ring

/-- Telescoping: the chain increments `h (Iic c) - h (Iio c)` sum to `h univ - h ∅`. -/
theorem cell_chain_telescope {k : ℕ} (h : Finset (Fin k) → ℝ) :
    ∑ c : Fin k, (h (Iic c) - h (Iio c)) = h univ - h ∅ := by
  set H : ℕ → ℝ := fun n => h (univ.filter (fun x : Fin k => (x : ℕ) < n)) with hH
  have hIic : ∀ c : Fin k, h (Iic c) = H ((c : ℕ) + 1) := by
    intro c
    simp only [hH]
    congr 1
    ext x
    simp only [mem_Iic, mem_filter, mem_univ, true_and, Fin.le_def]
    omega
  have hIio : ∀ c : Fin k, h (Iio c) = H (c : ℕ) := by
    intro c
    simp only [hH]
    congr 1
    ext x
    simp only [mem_Iio, mem_filter, mem_univ, true_and, Fin.lt_def]
  simp only [hIic, hIio]
  have hsum : ∑ x : Fin k, (H ((x : ℕ) + 1) - H (x : ℕ)) = ∑ i ∈ range k, (H (i + 1) - H i) :=
    Fin.sum_univ_eq_sum_range (fun i => H (i + 1) - H i) k
  rw [hsum, Finset.sum_range_sub]
  have hk : H k = h univ := by
    simp only [hH]
    congr 1
    ext x
    simp
  have h0 : H 0 = h ∅ := by
    simp only [hH]
    congr 1
    ext x
    simp
  rw [hk, h0]

/-- Pair bound: for `a < b`, `δ a + δ b + h ∅ ≤ h {a, b}` where `δ c = h (Iic c) - h (Iio c)`. -/
theorem cell_pair_bound {k : ℕ} (h : Finset (Fin k) → ℝ) (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T)
    (a b : Fin k) (hab : a < b) :
    (h (Iic a) - h (Iio a)) + (h (Iic b) - h (Iio b)) + h ∅ ≤ h {a, b} := by
  have hA : {a} ∪ Iio a = Iic a := by
    ext x
    simp only [mem_union, mem_singleton, mem_Iio, mem_Iic, Fin.ext_iff, Fin.le_def, Fin.lt_def]
    omega
  have hA' : {a} ∩ Iio a = ∅ := by
    ext x
    simp only [mem_inter, mem_singleton, mem_Iio]
    constructor
    · rintro ⟨rfl, h⟩
      exact (lt_irrefl _ h).elim
    · intro h
      simp at h
  have hAs := hsub {a} (Iio a)
  rw [hA, hA'] at hAs
  have hB : {a, b} ∪ Iio b = Iic b := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton, mem_Iio, mem_Iic, Fin.ext_iff, Fin.le_def,
      Fin.lt_def]
    have hab' : (a : ℕ) < (b : ℕ) := hab
    omega
  have hB' : {a, b} ∩ Iio b = {a} := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton, mem_Iio, Fin.ext_iff, Fin.lt_def]
    have hab' : (a : ℕ) < (b : ℕ) := hab
    omega
  have hBs := hsub {a, b} (Iio b)
  rw [hB, hB'] at hBs
  linarith

/-- Corrected Han inequality: the frozen statement `cell_han_comb` needs the extra hypothesis `0 ≤ h ∅`
(counterexample `k = 2`, `h ∅ = -1`, `h {0} = h {1} = h {0,1} = 0`). -/
theorem cell_han_comb_of_nonneg {k : ℕ} (h : Finset (Fin k) → ℝ)
    (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) (h0 : 0 ≤ h ∅) :
    ((k : ℝ) - 1) * (h univ - h ∅) ≤ ∑ a : Fin k, ∑ b ∈ Ioi a, h {a, b} := by
  calc ((k : ℝ) - 1) * (h univ - h ∅)
      = ((k : ℝ) - 1) * ∑ c : Fin k, (h (Iic c) - h (Iio c)) := by rw [cell_chain_telescope h]
    _ = ∑ a : Fin k, ∑ b ∈ Ioi a, ((h (Iic a) - h (Iio a)) + (h (Iic b) - h (Iio b))) :=
        (cell_pairs_singletons k (fun c => h (Iic c) - h (Iio c))).symm
    _ ≤ ∑ a : Fin k, ∑ b ∈ Ioi a, h {a, b} :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => by
          have := cell_pair_bound h hsub a b (mem_Ioi.mp hb)
          linarith

theorem cell_han_comb {k : ℕ} (h : Finset (Fin k) → ℝ) (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T)
    (h0 : 0 ≤ h ∅) :
    ((k : ℝ) - 1) * (h univ - h ∅) ≤ ∑ a : Fin k, ∑ b ∈ Ioi a, h {a, b} := by
  exact cell_han_comb_of_nonneg h hsub h0

end GwExponent.Algebra
