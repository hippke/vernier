-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellEntSubmod
import GwExponent.Algebra.CellHanComb

/-!
# The posterior of an S-bit row event over the cells (package `CellHan`, CELL.md Facts 3.1, 3.2)

Source: CELL.md sect. 3. `ν` uniform on `A ⊆ {±1}^B`, `S = log₂(2^{|B|}/|A|)`, cells `col : ι → Fin k`.

* `cell_fact31` (Fact 3.1): `Σ_c D(ν_c ‖ U_c) + TC(ν) = S ln 2 = log(2^{|ι|}/|A|)`.
* `cell_totCorr_le`: `TC(ν) ≤ S ln 2`.
* `cell_han` (Fact 3.2, Han): for any probability vector `p`, `Σ_{c<c'} I(X_c; X_c') ≤ (k - 1) TC(p)`.
* `cell_han_event` (the brief's task-2 statement): `Σ_{c<c'} I_ν(X_c; X_c') ≤ (k - 1) S ln 2` (`k ≥ 1`).

Proof plan. Fact 3.1: `cell_kl_cell` for each cell, `Σ_c |D_c| = |ι|` (`Finset.card_eq_sum_card_fiberwise`),
`cell_margEnt_unif`, `Real.log_div`, `Real.log_pow`. `cell_totCorr_le`: Fact 3.1 and `klFin ≥ 0` for probability
vectors (Gibbs; `PipeKLData`-style or `cell_kl_cell` + `margEnt ≤ |D_c| log 2`, which is the private
`entropy_le_log_card` of InfoBound on the `2^{|D_c|}` support points). `cell_han`: `h = margEnt p col` is submodular
(`cell_margEnt_submod`), `h ∅ = 0` (`cell_margEnt_empty`); unfold `pairMI`, `cell_pairs_singletons`, `cell_han_comb`,
`linarith`. `cell_han_event`: `cell_han` for `unifOn A` (`cell_unifOn_isProb`), `cell_totCorr_le`, `k - 1 ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helpers -/

/-- Telescoping of the chain increments (copy of `cell_chain_telescope` of `CellHanComb`; the compiled olean of that
file predates the corrected Han lemma, so it is copied here under a private name). -/
private lemma ch_chain_telescope {k : ℕ} (h : Finset (Fin k) → ℝ) :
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

/-- Pair bound (copy of `cell_pair_bound` of `CellHanComb`): for `a < b`, `δ a + δ b + h ∅ ≤ h {a, b}`. -/
private lemma ch_pair_bound {k : ℕ} (h : Finset (Fin k) → ℝ) (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T)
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

/-- Han's inequality from submodularity with `0 ≤ h ∅` (copy of `cell_han_comb_of_nonneg` of `CellHanComb`). -/
private lemma ch_han_comb {k : ℕ} (h : Finset (Fin k) → ℝ)
    (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) (h0 : 0 ≤ h ∅) :
    ((k : ℝ) - 1) * (h univ - h ∅) ≤ ∑ a : Fin k, ∑ b ∈ Ioi a, h {a, b} := by
  calc ((k : ℝ) - 1) * (h univ - h ∅)
      = ((k : ℝ) - 1) * ∑ c : Fin k, (h (Iic c) - h (Iio c)) := by rw [ch_chain_telescope h]
    _ = ∑ a : Fin k, ∑ b ∈ Ioi a, ((h (Iic a) - h (Iio a)) + (h (Iic b) - h (Iio b))) :=
        (cell_pairs_singletons k (fun c => h (Iic c) - h (Iio c))).symm
    _ ≤ ∑ a : Fin k, ∑ b ∈ Ioi a, h {a, b} :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => by
          have := ch_pair_bound h hsub a b (mem_Ioi.mp hb)
          linarith

/-- Gibbs inequality on a finite set (copy of the private `gibbs_nonneg` of `Streaming/InfoBound.lean`):
`∑ p log (p/r) ≥ 0` for weights `p ≥ 0` summing to one and `r > 0` with `∑ r ≤ 1`. -/
private lemma ch_gibbs {α : Type*} (s : Finset α) (p r : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hr : ∀ a ∈ s, 0 < r a)
    (hp1 : ∑ a ∈ s, p a = 1) (hr1 : ∑ a ∈ s, r a ≤ 1) :
    0 ≤ ∑ a ∈ s, p a * Real.log (p a / r a) := by
  have key : ∀ a ∈ s, p a - r a ≤ p a * Real.log (p a / r a) := by
    intro a ha
    rcases (hp a ha).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      linarith [hr a ha]
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (hr a ha) h0)
      have h2 : Real.log (p a / r a) = -Real.log (r a / p a) := by
        rw [← Real.log_inv, inv_div]
      have h3 : p a * (r a / p a) = r a := by field_simp
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, hp1] at hsum
  linarith

/-- Shannon bound on a finite set `s`: `∑_{a ∈ s} -p_a log p_a ≤ log |s|` for a probability vector on `s`. -/
private lemma ch_entropy_finset {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp1 : ∑ a ∈ s, p a = 1) :
    ∑ a ∈ s, Real.negMulLog (p a) ≤ Real.log (s.card) := by
  have hc0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hr1 : ∑ _a ∈ s, (s.card : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc0.ne']
  have g := ch_gibbs s p (fun _ => (s.card : ℝ)⁻¹) hp (fun _ _ => inv_pos.mpr hc0) hp1 hr1
  have expand : ∀ a ∈ s, p a * Real.log (p a / (s.card : ℝ)⁻¹)
      = -Real.negMulLog (p a) + p a * Real.log s.card := by
    intro a ha
    rcases (hp a ha).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · rw [div_inv_eq_mul, Real.log_mul h0.ne' hc0.ne']
      simp only [Real.negMulLog]
      ring
  rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul,
    Finset.sum_neg_distrib] at g
  linarith

/-- Single-cell entropy bound: the marginal entropy of cell `c` is at most `|D_c| log 2`, where `D_c` is the set of
coordinates in cell `c` (the marginal lives on the `2^{|D_c|}` inputs vanishing outside `D_c`). -/
private lemma ch_marg_single_le {k : ℕ} (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → Fin k) (c : Fin k) :
    margEnt p col {c} ≤ ((univ.filter (fun j => col j = c)).card : ℝ) * Real.log 2 := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (ι → Bool), S = univ.filter (fun y => ∀ j, col j ≠ c → y j = false) :=
    ⟨_, rfl⟩
  have hmem : ∀ y, y ∈ S ↔ ∀ j, col j ≠ c → y j = false := by
    intro y
    rw [hS, Finset.mem_filter]
    simp
  have hSne : S.Nonempty := ⟨fun _ => false, (hmem _).mpr (fun j _ => rfl)⟩
  -- the marginal vanishes outside `S`
  have hzero : ∀ y, y ∉ S → tLaw p (restrictTo col {c}) y = 0 := by
    intro y hy
    unfold tLaw
    apply Finset.sum_eq_zero
    intro x hx
    exfalso
    apply hy
    rw [hmem]
    intro j hj
    have hxy : restrictTo col {c} x = y := (Finset.mem_filter.mp hx).2
    rw [← hxy]
    simp [restrictTo, hj]
  have hnn : ∀ y, 0 ≤ tLaw p (restrictTo col {c}) y := fun y => Finset.sum_nonneg (fun x _ => hp.1 x)
  have hsumS : ∑ y ∈ S, tLaw p (restrictTo col {c}) y = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => hzero y hy)]
    simp only [tLaw]
    rw [Finset.sum_fiberwise]
    exact hp.2
  -- entropy as a sum over `S`
  have hfz : ∀ y ∈ (univ : Finset (ι → Bool)), y ∉ S →
      Real.negMulLog (tLaw p (restrictTo col {c}) y) = 0 := fun y _ hy => by
    rw [hzero y hy, Real.negMulLog_zero]
  have hsubst : margEnt p col {c} = ∑ y ∈ S, Real.negMulLog (tLaw p (restrictTo col {c}) y) := by
    unfold margEnt
    exact (Finset.sum_subset (Finset.subset_univ S) hfz).symm
  have hent := ch_entropy_finset S hSne (tLaw p (restrictTo col {c})) (fun y _ => hnn y) hsumS
  -- counting: `S` injects into the functions `D_c → Bool`
  have hcard : S.card ≤ 2 ^ (univ.filter (fun j => col j = c)).card := by
    have hle := Finset.card_le_card_of_injOn (s := S)
      (t := (univ : Finset ((univ.filter (fun j => col j = c)) → Bool)))
      (fun y => fun j => y j) (fun _ _ => Finset.mem_univ _) (by
        intro y hy z hz hyz
        have hy' := (hmem y).mp (Finset.mem_coe.mp hy)
        have hz' := (hmem z).mp (Finset.mem_coe.mp hz)
        funext j
        by_cases hj : col j = c
        · exact congrFun hyz ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        · rw [hy' j hj, hz' j hj])
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
    exact hle
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hlog : Real.log (S.card : ℝ) ≤ ((univ.filter (fun j => col j = c)).card : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hS0 (by exact_mod_cast hcard)
  rw [hsubst]
  linarith [hent, hlog]

/-- Nonnegativity of the single-cell divergence (from `cell_kl_cell` and `ch_marg_single_le`). -/
private lemma ch_kl_cell_nonneg {k : ℕ} (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → Fin k) (c : Fin k) :
    0 ≤ klFin (tLaw p (restrictTo col {c})) (tLaw nullLaw (restrictTo col {c})) := by
  rw [cell_kl_cell p hp col c]
  linarith [ch_marg_single_le p hp col c]

theorem cell_fact31 {k : ℕ} (col : ι → Fin k) (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    ∑ c, klFin (tLaw (unifOn A) (restrictTo col {c})) (tLaw nullLaw (restrictTo col {c})) +
      totCorr (unifOn A) col = Real.log ((2 : ℝ) ^ Fintype.card ι / A.card) := by
  have hp := cell_unifOn_isProb A hA
  have hcard : (∑ c : Fin k, ((univ.filter (fun j => col j = c)).card : ℝ)) = (Fintype.card ι : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := (univ : Finset (Fin k)))
      (f := col) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h
    exact_mod_cast h.symm
  have hA0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [Finset.sum_congr rfl (fun c _ => cell_kl_cell (unifOn A) hp col c)]
  unfold totCorr
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcard, cell_margEnt_unif A hA col,
    Real.log_div (by positivity) hA0, Real.log_pow]
  ring

theorem cell_totCorr_le {k : ℕ} (col : ι → Fin k) (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    totCorr (unifOn A) col ≤ Real.log ((2 : ℝ) ^ Fintype.card ι / A.card) := by
  have hfact := cell_fact31 col A hA
  have hnn : 0 ≤ ∑ c : Fin k, klFin (tLaw (unifOn A) (restrictTo col {c})) (tLaw nullLaw (restrictTo col {c})) :=
    Finset.sum_nonneg (fun c _ => ch_kl_cell_nonneg (unifOn A) (cell_unifOn_isProb A hA) col c)
  linarith

theorem cell_han {k : ℕ} (p : (ι → Bool) → ℝ) (hp : IsProb p) (col : ι → Fin k) :
    ∑ a : Fin k, ∑ b ∈ Ioi a, pairMI p col a b ≤ ((k : ℝ) - 1) * totCorr p col := by
  have hsub : ∀ S T : Finset (Fin k), margEnt p col (S ∪ T) + margEnt p col (S ∩ T) ≤
      margEnt p col S + margEnt p col T := fun S T => cell_margEnt_submod p hp col S T
  have h0 : margEnt p col ∅ = 0 := cell_margEnt_empty p hp col
  have hH := ch_han_comb (margEnt p col) hsub (by rw [h0])
  rw [h0, sub_zero] at hH
  have hsplit : ∑ a : Fin k, ∑ b ∈ Ioi a, pairMI p col a b
      = ∑ a : Fin k, ∑ b ∈ Ioi a, (margEnt p col {a} + margEnt p col {b})
        - ∑ a : Fin k, ∑ b ∈ Ioi a, margEnt p col {a, b} := by
    simp only [pairMI, Finset.sum_sub_distrib]
  have hP := cell_pairs_singletons k (fun c => margEnt p col {c})
  rw [hsplit, hP]
  unfold totCorr
  have e : ((k : ℝ) - 1) * (∑ c, margEnt p col {c} - margEnt p col univ)
      = ((k : ℝ) - 1) * ∑ c, margEnt p col {c} - ((k : ℝ) - 1) * margEnt p col univ := by ring
  rw [e]
  linarith

theorem cell_han_event {k : ℕ} (hk : 1 ≤ k) (col : ι → Fin k) (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    ∑ a : Fin k, ∑ b ∈ Ioi a, pairMI (unifOn A) col a b ≤
      ((k : ℝ) - 1) * Real.log ((2 : ℝ) ^ Fintype.card ι / A.card) := by
  have h1 := cell_han (unifOn A) (cell_unifOn_isProb A hA) col
  have h2 := cell_totCorr_le col A hA
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hk1
  linarith

end GwExponent.Algebra
