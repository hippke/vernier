-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoFinChi
import GwExponent.Algebra.YoChirpSums

/-!
# Rounding the coin probabilities (package `YoCoin`, part Yo)

Statements.
* `∑ₓ |prodLaw a x - prodLaw b x| ≤ ∑ⱼ |aⱼ - bⱼ|` for `|aⱼ|, |bⱼ| ≤ 1` (hybrid argument);
* if every coin probability is changed by at most `ε` (means by at most `2ε`): `tvFin ≤ |ι| ε`;
* Boolean chirp: rounding the `2n` coin probabilities to error `n⁻³` changes the law by at most `2n⁻²` in total
  variation (BOOLEAN.md: "Using finite binary approximations of the coin probabilities to error `n^{-3}` changes total
  variation by at most `2n^{-2}`" — confirmed).

Proof plan.
* One coordinate: if `c, c'` differ only at `j`, `prodLaw c x - prodLaw c' x = (cⱼ - c'ⱼ) sgn(xⱼ)/2 · ∏_{i ≠ j}
  (1 + cᵢ sgn xᵢ)/2` (`Finset.prod_eq_mul_prod_diff_singleton`/`Finset.mul_prod_erase`, `ring`), so
  `∑ₓ |…| = |cⱼ - c'ⱼ|` (factorise with `Fintype.prod_sum` over `i ≠ j`, factors `≥ 0` sum to `1`; or bound `≤` only,
  which suffices). Hybrids: enumerate `ι` by `Fintype.equivFin`, `hₖ = (b on the first k coordinates, a elsewhere)`;
  telescoping `prodLaw a - prodLaw b = ∑ₖ (prodLaw hₖ - prodLaw hₖ₊₁)` (`Finset.sum_range_sub`), triangle inequality
  (`Finset.abs_sum_le_sum_abs`, `Finset.sum_comm`). Hybrid means stay in `[-1, 1]`.
* `tvFin = ½ ∑ |…|` (`tvFin`, PipeDefs), `∑ⱼ 2ε = 2 |ι| ε`.
* Chirp: `Fintype.card (CIdx m) = 2 m³` (`Fintype.card_prod`, `Fintype.card_fin`), `ε = 1/m⁹`,
  `2m³/m⁹ = 2/m⁶ = 2/n²` (`field_simp`; `m ≥ 1`).
-/

open GwExponent.Streaming

namespace GwExponent.Algebra

/-- `sgn` has absolute value one. -/
private lemma yo_abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

/-- A coin probability of absolute value at most one gives a nonnegative factor. -/
private lemma yo_factor_nonneg {c : ℝ} (hc : |c| ≤ 1) (b : Bool) : 0 ≤ (1 + c * sgn b) / 2 := by
  have h1 : |c * sgn b| ≤ 1 := by rw [abs_mul, yo_abs_sgn, mul_one]; exact hc
  have := (abs_le.mp h1).1
  linarith

/-- The product over all coordinates except `j`, as twice the law with the `j`-th mean set to zero. -/
private lemma yo_rest_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (j : ι)
    (x : ι → Bool) :
    ∏ i ∈ Finset.univ.erase j, (1 + c i * sgn (x i)) / 2 =
      2 * prodLaw (Function.update c j 0) x := by
  unfold prodLaw
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, zero_mul, add_zero]
  have : ∏ i ∈ Finset.univ.erase j, (1 + Function.update c j 0 i * sgn (x i)) / 2 =
      ∏ i ∈ Finset.univ.erase j, (1 + c i * sgn (x i)) / 2 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]; ring

/-- One-coordinate change: if `c, c'` differ only at `j`, the `ℓ¹` distance is `|cⱼ - c'ⱼ|`
(here as an upper bound). -/
private lemma yo_prodLaw_one_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (c c' : ι → ℝ) (j : ι)
    (hc : ∀ i, |c i| ≤ 1) (hne : ∀ i, i ≠ j → c i = c' i) :
    ∑ x, |prodLaw c x - prodLaw c' x| ≤ |c j - c' j| := by
  have key : ∀ x, prodLaw c x - prodLaw c' x =
      (c j - c' j) * sgn (x j) / 2 * (2 * prodLaw (Function.update c j 0) x) := by
    intro x
    rw [← yo_rest_eq c j x]
    unfold prodLaw
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => (1 + c' i * sgn (x i)) / 2)
        (Finset.mem_univ j)]
    have : ∏ i ∈ Finset.univ.erase j, (1 + c' i * sgn (x i)) / 2 =
        ∏ i ∈ Finset.univ.erase j, (1 + c i * sgn (x i)) / 2 :=
      Finset.prod_congr rfl fun i hi => by rw [hne i (Finset.ne_of_mem_erase hi)]
    rw [this]; ring
  have hnn : ∀ x, 0 ≤ prodLaw (Function.update c j 0) x := by
    intro x
    unfold prodLaw
    refine Finset.prod_nonneg fun i _ => yo_factor_nonneg ?_ _
    by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hc i
  have habs : ∀ x, |prodLaw c x - prodLaw c' x| =
      |c j - c' j| * prodLaw (Function.update c j 0) x := by
    intro x
    rw [key, abs_mul, abs_mul, abs_div, abs_mul, yo_abs_sgn, abs_of_nonneg (hnn x)]
    simp only [abs_two]
    ring
  simp_rw [habs]
  rw [← Finset.mul_sum, yo_prodLaw_sum, mul_one]

theorem yo_prodLaw_l1_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hb : ∀ j, |b j| ≤ 1) :
    ∑ x, |prodLaw a x - prodLaw b x| ≤ ∑ j, |a j - b j| := by
  -- hybrids: `b` on `S`, `a` elsewhere
  let hyb : Finset ι → ι → ℝ := fun S j => if j ∈ S then b j else a j
  have hhyb : ∀ S j, |hyb S j| ≤ 1 := by
    intro S j; simp only [hyb]; split_ifs
    · exact hb j
    · exact ha j
  have main : ∀ S : Finset ι,
      ∑ x, |prodLaw a x - prodLaw (hyb S) x| ≤ ∑ j ∈ S, |a j - b j| := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : hyb ∅ = a := by funext j; simp [hyb]
      simp [this]
    | insert j S hj ih =>
      have hupd : hyb (insert j S) = Function.update (hyb S) j (b j) := by
        funext i
        by_cases h : i = j
        · subst h; simp [hyb]
        · rw [Function.update_of_ne h]; simp [hyb, h]
      have hj' : hyb S j = a j := by simp [hyb, hj]
      have step := yo_prodLaw_one_coord (hyb S) (hyb (insert j S)) j (hhyb S) (by
        intro i hi; rw [hupd, Function.update_of_ne hi])
      rw [hupd, Function.update_self, hj'] at step
      rw [Finset.sum_insert hj]
      calc ∑ x, |prodLaw a x - prodLaw (hyb (insert j S)) x|
          ≤ ∑ x, (|prodLaw a x - prodLaw (hyb S) x| +
              |prodLaw (hyb S) x - prodLaw (hyb (insert j S)) x|) :=
            Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
        _ = _ := Finset.sum_add_distrib
        _ ≤ _ := by rw [← hupd] at step; linarith
  have hfull : hyb Finset.univ = b := by funext j; simp [hyb]
  simpa [hfull] using main Finset.univ

theorem yo_coin_round {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hb : ∀ j, |b j| ≤ 1) {ε : ℝ} (hab : ∀ j, |a j - b j| ≤ 2 * ε) :
    tvFin (prodLaw a) (prodLaw b) ≤ (Fintype.card ι : ℝ) * ε := by
  unfold tvFin
  have h1 := yo_prodLaw_l1_le a b ha hb
  have h2 : ∑ j, |a j - b j| ≤ ∑ _j : ι, 2 * ε := Finset.sum_le_sum fun j _ => hab j
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem yo_chirp_coin_round (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (θ : Label m) (b : CIdx m → ℝ) (hb : ∀ j, |b j| ≤ 1)
    (hab : ∀ j, |chirpMean m h θ j - b j| ≤ 2 / ((m : ℝ) ^ 3) ^ 3) :
    tvFin (prodLaw (chirpMean m h θ)) (prodLaw b) ≤ 2 / ((m : ℝ) ^ 3) ^ 2 := by
  have ha : ∀ j, |chirpMean m h θ j| ≤ 1 := fun j =>
    (yo_chirp_abs_le_half m h0 hh θ j).trans (by norm_num)
  have hab' : ∀ j, |chirpMean m h θ j - b j| ≤ 2 * (1 / ((m : ℝ) ^ 3) ^ 3) := fun j => by
    have := hab j; rwa [mul_one_div]
  have := yo_coin_round _ _ ha hb hab'
  have hcard : (Fintype.card (CIdx m) : ℝ) = 2 * (m : ℝ) ^ 3 := by
    simp [CIdx, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]; ring
  rw [hcard] at this
  have hm' : (m : ℝ) ≠ 0 := by positivity
  refine this.trans (le_of_eq ?_)
  field_simp

end GwExponent.Algebra
