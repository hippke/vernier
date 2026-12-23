-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSMgfN

/-!
# Counting Chernoff bound for `devSum` (package `CCSChernoff`)

For `n, D ≥ 1`, `c : Fin D`, `|g_l| ≤ B`, `B > 0`, `0 ≤ t ≤ 2 n B`:

  `#{col : Fin n → Fin D | t ≤ |devSum c g col|} ≤ 2 exp(-t² / (4 n D B²)) · D^n`.

Numerically checked exhaustively for `(n, D) = (6,3), (7,2), (5,4)`: the ratio is ≤ 0.51 (`ccs_numerics`).

Proof plan.
* Upper tail, `λ = t/(2 n D B²) ≥ 0`; then `|λ| D B = t/(2 n B) ≤ 1` (`div_le_one`, `abs_of_nonneg`).
  Markov by counting: `[t ≤ S] ≤ exp(λ (S - t))` pointwise (`Real.one_le_exp` on the set, `Real.exp_pos` off it), so
  `#{t ≤ S} = ∑_col [t ≤ S] ≤ exp(-λ t) ∑_col exp(λ S)` (`Finset.card_filter`/`Finset.natCast_card_filter`,
  `Finset.sum_le_sum`, `Real.exp_add`/`Real.exp_sub`, `Finset.mul_sum`) `≤ exp(-λ t + n λ² D B²) D^n`
  (`mgf_devSum`); the exponent is `-t²/(4 n D B²)` (`field_simp; ring`).
* Lower tail: the same for `-g` (`|-g_l| ≤ B`; `devSum c (-g) col = -devSum c g col`: `devSum`, `Finset.sum_neg_distrib`,
  `mul_neg`).
* `{t ≤ |S|} ⊆ {t ≤ S} ∪ {t ≤ -S}` (`le_abs'`/`le_abs`), `Finset.card_union_le`, `Finset.filter_or`; add.
-/

open Finset

namespace GwExponent.Algebra

/-- `devSum` is odd in the data: negating `g` negates the statistic. -/
private lemma devSum_neg_data {n D : ℕ} (c : Fin D) (g : Fin n → ℝ) (col : Fin n → Fin D) :
    devSum c (fun l => -g l) col = -devSum c g col := by
  simp only [devSum, mul_neg, Finset.sum_neg_distrib]

/-- One-sided counting Chernoff bound: the upper tail of `devSum` by Markov's inequality on the
colouring count, with the exponential moment `mgf_devSum` and `λ = t / (2 n D B²)`. -/
private lemma count_upper {n D : ℕ} (hn : 0 < n) (hD : 0 < D) (c : Fin D) (g : Fin n → ℝ) {B t : ℝ}
    (hB : 0 < B) (hg : ∀ l, |g l| ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ 2 * n * B) :
    ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c g col)).card : ℝ) ≤
      Real.exp (-t ^ 2 / (4 * n * D * B ^ 2)) * (D : ℝ) ^ n := by
  set l : ℝ := t / (2 * n * D * B ^ 2) with hl_def
  have hl : 0 ≤ l := div_nonneg ht0 (by positivity)
  have hlDB : |l| * D * B ≤ 1 := by
    rw [abs_of_nonneg hl]
    have : l * D * B = t / (2 * n * B) := by
      rw [hl_def]; field_simp
    rw [this, div_le_one (by positivity)]
    exact ht
  have hsum := mgf_devSum hD c g hg hlDB
  have key : -l * t + n * (l ^ 2 * D * B ^ 2) = -t ^ 2 / (4 * n * D * B ^ 2) := by
    rw [hl_def]; field_simp; ring
  rw [Finset.natCast_card_filter]
  calc ∑ col : Fin n → Fin D, (if t ≤ devSum c g col then (1 : ℝ) else 0)
      ≤ ∑ col : Fin n → Fin D, Real.exp (l * devSum c g col) * Real.exp (-l * t) := by
        refine Finset.sum_le_sum fun col _ => ?_
        rw [← Real.exp_add]
        split_ifs with h
        · apply Real.one_le_exp
          have : 0 ≤ l * (devSum c g col - t) := mul_nonneg hl (by linarith)
          linarith [mul_sub l (devSum c g col) t]
        · exact (Real.exp_pos _).le
    _ = (∑ col : Fin n → Fin D, Real.exp (l * devSum c g col)) * Real.exp (-l * t) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((D : ℝ) ^ n * Real.exp (n * (l ^ 2 * D * B ^ 2))) * Real.exp (-l * t) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / (4 * n * D * B ^ 2)) * (D : ℝ) ^ n := by
        rw [← key, Real.exp_add]; ring

theorem count_tail {n D : ℕ} (hn : 0 < n) (hD : 0 < D) (c : Fin D) (g : Fin n → ℝ) {B t : ℝ} (hB : 0 < B)
    (hg : ∀ l, |g l| ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ 2 * n * B) :
    ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ |devSum c g col|)).card : ℝ) ≤
      2 * Real.exp (-t ^ 2 / (4 * n * D * B ^ 2)) * (D : ℝ) ^ n := by
  have hgneg : ∀ l, |(fun l => -g l) l| ≤ B := fun l => by simpa [abs_neg] using hg l
  have hup := count_upper hn hD c g hB hg ht0 ht
  have hlo := count_upper hn hD c (fun l => -g l) hB hgneg ht0 ht
  have hsub : Finset.univ.filter (fun col : Fin n → Fin D => t ≤ |devSum c g col|) ⊆
      Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c g col) ∪
      Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c (fun l => -g l) col) := by
    intro col hcol
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, devSum_neg_data] at hcol ⊢
    rcases le_abs.mp hcol with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcard : ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ |devSum c g col|)).card : ℝ) ≤
      ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c g col)).card : ℝ) +
      ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c (fun l => -g l) col)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hlo' : ((Finset.univ.filter (fun col : Fin n → Fin D => t ≤ devSum c (fun l => -g l) col)).card : ℝ)
      ≤ Real.exp (-t ^ 2 / (4 * n * D * B ^ 2)) * (D : ℝ) ^ n := hlo
  linarith

end GwExponent.Algebra
