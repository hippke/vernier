-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcScale

/-!
# Yc package `YcCount`: the number of classes is `O(log² T)`

Statements (`n_T = ycNT T`):
* `yc_idx_card_le`: `#(ycIdx k T) ≤ k³ (21 n_T + 2)(20 n_T)`.
* `yc_count_bound`: for `3 ≤ k ≤ 5`, `T ≥ 2`: `(#(ycIdx k T) + 1)^{6/k} ≤ ycCN (1 + log T)⁴` (`ycCN = 5·10¹⁰`).

Source: EXTENSION.md B2 ("The remaining scales cost at most `O((1+log T)²)`"); architect plan step 4
(`a = 4` for the `q`-th power).

Proof plan:
* `yc_idx_card_le`: `Finset.card_filter_le`, `Finset.card_product` (four times), `Finset.card_univ`, `Fintype.card_fin`,
  `Int.card_Icc`: `(n_T + 1 + 1 - (-20 n_T)).toNat = 21 n_T + 2` and `(-1 + 1 - (-20 n_T)).toNat = 20 n_T` (`omega` after
  `Int.toNat_ofNat`-style rewriting); cast to `ℝ` (`Nat.cast_le`, `push_cast`).
* `yc_count_bound`: let `N = #(ycIdx k T) + 1 ≥ 1`. Real bound: with `L = log T ≥ 0` (`Real.log_nonneg`) and
  `n_T ≤ 2L + 1` (`yc_nT_le`): `21 n_T + 2 ≤ 42(1 + L)`, `20 n_T ≤ 40(1 + L)`, `k³ ≤ 125`, so
  `N ≤ 125 · 42 · 40 (1+L)² + 1 ≤ 210001 (1+L)²` (`1 ≤ (1+L)²`, `nlinarith`/`gcongr`).
  Exponent: `6/k ≤ 2` and `1 ≤ N`, so `N^{6/k} ≤ N^2` (`ENNReal.rpow_le_rpow_of_exponent_le` with `1 ≤ (N : ℝ≥0∞)`,
  `ENNReal.rpow_two`/`ENNReal.rpow_natCast`). Then `(N:ℝ≥0∞)^2 = ofReal ((N:ℝ)^2)` (`ENNReal.ofReal_pow`,
  `ENNReal.ofReal_natCast`) and `(N:ℝ)^2 ≤ 210001² (1+L)⁴ ≤ ycCN (1+L)⁴` (`pow_le_pow_left₀`, `norm_num [ycCN]`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The exact cardinality of the product of the four index factors, in naturals. -/
private lemma yc_idx_card_nat (k : ℕ) (T : ℝ) :
    (ycIdx k T).card ≤ k * (k * (k * ((21 * ycNT T + 2) * (20 * ycNT T)))) := by
  have hA : (-(20 * (ycNT T : ℤ)) : ℤ) ≤ (ycNT T : ℤ) + 1 + 1 := by omega
  have hcard :
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ
        Finset.Icc (-(20 * (ycNT T : ℤ))) ((ycNT T : ℤ) + 1) ×ˢ
          Finset.Icc (-(20 * (ycNT T : ℤ))) (-1) : Finset (YcIdx k)).card
        = k * (k * (k * ((21 * ycNT T + 2) * (20 * ycNT T)))) := by
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have h1 : ((ycNT T : ℤ) + 1 + 1 - -(20 * (ycNT T : ℤ))).toNat = 21 * ycNT T + 2 := by omega
    have h2 : (-1 + 1 - -(20 * (ycNT T : ℤ))).toNat = 20 * ycNT T := by omega
    rw [h1, h2]
  calc (ycIdx k T).card
      ≤ _ := Finset.card_filter_le _ _
    _ = _ := hcard

theorem yc_idx_card_le (k : ℕ) (T : ℝ) :
    ((ycIdx k T).card : ℝ) ≤ (k : ℝ) ^ 3 * (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) := by
  have h := yc_idx_card_nat k T
  have hR : ((ycIdx k T).card : ℝ) ≤ ((k * (k * (k * ((21 * ycNT T + 2) * (20 * ycNT T))))  : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  push_cast at hR
  calc ((ycIdx k T).card : ℝ)
      ≤ (k : ℝ) * ((k : ℝ) * ((k : ℝ) * ((21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ))))) := hR
    _ = (k : ℝ) ^ 3 * (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) := by ring

theorem yc_count_bound {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) {T : ℝ} (hT : 2 ≤ T) :
    (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) ^ ((6 : ℝ) / k) ≤ ENNReal.ofReal (ycCN * (1 + Real.log T) ^ 4) := by
  -- real bounds
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hn : (ycNT T : ℝ) ≤ 2 * Real.log T + 1 := yc_nT_le (by linarith)
  have hn0 : (0 : ℝ) ≤ (ycNT T : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hkcube : (k : ℝ) ^ 3 ≤ 125 := by
    have := pow_le_pow_left₀ hk0 hk5' 3
    norm_num at this
    linarith
  have hc := yc_idx_card_le k T
  have h21 : 21 * (ycNT T : ℝ) + 2 ≤ 42 * (1 + Real.log T) := by linarith
  have h20 : 20 * (ycNT T : ℝ) ≤ 40 * (1 + Real.log T) := by linarith
  have hA0 : 0 ≤ (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) := by
    apply mul_nonneg <;> linarith
  have hprod : (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) ≤
      (42 * (1 + Real.log T)) * (40 * (1 + Real.log T)) :=
    mul_le_mul h21 h20 (by linarith) (by linarith)
  have hmid : (k : ℝ) ^ 3 * (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) ≤
      125 * ((42 * (1 + Real.log T)) * (40 * (1 + Real.log T))) := by
    have e : (k : ℝ) ^ 3 * (21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)) =
        (k : ℝ) ^ 3 * ((21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ))) := by ring
    rw [e]
    calc (k : ℝ) ^ 3 * ((21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ)))
        ≤ 125 * ((21 * (ycNT T : ℝ) + 2) * (20 * (ycNT T : ℝ))) :=
          mul_le_mul_of_nonneg_right hkcube hA0
      _ ≤ 125 * ((42 * (1 + Real.log T)) * (40 * (1 + Real.log T))) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
  have hsq1 : (1 : ℝ) ≤ (1 + Real.log T) ^ 2 := one_le_pow₀ (by linarith)
  -- the count bound N ≤ 210001 (1 + log T)²
  have hN : ((ycIdx k T).card : ℝ) + 1 ≤ 210001 * (1 + Real.log T) ^ 2 := by
    nlinarith
  have hN0 : (0 : ℝ) ≤ ((ycIdx k T).card : ℝ) + 1 := by positivity
  -- the N^(6/k) ≤ N^2 step in ℝ≥0∞
  have hN1 : (1 : ℝ≥0∞) ≤ (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hexp : (6 : ℝ) / k ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hstep1 : (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) ^ ((6 : ℝ) / k) ≤
      (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le hN1 hexp
  have hreal : (((ycIdx k T).card + 1 : ℕ) : ℝ) ^ 2 ≤ ycCN * (1 + Real.log T) ^ 4 := by
    have hsq : (((ycIdx k T).card + 1 : ℕ) : ℝ) ≤ 210001 * (1 + Real.log T) ^ 2 := by
      push_cast
      exact hN
    have hsq2 := pow_le_pow_left₀ (by positivity) hsq 2
    have e : (210001 * (1 + Real.log T) ^ 2) ^ 2 = 210001 ^ 2 * (1 + Real.log T) ^ 4 := by ring
    rw [e] at hsq2
    have h4 : (0 : ℝ) ≤ (1 + Real.log T) ^ 4 := by positivity
    have hcn : (210001 : ℝ) ^ 2 ≤ ycCN := by
      unfold ycCN
      norm_num
    calc (((ycIdx k T).card + 1 : ℕ) : ℝ) ^ 2 ≤ 210001 ^ 2 * (1 + Real.log T) ^ 4 := hsq2
      _ ≤ ycCN * (1 + Real.log T) ^ 4 := mul_le_mul_of_nonneg_right hcn h4
  calc (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) ^ ((6 : ℝ) / k)
      ≤ (((ycIdx k T).card + 1 : ℕ) : ℝ≥0∞) ^ (2 : ℝ) := hstep1
    _ = ENNReal.ofReal ((((ycIdx k T).card + 1 : ℕ) : ℝ) ^ 2) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (ycCN * (1 + Real.log T) ^ 4) := ENNReal.ofReal_le_ofReal hreal

end GwExponent.Algebra
