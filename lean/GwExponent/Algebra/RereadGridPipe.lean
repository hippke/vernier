-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadPipe
import GwExponent.Algebra.RereadOrders

/-!
# Row/column and decimation order pairs (package `RereadGridPipe`)

Source: PIPE2.md Cor. 2.2 (row-major versus column-major: `p S ≥ c ζ^{7/2} √n / h⁸`) and TWOPASS.md Prop. A4 (a)
(decimation by `d`: `p S ≥ c ζ⁴ n/((d+1) h¹⁰)`) and (b) (rows then columns on a `q₁ × q₂` grid:
`p S ≥ c ζ^{7/2} n/((q₁ + q₂) h⁸)`), in the acceptance-gap form with explicit constants. The choice of the block
parameter (`k` grid classes, `K` intervals) is left to the user of the theorem: any `k` with `12800 h⁴ ≤ Δ² k²`
(e.g. `k = ⌈114 h²/Δ⌉`), any `K` with `6400 h⁴ ≤ Δ² K`.

Statements (`n = m³`, every stage order is one of the two orders of the pair, `p = S.length ≥ 1` stages):
* `rowcol_bound`: `q₁ q₂ = n`, `1 ≤ k ≤ min q₁ q₂`, `12800 h⁴ ≤ Δ² k²`:
  `rereadC Δ · n/h⁶ ≤ 2 p k (q₁ + q₂) · log₂ |St|`.
  (With `q₁ = q₂ = √n` and `k ≈ 114 h²/Δ`: `p log₂|St| ≥ c Δ³ √n/h⁸`.)
* `decim_bound`: `1 ≤ K ≤ n`, `1 ≤ d`, `6400 h⁴ ≤ Δ² K`: `rereadC Δ · n/h⁶ ≤ 2 p d K · log₂ |St|`.
  (With `K ≈ 6400 h⁴/Δ²`: `p log₂|St| ≥ c Δ⁶ n/(d h¹⁰)`.)

Proof plan.
* `rowcol_bound`: `pipeline_switch_bound` with `blk = gridBlk m q₁ q₂ k`, `ℓ = 2 (q₁/k + 1)(q₂/k + 1)` (`gridBlk_card`).
  Check `hℓh`: `q/k + 1 ≤ 2q/k` as reals for `k ≤ q` (`Nat.cast_div_le`), so `ℓ ≤ 8 q₁ q₂/k² = 8n/k²` and
  `ℓ h⁴ ≤ 8 n h⁴/k² ≤ Δ² n/1600` from `12800 h⁴ ≤ Δ² k²`. Each stage contributes `switches + 1 ≤ k max(q₁, q₂)
  ≤ k (q₁ + q₂)` (`timeOrder_grid_switches`, `colOrder_grid_switches`, case on the order), so the sum plus one is
  `≤ p k (q₁+q₂) + 1 ≤ 2 p k (q₁ + q₂)` (`List.sum_le_card_nsmul`). Multiply by `log₂|St| ≥ 0`.
* `decim_bound`: `blk = intBlk m K`, `ℓ = 2 (n/K + 1) ≤ 4 n/K` (`K ≤ n`), `ℓ h⁴ ≤ 4 n h⁴/K ≤ Δ² n/1600`;
  stages contribute `≤ K ≤ d K` (time order) or `≤ d K` (`decOrder_int_switches`); total `≤ p d K + 1 ≤ 2 p d K`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem rowcol_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (q₁ q₂ k : ℕ) (hq : q₁ * q₂ = m ^ 3) (hk : 1 ≤ k)
    (hk₁ : k ≤ q₁) (hk₂ : k ≤ q₂) (hkh : 12800 * h ^ 4 ≤ Δ ^ 2 * (k : ℝ) ^ 2)
    {St : Type*} [Fintype St] [DecidableEq St] (init : St) (S : List (Machine (CIdx m) St × List (CIdx m)))
    (hS : S ≠ []) (hord : ∀ ML ∈ S, ML.2 = timeOrder m ∨ ML.2 = colOrder m q₁ q₂) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤
      2 * S.length * k * ((q₁ : ℝ) + q₂) * Real.logb 2 (Fintype.card St) := by
  have hq1 : 1 ≤ q₁ := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) / k := (one_le_div hk0).mpr (by exact_mod_cast hk₁)
  have hy1 : (1 : ℝ) ≤ (q₂ : ℝ) / k := (one_le_div hk0).mpr (by exact_mod_cast hk₂)
  have hA : ((q₁ / k : ℕ) : ℝ) ≤ (q₁ : ℝ) / k := Nat.cast_div_le
  have hB : ((q₂ / k : ℕ) : ℝ) ≤ (q₂ : ℝ) / k := Nat.cast_div_le
  have hqR : (q₁ : ℝ) * q₂ = (m : ℝ) ^ 3 := by exact_mod_cast hq
  have hℓR : ((2 * (q₁ / k + 1) * (q₂ / k + 1) : ℕ) : ℝ) ≤ 8 * (m : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
    have h1 : ((q₁ / k : ℕ) : ℝ) + 1 ≤ 2 * ((q₁ : ℝ) / k) := by linarith
    have h2 : ((q₂ / k : ℕ) : ℝ) + 1 ≤ 2 * ((q₂ : ℝ) / k) := by linarith
    have a0 : (0 : ℝ) ≤ ((q₁ / k : ℕ) : ℝ) + 1 := by positivity
    push_cast
    calc (2 : ℝ) * (((q₁ / k : ℕ) : ℝ) + 1) * (((q₂ / k : ℕ) : ℝ) + 1)
        ≤ 2 * (2 * ((q₁ : ℝ) / k)) * (2 * ((q₂ : ℝ) / k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
      _ = 8 * (m : ℝ) ^ 3 / (k : ℝ) ^ 2 := by rw [← hqR]; field_simp; ring
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hkey : 8 * (m : ℝ) ^ 3 / (k : ℝ) ^ 2 * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hkh hm3]
  have hℓh : ((2 * (q₁ / k + 1) * (q₂ / k + 1) : ℕ) : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_right hℓR (by positivity)) hkey
  have hbase := pipeline_switch_bound hΔ hΔ1 m hm h hh hβ (gridBlk m q₁ q₂ k)
    (2 * (q₁ / k + 1) * (q₂ / k + 1)) (gridBlk_card m q₁ q₂ k hq hk) hℓh init S hS accept hgap
  -- every stage contributes at most `k (q₁ + q₂)` (switches + 1)
  have hsum_le : (S.map (fun ML => switches (gridBlk m q₁ q₂ k) ML.2 + 1)).sum ≤
      S.length * (k * (q₁ + q₂)) := by
    have hle : ∀ x ∈ S.map (fun ML => switches (gridBlk m q₁ q₂ k) ML.2 + 1), x ≤ k * (q₁ + q₂) := by
      intro x hx
      obtain ⟨ML, hML, rfl⟩ := List.mem_map.mp hx
      show switches (gridBlk m q₁ q₂ k) ML.2 + 1 ≤ k * (q₁ + q₂)
      rcases hord ML hML with h' | h'
      · rw [h']
        exact le_trans (timeOrder_grid_switches m q₁ q₂ k hm hq hk) (Nat.mul_le_mul le_rfl (by omega))
      · rw [h']
        exact le_trans (colOrder_grid_switches m q₁ q₂ k hm hq hk) (Nat.mul_le_mul le_rfl (by omega))
    have := List.sum_le_length_nsmul _ _ hle
    simpa [List.length_map, smul_eq_mul] using this
  have hsumR : ((S.map (fun ML => switches (gridBlk m q₁ q₂ k) ML.2 + 1)).sum : ℝ) ≤
      (S.length : ℝ) * ((k : ℝ) * ((q₁ : ℝ) + q₂)) := by
    exact_mod_cast hsum_le
  set T := (S.map (fun ML => switches (gridBlk m q₁ q₂ k) ML.2 + 1)).sum with hT
  have hp1 : (1 : ℝ) ≤ S.length := by
    exact_mod_cast (show 1 ≤ S.length by have := List.length_pos_of_ne_nil hS; omega)
  have hq1R : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1
  have hq2R : (0 : ℝ) ≤ (q₂ : ℝ) := by positivity
  have hkq : (1 : ℝ) ≤ (k : ℝ) * ((q₁ : ℝ) + q₂) :=
    one_le_mul_of_one_le_of_one_le hk1R (by linarith)
  have hP : (1 : ℝ) ≤ (S.length : ℝ) * ((k : ℝ) * ((q₁ : ℝ) + q₂)) :=
    one_le_mul_of_one_le_of_one_le hp1 hkq
  have hfin : ((T + 1 : ℕ) : ℝ) ≤ 2 * (S.length : ℝ) * (k : ℝ) * ((q₁ : ℝ) + q₂) := by
    push_cast
    have e : 2 * (S.length : ℝ) * (k : ℝ) * ((q₁ : ℝ) + q₂) =
        2 * ((S.length : ℝ) * ((k : ℝ) * ((q₁ : ℝ) + q₂))) := by ring
    rw [e]
    linarith
  have hcard : (1 : ℝ) ≤ (Fintype.card St : ℝ) := by
    have : Nonempty St := ⟨init⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card St)
  have hL : 0 ≤ Real.logb 2 (Fintype.card St) := Real.logb_nonneg (by norm_num) hcard
  exact le_trans hbase (mul_le_mul_of_nonneg_right hfin hL)

theorem decim_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) (hKn : K ≤ m ^ 3)
    (hKh : 6400 * h ^ 4 ≤ Δ ^ 2 * (K : ℝ))
    {St : Type*} [Fintype St] [DecidableEq St] (init : St) (S : List (Machine (CIdx m) St × List (CIdx m)))
    (hS : S ≠ []) (hord : ∀ ML ∈ S, ML.2 = timeOrder m ∨ ML.2 = decOrder m d) (accept : St → Bool)
    (hgap : Δ ≤ oGap (chirpMean m h) (OMachine.pipeline init S accept)) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ 2 * S.length * d * (K : ℝ) * Real.logb 2 (Fintype.card St) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKnR : (K : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hKn
  have hx1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 / K := (one_le_div hK0).mpr hKnR
  have hA : ((m ^ 3 / K : ℕ) : ℝ) ≤ (m : ℝ) ^ 3 / K := by
    have := (Nat.cast_div_le : ((m ^ 3 / K : ℕ) : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) / K)
    push_cast at this
    exact this
  have hℓR : ((2 * (m ^ 3 / K + 1) : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 3 / K := by
    have h1 : ((m ^ 3 / K : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) ^ 3 / K) := by linarith
    have e : 4 * (m : ℝ) ^ 3 / K = 2 * (2 * ((m : ℝ) ^ 3 / K)) := by ring
    push_cast
    linarith [e]
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hkey : 4 * (m : ℝ) ^ 3 / K * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_right hKh hm3]
  have hℓh : ((2 * (m ^ 3 / K + 1) : ℕ) : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_right hℓR (by positivity)) hkey
  have hbase := pipeline_switch_bound hΔ hΔ1 m hm h hh hβ (intBlk m K)
    (2 * (m ^ 3 / K + 1)) (intBlk_card m K hm hK) hℓh init S hS accept hgap
  -- every stage contributes at most `d K` (switches + 1)
  have hsum_le : (S.map (fun ML => switches (intBlk m K) ML.2 + 1)).sum ≤ S.length * (d * K) := by
    have hle : ∀ x ∈ S.map (fun ML => switches (intBlk m K) ML.2 + 1), x ≤ d * K := by
      intro x hx
      obtain ⟨ML, hML, rfl⟩ := List.mem_map.mp hx
      show switches (intBlk m K) ML.2 + 1 ≤ d * K
      rcases hord ML hML with h' | h'
      · rw [h']
        exact le_trans (timeOrder_int_switches m K hm hK) (le_mul_of_one_le_left (Nat.zero_le K) hd)
      · rw [h']
        exact decOrder_int_switches m K d hm hK hd
    have := List.sum_le_length_nsmul _ _ hle
    simpa [List.length_map, smul_eq_mul] using this
  have hsumR : ((S.map (fun ML => switches (intBlk m K) ML.2 + 1)).sum : ℝ) ≤
      (S.length : ℝ) * ((d : ℝ) * (K : ℝ)) := by
    exact_mod_cast hsum_le
  set T := (S.map (fun ML => switches (intBlk m K) ML.2 + 1)).sum with hT
  have hp1 : (1 : ℝ) ≤ S.length := by
    exact_mod_cast (show 1 ≤ S.length by have := List.length_pos_of_ne_nil hS; omega)
  have hdK : (1 : ℝ) ≤ (d : ℝ) * (K : ℝ) := one_le_mul_of_one_le_of_one_le hd1R hK1R
  have hP : (1 : ℝ) ≤ (S.length : ℝ) * ((d : ℝ) * (K : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hp1 hdK
  have hfin : ((T + 1 : ℕ) : ℝ) ≤ 2 * (S.length : ℝ) * (d : ℝ) * (K : ℝ) := by
    push_cast
    have e : 2 * (S.length : ℝ) * (d : ℝ) * (K : ℝ) = 2 * ((S.length : ℝ) * ((d : ℝ) * (K : ℝ))) := by
      ring
    rw [e]
    linarith
  have hcard : (1 : ℝ) ≤ (Fintype.card St : ℝ) := by
    have : Nonempty St := ⟨init⟩
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card St)
  have hL : 0 ≤ Real.logb 2 (Fintype.card St) := Real.logb_nonneg (by norm_num) hcard
  exact le_trans hbase (mul_le_mul_of_nonneg_right hfin hL)

end GwExponent.Algebra
