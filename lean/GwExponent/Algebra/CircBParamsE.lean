-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBTail
import GwExponent.Algebra.CircJBounds

/-!
# The degree-window error tends to zero (package `CircBParamsE`)

For fixed `a > 1/2`, `c > 0` and all large `m` (`h = hPow a m`, `J = J_crit`): `winErr m h (J - 1) ≤ c/2`.
So the corrected window `[J_crit - 1, ·]` carries half of any mean shift `Δ ≥ c σ` (H3 automatic, CircBH3).
Source: LOWER.md Lemma 1.5 (corrected in part A: the window starts at `J_crit - 1`), CANCEL.md Thm B proof
("`Δ ≤ o(σ) + ∑_{j ≥ J} E|F_j|`").

Proof plan. `C_0 = 729 Cbox8`. Choose `δ = min (1/4) (c² / (64 C_0))`.
1. `Jcrit_bounds` with `K = 25` and this `δ`: `25 ≤ J ≤ δ L` (`L = log m³`). For `L ≥ 1`: `h = L^a ≥ 1` and
   `h² = L^{2a} ≥ L`, so `(J - 1)/h² ≤ J/L ≤ δ ≤ 1/4` and `J - 1 - 1 < h²` (as in `circ_params` step 1).
2. `winErr_le` (CircBTail) at `j0 = J - 1 ≥ 9`, with `(J - 1 : ℕ) - 1 = J - 2` and cast `((J - 1 : ℕ) : ℝ) - 1 = J - 2`.
   Second term: `lamJ_Jcrit_sub_two` gives `λ_{J-2} ≤ (J - 1)/h² ≤ δ`; denominator `1 - √((J-2)/h²) ≥ 1 - √δ ≥ 1/2`;
   so the term is `≤ 2 √(C_0 δ) ≤ 2 √(c²/64) = c/4`.
3. First term `7 √260 h⁷ / √m ≤ c/4` for large `m`: `h⁷ = L^{7a}` and `L = 3 log m`; polylog against `√m`
   (`Real.isLittleO_log_rpow_atTop` or `Real.tendsto_pow_log_div_mul_add_atTop`, or the explicit
   `exp_dom_aux` pattern of CircParams: `log m ≤ (m^{1/(28a)})·C`), `Filter.eventually_atTop`.
4. Add: `≤ c/4 + c/4 = c/2`. `N0 = max (thresholds) 2`.
-/

open Finset

namespace GwExponent.Algebra

/-- The first-term threshold: `(log m³)^{7a} / √m ≤ κ` for all large `m`, since `(log x)^s = o(x^{1/6})`
with `x = m³` and `(m³)^{1/6} = √m`. -/
private lemma circB_first_term_small {a κ : ℝ} (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Real.log ((m : ℝ) ^ 3) ^ (7 * a) / Real.sqrt (m : ℝ) ≤ κ := by
  have hb := (isLittleO_log_rpow_rpow_atTop (7 * a) (by norm_num : (0 : ℝ) < 1 / 6)).bound hκ
  have hT : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 3) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hT.eventually hb)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmN : ‖Real.log ((m : ℝ) ^ 3) ^ (7 * a)‖ ≤ κ * ‖((m : ℝ) ^ 3) ^ (1 / 6 : ℝ)‖ :=
    hN m (le_trans (le_max_left _ _) hm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := Real.log_nonneg hm3
  have hroot : ((m : ℝ) ^ 3) ^ (1 / 6 : ℝ) = Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hroot] at hmN
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hsq]
  exact hmN

theorem circB_params_err {a c : ℝ} (ha : 1 / 2 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → winErr m (hPow a m) (Jcrit m (hPow a m) - 1) ≤ c / 2 := by
  -- constants: `C0 = 729 Cbox8`, `δ = min (1/4) (c²/(64 C0))`
  have hCbox : (0 : ℝ) < (Cbox8 : ℝ) := by
    have : 0 < Cbox8 := by norm_num [Cbox8]
    exact_mod_cast this
  have hC0 : (0 : ℝ) < 729 * (Cbox8 : ℝ) := mul_pos (by norm_num) hCbox
  have hδpos : (0 : ℝ) < min (1 / 4) (c ^ 2 / (64 * (729 * (Cbox8 : ℝ)))) :=
    lt_min (by norm_num) (div_pos (pow_pos hc 2) (mul_pos (by norm_num) hC0))
  set δ : ℝ := min (1 / 4) (c ^ 2 / (64 * (729 * (Cbox8 : ℝ)))) with hδdef
  have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδc : δ ≤ c ^ 2 / (64 * (729 * (Cbox8 : ℝ))) := min_le_right _ _
  have hδ2 : (729 * (Cbox8 : ℝ)) * δ ≤ c ^ 2 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hδc hC0.le
    have h2 : (729 * (Cbox8 : ℝ)) * (c ^ 2 / (64 * (729 * (Cbox8 : ℝ)))) = c ^ 2 / 64 := by
      field_simp
    linarith
  -- `√(729 Cbox8) √δ ≤ c/8`
  have hsqrtC : Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt δ ≤ c / 8 := by
    rw [← Real.sqrt_mul hC0.le]
    calc Real.sqrt (729 * (Cbox8 : ℝ) * δ) ≤ Real.sqrt ((c / 8) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (c / 8) ^ 2 = c ^ 2 / 64 by ring]; exact hδ2)
      _ = c / 8 := Real.sqrt_sq (by positivity)
  -- threshold for the first term
  set κ : ℝ := c / (28 * Real.sqrt 260) with hκdef
  have hs260 : 0 < Real.sqrt 260 := Real.sqrt_pos.2 (by norm_num)
  have hκ : 0 < κ := div_pos hc (mul_pos (by norm_num) hs260)
  obtain ⟨N2, hN2⟩ := circB_first_term_small hκ
  obtain ⟨N1, hN1⟩ := Jcrit_bounds ha 25 hδpos
  refine ⟨max N1 (max N2 1), fun m hm => ?_⟩
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hmN2 : N2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  obtain ⟨hKJ, hJδ⟩ := hN1 m hmN1
  set L : ℝ := Real.log ((m : ℝ) ^ 3) with hLdef
  set J := Jcrit m (hPow a m) with hJdef
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hL0 : 0 ≤ L := Real.log_nonneg (one_le_pow₀ hmR)
  have hδ1 : δ ≤ 1 := by linarith
  have hJ25 : 25 ≤ J := hKJ
  have hJ25R : (25 : ℝ) ≤ J := by exact_mod_cast hJ25
  have hJL : (J : ℝ) ≤ L := le_trans hJδ (mul_le_of_le_one_left hL0 hδ1)
  have hL1 : (1 : ℝ) ≤ L := by linarith
  -- the chirp amplitude: `h = L^a ≥ 1` and `L ≤ h²`
  have hh : hPow a m = L ^ a := rfl
  have hh1 : (1 : ℝ) ≤ hPow a m := by
    rw [hh]; exact Real.one_le_rpow hL1 (by linarith)
  have hh0 : (0 : ℝ) < hPow a m := by linarith
  have hsq : (hPow a m) ^ 2 = L ^ (2 * a) := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  have hLh : L ≤ hPow a m ^ 2 := by
    rw [hsq]
    have h1 : L ^ (1 : ℝ) ≤ L ^ (2 * a) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_one] at h1
    exact h1
  -- the window `[J - 1, ·]`: `j0 = J - 1 ≥ 9` and `j0 - 1 < h²`
  have hJ1cast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : ((J - 1 : ℕ) : ℝ) - 1 < hPow a m ^ 2 := by rw [hJ1cast]; linarith
  have hwin := winErr_le m hm1 hh1 (j0 := J - 1) (by omega) hρ
  have hidx : J - 1 - 1 = J - 2 := by omega
  rw [hidx, hJ1cast] at hwin
  -- term A: `7 √260 h⁷ / √m ≤ c/4`
  have hA0 : (hPow a m) ^ 7 = L ^ (7 * a) := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  have hq : (hPow a m) ^ 7 / Real.sqrt (m : ℝ) ≤ κ := by
    rw [hA0]; exact hN2 m hmN2
  have hA : 7 * Real.sqrt 260 * hPow a m ^ 7 / Real.sqrt (m : ℝ) ≤ c / 4 := by
    calc 7 * Real.sqrt 260 * hPow a m ^ 7 / Real.sqrt (m : ℝ)
        = 7 * Real.sqrt 260 * (hPow a m ^ 7 / Real.sqrt (m : ℝ)) := by ring
      _ ≤ 7 * Real.sqrt 260 * κ :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = c / 4 := by
          rw [hκdef]
          field_simp
          ring
  -- term B: the λ-term at `J - 2` and the denominator
  have hlam := lamJ_Jcrit_sub_two hm1 hh0.ne' (show 2 ≤ J by omega)
  have hq1 : ((J : ℝ) - 1) / hPow a m ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : δ * L ≤ δ * hPow a m ^ 2 := mul_le_mul_of_nonneg_left hLh hδpos.le
    linarith
  have hq2 : ((J : ℝ) - 1 - 1) / hPow a m ^ 2 ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hq1
  have hsq1 : Real.sqrt (lamJ m (hPow a m) (J - 2)) ≤ Real.sqrt δ :=
    Real.sqrt_le_sqrt (le_trans hlam hq1)
  have hsq2 : Real.sqrt (((J : ℝ) - 1 - 1) / hPow a m ^ 2) ≤ Real.sqrt δ :=
    Real.sqrt_le_sqrt hq2
  have hsδ : Real.sqrt δ ≤ 1 / 2 := by
    have h1 : Real.sqrt δ ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hden : 1 / 2 ≤ 1 - Real.sqrt (((J : ℝ) - 1 - 1) / hPow a m ^ 2) := by linarith
  have hB : Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt (lamJ m (hPow a m) (J - 2)) /
      (1 - Real.sqrt (((J : ℝ) - 1 - 1) / hPow a m ^ 2)) ≤ c / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt (lamJ m (hPow a m) (J - 2)) ≤
        Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt δ :=
      mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
    have h2 : c / 4 * (1 / 2) ≤ c / 4 * (1 - Real.sqrt (((J : ℝ) - 1 - 1) / hPow a m ^ 2)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    linarith
  linarith [hwin, hA, hB]

end GwExponent.Algebra
