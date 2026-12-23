-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Smallness of `η = etaRnd m d` (package `CCSEta`)

There is `N0` such that for all `m ≥ N0` and all `d ≥ 4` with `2^d ≤ L = log(m³)`:
`(2^d + 1) η ≤ 1/100` and `m⁶ ((2^d + 1) η)^(2^d) ≤ 1/100`, `η = etaRnd m d`.

Source: CCSPREAD Cor 4 ("(D+1)η → 0", "N((D+1)η)^D ≤ n² ((D+1)η)^16 → 0").

Proof plan (all for `m ≥ 3`, so `L ≥ 1`; write `D = 2^d`).
* `η² = 4 D log(4 D m¹²)/m³` (`etaRnd`, `Real.sq_sqrt`, radicand `≥ 0`).
  `log(4 D m¹²) ≤ log 4 + log L + 4L ≤ 2 + 5L ≤ 7L` (`Real.log_mul`, `Real.log_pow`, `Real.log_le_sub_one_of_pos`,
  `Real.log_le_log`, `Real.log_two_lt_d9`), so `η² ≤ 28 L² / m³` and `(D+1)² η² ≤ 4L² · 28 L² / m³ = 112 L⁴/m³`
  (`D + 1 ≤ 2L`).
* `(D+1)η ≤ 1/100` iff `(D+1)²η² ≤ 10⁻⁴` (`Real.sqrt_le_sqrt`/`pow_le_pow_left`, `abs_le_of_sq_le_sq'`).
* `((D+1)η)^D ≤ ((D+1)η)^16` (`pow_le_pow_of_le_one`, `0 ≤ (D+1)η ≤ 1`, `16 ≤ D`) `= ((D+1)²η²)^8 ≤ (112 L⁴/m³)^8`;
  so it suffices that `m⁶ (112 L⁴/m³)^8 = 112⁸ L³² / m¹⁸ ≤ 1/100` and `112 L⁴/m³ ≤ 10⁻⁴`.
* Both follow from `L^32 / m → 0`: `L = 3 log m` and `(log m)^k / m → 0`
  (`Real.tendsto_pow_log_div_mul_add_atTop` with `a = 1, b = 0`, or `isLittleO_log_rpow_atTop`), composed with
  `tendsto_natCast_atTop_atTop`; get `N0` from `Filter.eventually_atTop`.
-/

open Finset

namespace GwExponent.Algebra

/-- Eventually (in `m`) the bound `(3 log m)^32 ≤ m / (100 · 112⁸)` holds, and `m ≥ 3`.
Source of the limit: `(log x)^32 / x → 0` (`Real.tendsto_pow_log_div_mul_add_atTop`). -/
private lemma etaSm_eventually :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 3 ≤ m ∧
      (3 * Real.log (m : ℝ)) ^ 32 ≤ (1 / (100 * 112 ^ 8)) * (m : ℝ) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 32 one_ne_zero
  have hev : ∀ᶠ x in Filter.atTop, Real.log x ^ 32 / (1 * x + 0) < (1 / (100 * 112 ^ 8)) / 3 ^ 32 :=
    h.eventually (gt_mem_nhds (by positivity))
  have hev' : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log (m : ℝ) ^ 32 / (1 * (m : ℝ) + 0) < (1 / (100 * 112 ^ 8)) / 3 ^ 32 :=
    tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop 3).and hev')
  refine ⟨N0, fun m hm => ?_⟩
  obtain ⟨h3, h1⟩ := hN0 m hm
  refine ⟨h3, ?_⟩
  have hm0 : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast h3
    linarith
  rw [one_mul, add_zero, div_lt_iff₀ hm0] at h1
  rw [mul_pow]
  have h2 : (3 : ℝ) ^ 32 * ((1 / (100 * 112 ^ 8)) / 3 ^ 32 * (m : ℝ)) = (1 / (100 * 112 ^ 8)) * (m : ℝ) := by
    field_simp
  calc (3 : ℝ) ^ 32 * Real.log (m : ℝ) ^ 32 ≤ 3 ^ 32 * ((1 / (100 * 112 ^ 8)) / 3 ^ 32 * (m : ℝ)) := by
        gcongr
    _ = (1 / (100 * 112 ^ 8)) * (m : ℝ) := h2

/-- Core estimate: for `m ≥ 3`, `d ≥ 4`, `2^d ≤ log(m³)` and `(3 log m)^32 ≤ m/(100·112⁸)`,
both bounds of the statement hold. -/
private lemma etaSm_bounds (m d : ℕ) (hm : 3 ≤ m) (hd : 4 ≤ d)
    (hD : (2 : ℝ) ^ d ≤ Real.log ((m : ℝ) ^ 3))
    (hK : (3 * Real.log (m : ℝ)) ^ 32 ≤ (1 / (100 * 112 ^ 8)) * (m : ℝ)) :
    ((2 : ℝ) ^ d + 1) * etaRnd m d ≤ 1 / 100 ∧
      (m : ℝ) ^ 6 * (((2 : ℝ) ^ d + 1) * etaRnd m d) ^ (2 ^ d) ≤ 1 / 100 := by
  have hx3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  have hx1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hx0.ne'
  -- log m > 1, hence L = 3 log m ≥ 3
  have hlog1 : 1 < Real.log (m : ℝ) := by
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    have h3 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at h3
    have : Real.log 3 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hx3
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 3 * Real.log (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (2 : ℝ) ^ d := ⟨_, rfl⟩
  have hLm : Real.log ((m : ℝ) ^ 3) = L := by
    rw [Real.log_pow, hLdef]
    push_cast
    ring
  rw [hLm, ← hDdef] at hD
  have hL1 : 1 ≤ L := by rw [hLdef]; linarith
  have hD16 : (16 : ℝ) ≤ D := by
    rw [hDdef]
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hD1 : 1 ≤ D := by linarith
  have hDL : D ≤ L := hD
  have hKL : L ^ 32 ≤ (1 / (100 * 112 ^ 8)) * (m : ℝ) := by
    rw [hLdef]
    exact hK
  -- log(4 D m¹²) ≤ 7 L
  have hlog2 := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogD : Real.log D ≤ D - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h12 : 12 * Real.log (m : ℝ) = 4 * L := by rw [hLdef]; ring
  have hlogprod : Real.log (4 * D * (m : ℝ) ^ 12) ≤ 7 * L := by
    rw [Real.log_mul (by positivity) (pow_pos hx0 12).ne', Real.log_mul (by linarith) (by linarith),
      Real.log_pow, hlog4]
    push_cast
    nlinarith
  have hX0 : 0 ≤ 4 * D * Real.log (4 * D * (m : ℝ) ^ 12) := by
    apply mul_nonneg (by linarith)
    apply Real.log_nonneg
    have := one_le_pow₀ hx1 (n := 12)
    nlinarith
  have hXnn : 0 ≤ 4 * (2 : ℝ) ^ d * Real.log (4 * (2 : ℝ) ^ d * (m : ℝ) ^ 12) / (m : ℝ) ^ 3 := by
    rw [← hDdef]
    exact div_nonneg hX0 (by positivity)
  have hη2 : etaRnd m d ^ 2 = 4 * D * Real.log (4 * D * (m : ℝ) ^ 12) / (m : ℝ) ^ 3 := by
    rw [hDdef]
    unfold etaRnd
    exact Real.sq_sqrt hXnn
  have hη0 : 0 ≤ etaRnd m d := by
    unfold etaRnd
    exact Real.sqrt_nonneg _
  have hη2le : etaRnd m d ^ 2 ≤ 28 * L ^ 2 / (m : ℝ) ^ 3 := by
    rw [hη2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hlogprod (by linarith : (0 : ℝ) ≤ 4 * D),
      mul_le_mul_of_nonneg_right hDL (by linarith : (0 : ℝ) ≤ L)]
  -- t = (D + 1) η satisfies t² ≤ 112 L⁴ / m³
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (D + 1) * etaRnd m d := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [htdef]
    exact mul_nonneg (by linarith) hη0
  have ht2 : t ^ 2 ≤ 112 * L ^ 4 / (m : ℝ) ^ 3 := by
    have h1 : (D + 1) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : t ^ 2 = (D + 1) ^ 2 * etaRnd m d ^ 2 := by
      rw [htdef]
      ring
    have h3 : (D + 1) ^ 2 * etaRnd m d ^ 2 ≤ (2 * L) ^ 2 * (28 * L ^ 2 / (m : ℝ) ^ 3) :=
      mul_le_mul h1 hη2le (by positivity) (by positivity)
    have h4 : (2 * L) ^ 2 * (28 * L ^ 2 / (m : ℝ) ^ 3) = 112 * L ^ 4 / (m : ℝ) ^ 3 := by
      ring
    linarith
  -- 112 L⁴ / m³ ≤ 10⁻⁴
  have hQ : 112 * L ^ 4 / (m : ℝ) ^ 3 ≤ 1 / 10 ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hL4 : L ^ 4 ≤ L ^ 32 := pow_le_pow_right₀ hL1 (by norm_num)
    have hxx : (m : ℝ) ≤ (m : ℝ) ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have hδ : (1 / (100 * 112 ^ 8)) * (m : ℝ) ≤ (1 / (100 * 112 ^ 8)) * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hxx (by norm_num)
    have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have ht : t ≤ 1 / 100 := by nlinarith
  -- the second bound
  have hexp16 : 16 ≤ 2 ^ d := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have htp : t ^ (2 ^ d) ≤ t ^ 16 := pow_le_pow_of_le_one ht0 (by linarith) hexp16
  have ht16 : t ^ 16 ≤ (112 * L ^ 4 / (m : ℝ) ^ 3) ^ 8 := by
    calc t ^ 16 = (t ^ 2) ^ 8 := by ring
      _ ≤ (112 * L ^ 4 / (m : ℝ) ^ 3) ^ 8 := pow_le_pow_left₀ (sq_nonneg t) ht2 8
  have hfin : (m : ℝ) ^ 6 * (112 * L ^ 4 / (m : ℝ) ^ 3) ^ 8 ≤ 1 / 100 := by
    have e : (m : ℝ) ^ 6 * (112 * L ^ 4 / (m : ℝ) ^ 3) ^ 8 = 112 ^ 8 * L ^ 32 / (m : ℝ) ^ 18 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hxx : (m : ℝ) ≤ (m : ℝ) ^ 18 := le_self_pow₀ hx1 (by norm_num)
    linarith
  have hteq : ((2 : ℝ) ^ d + 1) * etaRnd m d = t := by
    rw [htdef, hDdef]
  rw [hteq]
  refine ⟨ht, ?_⟩
  calc (m : ℝ) ^ 6 * t ^ (2 ^ d) ≤ (m : ℝ) ^ 6 * t ^ 16 :=
        mul_le_mul_of_nonneg_left htp (by positivity)
    _ ≤ (m : ℝ) ^ 6 * (112 * L ^ 4 / (m : ℝ) ^ 3) ^ 8 :=
        mul_le_mul_of_nonneg_left ht16 (by positivity)
    _ ≤ 1 / 100 := hfin

theorem eta_small :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ d : ℕ, 4 ≤ d → (2 : ℝ) ^ d ≤ Real.log ((m : ℝ) ^ 3) →
      ((2 : ℝ) ^ d + 1) * etaRnd m d ≤ 1 / 100 ∧
      (m : ℝ) ^ 6 * (((2 : ℝ) ^ d + 1) * etaRnd m d) ^ (2 ^ d) ≤ 1 / 100 := by
  obtain ⟨N0, hN0⟩ := etaSm_eventually
  refine ⟨N0, fun m hm d hd hD => ?_⟩
  obtain ⟨h3, hK⟩ := hN0 m hm
  exact etaSm_bounds m d h3 hd hD hK

end GwExponent.Algebra
