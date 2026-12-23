-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrParamsW
import GwExponent.Algebra.SpXParams

/-!
# Asymptotic parameters for Cor 1 (package `StrParams`)

For `h = L^a` (`a > 0`, `L = log m³`) and `jhi = jHi h m = ⌊e² h²⌋ + ⌊L⌋` (SpX's window top), for all large `m`:
`8 ≤ jhi ≤ L^{2a+2}`, `winErr m h 8 ≤ c/8`, and `∑_{jhi < j ≤ M} √(h^{2j}/j!) ≤ c/8` for every `M`.

Proof plan. `L → ∞` with `m` (`Real.log` monotone, `Real.tendsto_log_atTop` composed with `m ↦ m³`). `hPow a m ≥ 1`
for `L ≥ 1` (`Real.one_le_rpow`). High tail: `spx_part_ii hc` gives `L2`; with `spx_jHi_facts` (`e² h² < jhi + 1`,
`L < jhi + 1`). Low tail: `winErr_eight_le`, `h⁷ = L^{7a} ≤ L^{⌈7a⌉₊}` (`Real.rpow_natCast`, `Real.rpow_le_rpow_of_exponent_le`),
`√m = exp (L/6)` (`spx_m_exp`), and `spx_poly_exp_small ⌈7a⌉₊ (a := 1/6) (δ := c / (8 · 7 √260))`.
`8 ≤ jhi`: `⌊L⌋₊ ≥ 8` for `L ≥ 8` (`Nat.le_floor`). `jhi ≤ e² L^{2a} + L ≤ L^{2a+2}` for `L ≥ e² + 1`
(`h² = L^{2a}` by `Real.rpow_natCast`/`Real.rpow_mul`; `L^{2a+2} = L^{2a} L²`, `Real.rpow_add`, `L^{2a} ≥ 1`).
Take `N0` so that `L ≥ max (L2, 8, e² + 1, L0, 1)` (`Real.exp`-inverse: `m ≥ ⌈exp (L*/3)⌉₊`).
-/

open Finset Filter Topology

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `(L ^ a) ^ 2 = L ^ (2 a)` for `L ≥ 0`. -/
private lemma str_rpow_sq {a L : ℝ} (hL : 0 ≤ L) : (L ^ a) ^ 2 = L ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  push_cast
  ring

/-- `(L ^ a) ^ 7 = L ^ (7 a)` for `L ≥ 0`. -/
private lemma str_rpow_seven {a L : ℝ} (hL : 0 ≤ L) : (L ^ a) ^ 7 = L ^ (7 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  push_cast
  ring

/-- Upper bound of the window top: `jHi (hPow a m) m ≤ L ^ (2a + 2)` once `e² + 1 ≤ L`, `L = log (m³)`. -/
private lemma str_jHi_le {a : ℝ} (ha : 0 < a) {m : ℕ} {L : ℝ}
    (hL : Real.log ((m : ℝ) ^ 3) = L) (hL1 : Real.exp 2 + 1 ≤ L) :
    (jHi (hPow a m) m : ℝ) ≤ L ^ (2 * a + 2) := by
  have hexp := Real.exp_pos 2
  have hLpos : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hP : hPow a m = L ^ a := by unfold hPow; rw [hL]
  obtain ⟨-, -, hJ⟩ := spx_jHi_facts (hPow a m) m hL (by rw [hP]; exact Real.rpow_nonneg hL0 a) hL0
  rw [hP, str_rpow_sq hL0] at hJ
  have hp : 1 ≤ L ^ (2 * a) := Real.one_le_rpow hLpos (by positivity)
  have hsplit : L ^ (2 * a + 2) = L ^ (2 * a) * L ^ 2 := by
    rw [Real.rpow_add (by linarith), Real.rpow_two]
  rw [hP, hsplit]
  have hq : Real.exp 2 + L ≤ L ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ L ^ (2 * a)),
    mul_le_mul_of_nonneg_right hp hL0]

/-- Low tail: for `h = L ^ a`, `winErr m h 8 ≤ c / 8` once `L` is large (and `m ≥ 1`, `L = log (m³)`). -/
private lemma str_low_tail {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ L0 : ℝ, ∀ (m : ℕ) (L : ℝ), 1 ≤ m → Real.log ((m : ℝ) ^ 3) = L → L0 ≤ L →
      winErr m (hPow a m) 8 ≤ c / 8 := by
  have hs : (0 : ℝ) < Real.sqrt 260 := Real.sqrt_pos.2 (by norm_num)
  have hδ : (0 : ℝ) < c / (8 * (7 * Real.sqrt 260)) := by positivity
  obtain ⟨L0, hL0⟩ := spx_poly_exp_small ⌈7 * a⌉₊ (by norm_num : (0 : ℝ) < 1 / 6) hδ
  refine ⟨max L0 1, fun m L hm hL hLL => ?_⟩
  have hLe0 : L0 ≤ L := le_trans (le_max_left _ _) hLL
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLL
  have hL0' : 0 ≤ L := by linarith
  have hk := hL0 L hLe0
  -- h = L ^ a satisfies 1 ≤ h and h ^ 7 ≤ L ^ ⌈7a⌉₊
  have hP : hPow a m = L ^ a := by unfold hPow; rw [hL]
  have hh1 : 1 ≤ hPow a m := by rw [hP]; exact Real.one_le_rpow hL1 ha.le
  have hh7 : hPow a m ^ 7 ≤ L ^ ⌈7 * a⌉₊ := by
    rw [hP, str_rpow_seven hL0', ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
  -- √m = exp (L / 6)
  obtain ⟨-, hmexp⟩ := spx_m_exp hm hL
  have hsq : (m : ℝ) = Real.exp (L / 6) ^ 2 := by
    rw [hmexp, sq, ← Real.exp_add]; ring_nf
  have hsqrt : Real.sqrt (m : ℝ) = Real.exp (L / 6) := by
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hwin := winErr_eight_le m hm hh1
  rw [hsqrt] at hwin
  have hexp_inv : (1 : ℝ) / Real.exp (L / 6) = Real.exp (-(1 / 6 * L)) := by
    rw [Real.exp_neg, one_div]; congr 2; ring
  calc winErr m (hPow a m) 8
      ≤ 7 * Real.sqrt 260 * hPow a m ^ 7 / Real.exp (L / 6) := hwin
    _ = 7 * Real.sqrt 260 * (hPow a m ^ 7 * (1 / Real.exp (L / 6))) := by ring
    _ ≤ 7 * Real.sqrt 260 * (L ^ ⌈7 * a⌉₊ * Real.exp (-(1 / 6 * L))) := by
        rw [← hexp_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hh7 (by positivity)
    _ ≤ 7 * Real.sqrt 260 * (c / (8 * (7 * Real.sqrt 260))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hk.le
    _ = c / 8 := by
        field_simp

/-- Eventually `log (m³)` is large. -/
private lemma str_log_tendsto :
    Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

theorem str_params {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → 1 ≤ m ∧ 8 ≤ jHi (hPow a m) m ∧
      (jHi (hPow a m) m : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ (2 * a + 2) ∧
      winErr m (hPow a m) 8 ≤ c / 8 ∧
      ∀ M : ℕ, ∑ j ∈ Ioc (jHi (hPow a m) m) M,
        Real.sqrt (hPow a m ^ (2 * j) / (j.factorial : ℝ)) ≤ c / 8 := by
  obtain ⟨L2, hL2⟩ := spx_part_ii hc
  obtain ⟨L0, hL0⟩ := str_low_tail ha hc
  have hexp := Real.exp_pos 2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    (str_log_tendsto.eventually_ge_atTop (max (max L2 L0) (max 8 (Real.exp 2 + 1))))
  refine ⟨max N1 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN : N1 ≤ m := le_trans (le_max_left _ _) hm
  obtain ⟨L, hL⟩ : ∃ L, Real.log ((m : ℝ) ^ 3) = L := ⟨_, rfl⟩
  have hK := hN1 m hmN
  rw [hL] at hK
  have hLL2 : L2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hLL0 : L0 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hL8 : 8 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hL1 : Real.exp 2 + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hLpos : 0 ≤ L := by linarith
  have hP : hPow a m = L ^ a := by unfold hPow; rw [hL]
  have hPnn : 0 ≤ hPow a m := by rw [hP]; exact Real.rpow_nonneg hLpos a
  obtain ⟨f1, f2, f3⟩ := spx_jHi_facts (hPow a m) m hL hPnn hLpos
  refine ⟨hm1, ?_, ?_, ?_, ?_⟩
  · -- 8 ≤ jHi
    have h8 : 8 ≤ ⌊L⌋₊ := Nat.le_floor (by exact_mod_cast hL8)
    unfold jHi
    rw [hL]
    exact le_trans h8 (Nat.le_add_left _ _)
  · rw [hL]
    exact str_jHi_le ha hL hL1
  · exact hL0 m L hm1 hL hLL0
  · intro M
    exact hL2 (hPow a m) L (jHi (hPow a m) m) M hPnn hLL2 (le_of_lt f2) f1

end GwExponent.Algebra
