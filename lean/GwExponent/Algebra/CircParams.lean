-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircJBounds
import GwExponent.Algebra.Unconditional

/-!
# Parameters for the asymptotic form of LOWER Thm 3.2 (package `CircParams`)

LOWER Thm 3.2 proof, last two sentences: at the window `[J - 1, ⌊(1+η)J⌋]`, `λ_j ≤ n^{2η + o(1)}`,
`C_1^{2j} = n^{o(1)}` and the pigeonhole loss is polylogarithmic. Here: for fixed `a > 1/2`, `η ∈ (0, 1]`,
`c > 0`, `ε > 0` and all large `m` (`n = m³`, `h = hPow a m`, `J = Jcrit m h`, `j1 = jTop η J`):
`25 ≤ J`, `J ≤ h²`, `J - 1 ≤ j1`, and the constant of `circ_window_crit` times the pigeonhole factor is at most
`n^{2η + ε}`.

Proof plan. Let `L = log m³`, `e = j1 + 1 - J ≤ ηJ + 1` (`Nat.floor_le`, `omega` after casting).
1. `Jcrit_bounds` (CircJBounds) with `K = max 25 ⌈1 + 8(η + 1)/ε⌉₊` and `δ = ε / 48`; then `J ≤ δL ≤ L ≤ L^{2a} = h²`
   for `L ≥ 1` (`Real.rpow_le_rpow_of_exponent_le`, `2a > 1`; `hPow`, `Real.rpow_natCast`, `← Real.rpow_mul`).
   `J - 1 ≤ J ≤ ⌊(1+η)J⌋` (`Nat.le_floor`, `η > 0`).
2. `(2e²)^{j1} ≤ e^{3 j1} ≤ e^{6J} ≤ e^{6δL} = n^{ε/8}` (`2e² ≤ e³`: `Real.add_one_le_exp` at `log 2 < 1`;
   `j1 ≤ 2J` as `η ≤ 1`; `Real.exp_log`, `Real.rpow_def_of_pos`).
3. `(h²/J)^e ≤ ((h²/J)^{J-1})^{e/(J-1)} ≤ (m⁶)^{e/(J-1)} = n^{2e/(J-1)} ≤ n^{2η + ε/4}`: `geom_pow_le` (CircJcrit),
   base `h²/J ≥ 1`, `Real.rpow_le_rpow`, `Real.rpow_natCast`, `← Real.rpow_mul`; `e/(J-1) ≤ (ηJ+1)/(J-1) =
   η + (η+1)/(J-1) ≤ η + ε/8` by the choice of `K` (`div_le_iff₀`).
4. `(729 Cbox8)² (2(j1 - J + 2)/c)² ≤ (729 Cbox8)² (2(L + 2)/c)² ≤ n^{ε/8}` for large `m` (`j1 - J + 2 ≤ ηJ + 2 ≤ L + 2`;
   polylog against a power: `Real.isLittleO_log_rpow_atTop`-type limit, `Filter.eventually_atTop`).
5. Multiply 2-4 (`mul_le_mul`, `positivity`), `Real.rpow_add`: `n^{ε/8} n^{2η+ε/4} n^{ε/8} = n^{2η + ε/2} ≤ n^{2η+ε}`
   (`Real.rpow_le_rpow_of_exponent_le`, `n ≥ 1`). Take `N0` = max of all thresholds and `2`.
-/

open Finset

namespace GwExponent.Algebra

/-- Polynomial versus exponential: `K0 L² ≤ exp(L ε/8)` for all `L` above an explicit threshold. -/
private lemma exp_dom_aux (K0 ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ L : ℝ, T ≤ L → 0 < L → K0 * L ^ 2 ≤ Real.exp (L * (ε / 8)) := by
  refine ⟨3072 * K0 / ε ^ 3, fun L hT hL => ?_⟩
  have hε3 : 0 < ε ^ 3 := by positivity
  have hA : 3072 * K0 ≤ L * ε ^ 3 := (div_le_iff₀ hε3).mp hT
  have hB : 3072 * K0 * L ^ 2 ≤ L * ε ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg L)
  have hexp := Real.pow_div_factorial_le_exp (L * (ε / 8)) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at hexp
  have e1 : (L * (ε / 8)) ^ 3 / 6 = L * ε ^ 3 * L ^ 2 / 3072 := by ring
  have hmid : K0 * L ^ 2 ≤ (L * (ε / 8)) ^ 3 / 6 := by
    rw [e1, le_div_iff₀ (by norm_num)]
    linarith [hB]
  linarith

/-- `log ((m : ℝ) ^ 3)` tends to infinity along `m : ℕ`. -/
private lemma tendsto_log_cube :
    Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp
    ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

theorem circ_params {a η c ε : ℝ} (ha : 1 / 2 < a) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      25 ≤ Jcrit m (hPow a m) ∧ (Jcrit m (hPow a m) : ℝ) ≤ hPow a m ^ 2 ∧
      Jcrit m (hPow a m) - 1 ≤ jTop η (Jcrit m (hPow a m)) ∧
      (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ jTop η (Jcrit m (hPow a m)) *
          (hPow a m ^ 2 / (Jcrit m (hPow a m) : ℝ)) ^
            (jTop η (Jcrit m (hPow a m)) + 1 - Jcrit m (hPow a m)) *
          (2 * ((jTop η (Jcrit m (hPow a m)) : ℝ) - Jcrit m (hPow a m) + 2) / c) ^ 2 ≤
        ((m : ℝ) ^ 3) ^ (2 * η + ε) := by
  obtain ⟨δ, hδpos, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 6 * δ ≤ ε / 8 :=
    ⟨min 1 (ε / 48), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (ε / 48); linarith⟩
  obtain ⟨N1, hN1⟩ := Jcrit_bounds ha (max 25 ⌈1 + 8 * (η + 1) / ε⌉₊) hδpos
  obtain ⟨T, hT⟩ := exp_dom_aux ((729 * (Cbox8 : ℝ)) ^ 2 * 16 / c ^ 2) ε hε
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (tendsto_log_cube.eventually_ge_atTop (max T 2))
  refine ⟨max N1 (max N2 2), fun m hm => ?_⟩
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hmN2 : N2 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  obtain ⟨hKJ, hJδ⟩ := hN1 m hmN1
  have hLT : max T 2 ≤ Real.log ((m : ℝ) ^ 3) := hN2 m hmN2
  have hm1 : 1 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hn1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hnpos : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := Real.log_nonneg hn1
  have hL2 : 2 ≤ Real.log ((m : ℝ) ^ 3) := le_trans (le_max_right _ _) hLT
  -- abbreviations
  have hh : hPow a m = Real.log ((m : ℝ) ^ 3) ^ a := rfl
  set L := Real.log ((m : ℝ) ^ 3) with hLdef
  set J := Jcrit m (hPow a m) with hJdef
  have hJ25 : 25 ≤ J := le_trans (le_max_left _ _) hKJ
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ25R : (25 : ℝ) ≤ J := by exact_mod_cast hJ25
  have hJR : (J : ℝ) ≤ δ * L := hJδ
  have hJL : (J : ℝ) ≤ L := le_trans hJR (mul_le_of_le_one_left hL0 hδ1)
  have hL1R : (1 : ℝ) ≤ L := by linarith
  have hjmin : 0 < (J : ℝ) - 1 := by linarith
  have hJ_minus : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
  -- the top of the window
  set j1 := jTop η J with hj1def
  have hj1R : (j1 : ℝ) ≤ (1 + η) * J := Nat.floor_le (mul_nonneg (by linarith) hJpos.le)
  have hJle : J ≤ j1 := Nat.le_floor (le_mul_of_one_le_left hJpos.le (by linarith))
  have hJleR : (J : ℝ) ≤ j1 := by exact_mod_cast hJle
  have hj1lo : J - 1 ≤ j1 := by omega
  have hj1hi : (j1 : ℝ) ≤ 2 * J := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 2) hJpos.le
    linarith
  -- the chirp amplitude squared
  have hsq : (hPow a m) ^ 2 = L ^ (2 * a) := by
    rw [hh, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    congr 1
    push_cast
    ring
  have hJh : (J : ℝ) ≤ hPow a m ^ 2 := by
    rw [hsq]
    have h1 : L ^ (1 : ℝ) ≤ L ^ (2 * a) := Real.rpow_le_rpow_of_exponent_le hL1R (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  -- the exponent of the window: e = j1 + 1 - J, with e / (J - 1) ≤ η + ε/8
  have hJle' : (J : ℝ) ≤ (j1 : ℝ) + 1 := by linarith
  have he_R : ((j1 + 1 - J : ℕ) : ℝ) = (j1 : ℝ) + 1 - J := by
    rw [Nat.cast_sub (by omega : J ≤ j1 + 1)]
    push_cast
    ring
  have hKceil : ((⌈1 + 8 * (η + 1) / ε⌉₊ : ℕ) : ℝ) ≤ J := by
    exact_mod_cast le_trans (le_max_right _ _) hKJ
  have hJ_1 : 8 * (η + 1) / ε ≤ (J : ℝ) - 1 := by
    have := le_trans (Nat.le_ceil (1 + 8 * (η + 1) / ε)) hKceil
    linarith
  have hkey : 8 * (η + 1) ≤ ((J : ℝ) - 1) * ε := (div_le_iff₀ hε).mp hJ_1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((j1 : ℝ) + 1 - J) / ((J : ℝ) - 1) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hjmin.le
  have ht1 : t ≤ η + ε / 8 := by
    rw [ht, div_le_iff₀ hjmin]
    nlinarith [hj1R, hkey]
  -- the geometric bound on the window (step 3)
  have hgeom : (hPow a m ^ 2 / (J : ℝ)) ^ (J - 1) ≤ (m : ℝ) ^ 6 :=
    geom_pow_le hm1 (hPow a m) (by omega)
  have hb0 : 0 ≤ hPow a m ^ 2 / (J : ℝ) := by positivity
  have hbt : (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) =
      ((hPow a m ^ 2 / (J : ℝ)) ^ (J - 1)) ^ t := by
    rw [← Real.rpow_natCast (hPow a m ^ 2 / (J : ℝ)) (J - 1), ← Real.rpow_mul hb0,
      ← Real.rpow_natCast (hPow a m ^ 2 / (J : ℝ)) (j1 + 1 - J)]
    congr 1
    rw [ht, hJ_minus, he_R]
    field_simp
  have hP2 : (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) ≤ ((m : ℝ) ^ 3) ^ (2 * η + ε / 4) := by
    rw [hbt]
    have step1 : ((hPow a m ^ 2 / (J : ℝ)) ^ (J - 1)) ^ t ≤ ((m : ℝ) ^ 6) ^ t :=
      Real.rpow_le_rpow (by positivity) hgeom ht0
    have h6 : ((m : ℝ) ^ 6) ^ t = ((m : ℝ) ^ 3) ^ (2 * t) := by
      rw [show (m : ℝ) ^ 6 = ((m : ℝ) ^ 3) ^ (2 : ℕ) by ring, ← Real.rpow_natCast ((m : ℝ) ^ 3) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    calc _ ≤ ((m : ℝ) ^ 6) ^ t := step1
      _ = ((m : ℝ) ^ 3) ^ (2 * t) := h6
      _ ≤ ((m : ℝ) ^ 3) ^ (2 * η + ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- the exponential factor (step 2)
  have hP1 : (2 * Real.exp 2) ^ j1 ≤ ((m : ℝ) ^ 3) ^ (ε / 8) := by
    rw [Real.rpow_def_of_pos hnpos]
    have h23 : 2 * Real.exp 2 ≤ Real.exp 3 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have e3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
      rw [e3]
      exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos 2).le
    calc (2 * Real.exp 2) ^ j1 ≤ (Real.exp 3) ^ j1 := pow_le_pow_left₀ (by positivity) h23 j1
      _ = Real.exp ((j1 : ℝ) * 3) := (Real.exp_natCast_mul j1 3).symm
      _ ≤ Real.exp (L * (ε / 8)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hδε hL0
        nlinarith [hj1hi, hJR, this]
  -- the polylogarithmic factor (step 4)
  have hA : (729 * (Cbox8 : ℝ)) ^ 2 * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 ≤
      ((m : ℝ) ^ 3) ^ (ε / 8) := by
    rw [Real.rpow_def_of_pos hnpos]
    have hx0 : 0 ≤ (j1 : ℝ) - J + 2 := by linarith
    have hηJ : η * J ≤ J := mul_le_of_le_one_left hJpos.le hη1
    have hx : (j1 : ℝ) - J + 2 ≤ L + 2 := by nlinarith [hj1R, hηJ, hJL]
    have h2x : 2 * ((j1 : ℝ) - J + 2) ≤ 4 * L := by linarith
    have hdiv : 2 * ((j1 : ℝ) - J + 2) / c ≤ 4 * L / c :=
      div_le_div_of_nonneg_right h2x hc.le
    have hsq2 : (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 ≤ (4 * L / c) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hc.le) hdiv 2
    have hK : (729 * (Cbox8 : ℝ)) ^ 2 * (4 * L / c) ^ 2 =
        ((729 * (Cbox8 : ℝ)) ^ 2 * 16 / c ^ 2) * L ^ 2 := by
      ring
    have hTL := hT L (le_trans (le_max_left _ _) hLT) (by linarith)
    calc (729 * (Cbox8 : ℝ)) ^ 2 * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2
        ≤ (729 * (Cbox8 : ℝ)) ^ 2 * (4 * L / c) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = ((729 * (Cbox8 : ℝ)) ^ 2 * 16 / c ^ 2) * L ^ 2 := hK
      _ ≤ Real.exp (L * (ε / 8)) := hTL
  -- assembly
  have hfin : (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 *
      (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2 ≤
      ((m : ℝ) ^ 3) ^ (2 * η + ε) := by
    calc (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 *
          (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2
        = ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * ((j1 : ℝ) - J + 2) / c) ^ 2) *
            (2 * Real.exp 2) ^ j1 * (hPow a m ^ 2 / (J : ℝ)) ^ (j1 + 1 - J) := by ring
      _ ≤ ((m : ℝ) ^ 3) ^ (ε / 8) * ((m : ℝ) ^ 3) ^ (ε / 8) *
            ((m : ℝ) ^ 3) ^ (2 * η + ε / 4) :=
          mul_le_mul (mul_le_mul hA hP1 (by positivity) (by positivity)) hP2 (by positivity)
            (by positivity)
      _ = ((m : ℝ) ^ 3) ^ ((ε / 8 + ε / 8) + (2 * η + ε / 4)) := by
          simp only [Real.rpow_add hnpos]
      _ ≤ ((m : ℝ) ^ 3) ^ (2 * η + ε) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact ⟨hJ25, hJh, hj1lo, hfin⟩

end GwExponent.Algebra
