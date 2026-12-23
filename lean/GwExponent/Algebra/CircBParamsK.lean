-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CircParams

/-!
# The constant of Thm B is `n^{2η + o(1)}` (package `CircBParamsK`)

For fixed `a > 1/2`, `η ∈ (0, 1]`, `c > 0`, `ε > 0` and all large `m` (`h = hPow a m`, `J = J_crit`,
`D = ⌊(1+η) J⌋`, `n = m³`):
`(1 + C_0)² 144^D (D + 1)² (h²/J)^{D+1-J} (2 (D - J + 2)/c)² ≤ n^{2η + ε}`, `C_0 = 729 Cbox8`.
CANCEL Thm B: "`λ_j ≤ λ_{D_max} ≤ n^{2η + o(1)}` and `C^{D_max} = n^{o(1)}` (`D_max = O(L / log L)`)".
Source: CANCEL.md sect. 3, Thm B proof, last two lines.

Proof plan.
1. `circ_params` (CircParams) with `ε/2`: `C_0² (2e²)^D (h²/J)^{D+1-J} (2(D-J+2)/c)² ≤ n^{2η + ε/2}`.
2. Ratio: `(1 + C_0)² ≤ 4 C_0²` (`C_0 ≥ 1`), `144 ≤ 10 · 2e²` (`e² ≥ 7.2`: `Real.add_one_le_exp` gives `e ≥ 2.7`…
   use `Real.exp_one_gt_d9` or `e² ≥ (1 + 1 + 1/2 + 1/6)²`), so `144^D ≤ 10^D (2e²)^D`.
3. `4 · 10^D (D + 1)² ≤ n^{ε/2}` for large `m`: `Jcrit_bounds` (CircJBounds) with `δ = ε / (16 log 10 + 16)`:
   `D ≤ 2J ≤ 2δL`, so `10^D ≤ exp(2δ L log 10) ≤ n^{ε/8}` (`Real.rpow_def_of_pos`, `L = log n`), and
   `4 (2L + 1)² ≤ n^{ε/8}` for large `m` (the `exp_dom_aux` pattern of CircParams). `D ≤ 2J` from `η ≤ 1`
   (`Nat.floor_le`).
4. Multiply (`mul_le_mul`, `positivity`), `Real.rpow_add`: `n^{2η+ε/2} n^{ε/4} ≤ n^{2η+ε}` (`n ≥ 1`,
   `Real.rpow_le_rpow_of_exponent_le`). `N0` = max of the thresholds.
-/

open Finset

namespace GwExponent.Algebra

/-- Polynomial versus exponential: `K0 L² ≤ exp(L e)` for all `L` above an explicit threshold (`e > 0`). -/
private lemma dom_aux_K (K0 e : ℝ) (he : 0 < e) :
    ∃ T : ℝ, ∀ L : ℝ, T ≤ L → 0 < L → K0 * L ^ 2 ≤ Real.exp (L * e) := by
  refine ⟨6 * K0 / e ^ 3, fun L hT hL => ?_⟩
  have he3 : 0 < e ^ 3 := by positivity
  have hA : 6 * K0 ≤ L * e ^ 3 := (div_le_iff₀ he3).mp hT
  have hB : 6 * K0 * L ^ 2 ≤ L * e ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg L)
  have hexp := Real.pow_div_factorial_le_exp (L * e) (by positivity) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at hexp
  have e1 : (L * e) ^ 3 / 6 = L * e ^ 3 * L ^ 2 / 6 := by ring
  have hmid : K0 * L ^ 2 ≤ (L * e) ^ 3 / 6 := by
    rw [e1, le_div_iff₀ (by norm_num)]
    linarith [hB]
  linarith

/-- `log ((m : ℝ) ^ 3)` tends to infinity along `m : ℕ`. -/
private lemma log_cube_tendsto_K :
    Filter.Tendsto (fun m : ℕ => Real.log ((m : ℝ) ^ 3)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp
    ((Filter.tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)

/-- Numerical bounds `exp 2 ≥ 7.2` and `exp 3 ≥ 19` from `exp 1 ≥ 2.7`. -/
private lemma exp_bounds_K : (7.2 : ℝ) ≤ Real.exp 2 ∧ (19 : ℝ) ≤ Real.exp 3 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  constructor
  · rw [e2]; nlinarith
  · rw [e3]; nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]

theorem circB_params_const {a η c ε : ℝ} (ha : 1 / 2 < a) (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ jTop η (Jcrit m (hPow a m)) *
          ((jTop η (Jcrit m (hPow a m)) : ℝ) + 1) ^ 2 *
          (hPow a m ^ 2 / (Jcrit m (hPow a m) : ℝ)) ^
            (jTop η (Jcrit m (hPow a m)) + 1 - Jcrit m (hPow a m)) *
          (2 * ((jTop η (Jcrit m (hPow a m)) : ℝ) - Jcrit m (hPow a m) + 2) / c) ^ 2 ≤
        ((m : ℝ) ^ 3) ^ (2 * η + ε) := by
  obtain ⟨δ, hδpos, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 6 * δ ≤ ε / 4 :=
    ⟨min 1 (ε / 24), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right 1 (ε / 24); linarith⟩
  obtain ⟨N1, hN1⟩ := circ_params ha hη hη1 hc (half_pos hε)
  obtain ⟨N2, hN2⟩ := Jcrit_bounds ha 0 hδpos
  obtain ⟨T, hT⟩ := dom_aux_K 36 (ε / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.1 (log_cube_tendsto_K.eventually_ge_atTop (max T 1))
  refine ⟨max N1 (max N2 (max N3 2)), fun m hm => ?_⟩
  have hmN1 : N1 ≤ m := le_trans (le_max_left _ _) hm
  have hmN2 : N2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmN3 : N3 ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm2 : 2 ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  obtain ⟨-, -, -, hfin⟩ := hN1 m hmN1
  have hJδ : ((Jcrit m (hPow a m) : ℕ) : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) := (hN2 m hmN2).2
  have hLT : max T 1 ≤ Real.log ((m : ℝ) ^ 3) := hN3 m hmN3
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hn1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hnpos : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hL1 : 1 ≤ Real.log ((m : ℝ) ^ 3) := le_trans (le_max_right _ _) hLT
  have hTL : T ≤ Real.log ((m : ℝ) ^ 3) := le_trans (le_max_left _ _) hLT
  set L := Real.log ((m : ℝ) ^ 3) with hLdef
  set J := Jcrit m (hPow a m) with hJdef
  set D := jTop η J with hDdef
  have hL0 : 0 ≤ L := by linarith
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  -- the degree D is at most 2 δ L
  have hηJ : η * (J : ℝ) ≤ (J : ℝ) := by nlinarith
  have hDR : (D : ℝ) ≤ (1 + η) * (J : ℝ) := Nat.floor_le (mul_nonneg (by linarith) hJ0)
  have hδL : δ * L ≤ 1 * L := mul_le_mul_of_nonneg_right hδ1 hL0
  have hD2 : (D : ℝ) ≤ 2 * (δ * L) := by linarith
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
  -- polynomial factor: 4 (D + 1)² ≤ 36 L²
  have hD1 : (D : ℝ) + 1 ≤ 3 * L := by linarith
  have h4 : 4 * ((D : ℝ) + 1) ^ 2 ≤ 36 * L ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hD1 2
    nlinarith
  have hdom : 36 * L ^ 2 ≤ Real.exp (L * (ε / 4)) := hT L (le_trans (le_max_left _ _) hLT) (by linarith)
  -- exponential factor: exp(3 D) ≤ exp(L ε / 4)
  have hexpD : Real.exp 3 ^ D = Real.exp ((D : ℝ) * 3) := (Real.exp_natCast_mul D 3).symm
  have hexp3 : Real.exp ((D : ℝ) * 3) ≤ Real.exp (L * (ε / 4)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hδε hL0]
  obtain ⟨he2, he3⟩ := exp_bounds_K
  have h144 : (144 : ℝ) ≤ (2 * Real.exp 2) * Real.exp 3 := by
    nlinarith [mul_le_mul he2 he3 (by norm_num) (by linarith)]
  have h144D : (144 : ℝ) ^ D ≤ (2 * Real.exp 2) ^ D * Real.exp 3 ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) h144 D
  -- the constant (1 + C)² ≤ 4 C²
  have hCb : (1 : ℝ) ≤ (Cbox8 : ℝ) := by
    have : 1 ≤ Cbox8 := by unfold Cbox8; norm_num
    exact_mod_cast this
  have hsqC : (1 + 729 * (Cbox8 : ℝ)) ^ 2 ≤ 4 * (729 * (Cbox8 : ℝ)) ^ 2 := by
    nlinarith
  have step1 : (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ D ≤
      (4 * (729 * (Cbox8 : ℝ)) ^ 2) * ((2 * Real.exp 2) ^ D * Real.exp 3 ^ D) :=
    mul_le_mul hsqC h144D (by positivity) (by positivity)
  -- the bound 4 (D + 1)² exp(3 D) ≤ n^{ε/2}
  have hK : 4 * ((D : ℝ) + 1) ^ 2 * Real.exp 3 ^ D ≤ Real.exp (L * (ε / 2)) := by
    rw [hexpD]
    calc 4 * ((D : ℝ) + 1) ^ 2 * Real.exp ((D : ℝ) * 3)
        ≤ 36 * L ^ 2 * Real.exp (L * (ε / 4)) :=
          mul_le_mul h4 hexp3 (by positivity) (by positivity)
      _ ≤ Real.exp (L * (ε / 4)) * Real.exp (L * (ε / 4)) :=
          mul_le_mul_of_nonneg_right hdom (Real.exp_pos _).le
      _ = Real.exp (L * (ε / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hnε : ((m : ℝ) ^ 3) ^ (ε / 2) = Real.exp (L * (ε / 2)) := by
    rw [Real.rpow_def_of_pos hnpos]
  have hsum : ((m : ℝ) ^ 3) ^ (ε / 2) * ((m : ℝ) ^ 3) ^ (2 * η + ε / 2) =
      ((m : ℝ) ^ 3) ^ (2 * η + ε) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  calc (1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ D * ((D : ℝ) + 1) ^ 2 *
          (hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2
      = ((1 + 729 * (Cbox8 : ℝ)) ^ 2 * 144 ^ D) * ((D : ℝ) + 1) ^ 2 *
          ((hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2) := by ring
    _ ≤ ((4 * (729 * (Cbox8 : ℝ)) ^ 2) * ((2 * Real.exp 2) ^ D * Real.exp 3 ^ D)) * ((D : ℝ) + 1) ^ 2 *
          ((hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step1 (by positivity)) (by positivity)
    _ = (4 * ((D : ℝ) + 1) ^ 2 * Real.exp 3 ^ D) *
          ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ D *
            ((hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2)) := by ring
    _ ≤ Real.exp (L * (ε / 2)) *
          ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ D *
            ((hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2)) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = ((m : ℝ) ^ 3) ^ (ε / 2) *
          ((729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ D *
            ((hPow a m ^ 2 / (J : ℝ)) ^ (D + 1 - J) * (2 * ((D : ℝ) - J + 2) / c) ^ 2)) := by
        rw [hnε]
    _ ≤ ((m : ℝ) ^ 3) ^ (ε / 2) * ((m : ℝ) ^ 3) ^ (2 * η + ε / 2) :=
        mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hfin) (by positivity)
    _ = ((m : ℝ) ^ 3) ^ (2 * η + ε) := hsum

end GwExponent.Algebra
