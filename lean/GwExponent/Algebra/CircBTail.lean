-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBDefs
import GwExponent.Algebra.CircJcrit
import GwExponent.Algebra.DegreeWindow

/-!
# The degree-window error in explicit form (package `CircBTail`)

`winErr m h j0` (the error factor of `chirp_degree_window` with the window `[j0, |ι|]`) is at most
`7 √260 h⁷ / √m + √(729 Cbox8) √λ_{j0-1} / (1 - √((j0 - 1)/h²))` for `h ≥ 1`, `j0 ≥ 9`, `j0 - 1 < h²`;
and at the corrected window start `j0 = J_crit - 1`: `λ_{J_crit - 2} ≤ (J_crit - 1)/h²` (part-A correction of
LOWER Lemma 1.5: the remainder is controlled by the top term `λ_{j0-1}`).
Source: LOWER.md Lemma 1.5 (corrected in part A, `DegreeWindow`), used by CANCEL Thm B proof
("Lemma 1.5 of LOWER holds for any `p` … `Δ ≤ o(σ) + ∑_{j ≥ J} E|F_j|`").

Proof plan.
1. `winErr_le`: `min 8 j0 = 8`. First sum: 7 terms (`Finset.card_Ico`), each
   `√(260 h^{2j}/(m j!)) ≤ √(260 h^{14}/m) = √260 h⁷/√m` (`h^{2j} ≤ h^{14}` by `pow_le_pow_right₀`, `j! ≥ 1`,
   `Real.sqrt_le_sqrt`, `Real.sqrt_div'`, `Real.sqrt_mul`, `Real.sqrt_sq`); `Finset.sum_le_card_nsmul`.
   Second sum: `√(729 C h^{2j}/(m⁶ j!)) = √(729 C) / m³ · √(h^{2j}/j!)` (`Real.sqrt_mul`, `Real.sqrt_div'`,
   `√(m⁶) = m³`), `Finset.mul_sum`, `lambda_tail_geom` (DegreeWindow), and
   `√(h^{2(j0-1)}/(j0-1)!) / m³ = √(lamJ m h (j0-1))` (unfold `lamJ`).
2. `lamJ_Jcrit_sub_two`: `lamJ_succ` at `j = J - 2` (`J - 2 + 1 = J - 1`, cast `(J - 2 : ℕ) + 1 = J - 1`),
   `lamJ_lt_one_of_lt` at `J - 1 < J`; `λ_{J-2} = λ_{J-1} (J - 1)/h²` (`field_simp`, `h ≠ 0`), `λ_{J-1} ≤ 1`,
   `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem winErr_le (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h) {j0 : ℕ} (hj0 : 9 ≤ j0)
    (hρ : (j0 : ℝ) - 1 < h ^ 2) :
    winErr m h j0 ≤
      7 * Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) +
        Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt (lamJ m h (j0 - 1)) /
          (1 - Real.sqrt (((j0 : ℝ) - 1) / h ^ 2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh0 : 0 ≤ h := by linarith
  have hmin : min 8 j0 = 8 := by omega
  unfold winErr
  rw [hmin]
  -- first sum: seven terms, each at most `√260 h⁷/√m`
  have hS1 : ∑ j ∈ Ico 1 8, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
      ≤ 7 * Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
    have hterm : ∀ j ∈ Ico 1 8, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
        ≤ Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
      intro j hj
      have hj8 : j ≤ 7 := by simp only [Finset.mem_Ico] at hj; omega
      have hjf : (1 : ℝ) ≤ (j.factorial : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hpow : h ^ (2 * j) ≤ h ^ 14 := pow_le_pow_right₀ hh (by omega)
      have hpow' : h ^ (2 * j) ≤ h ^ 14 * (j.factorial : ℝ) :=
        hpow.trans (le_mul_of_one_le_right (by positivity) hjf)
      have key : 260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)) ≤ 260 * h ^ 14 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hmR]
        nlinarith [mul_le_mul_of_nonneg_left hpow' (by positivity : (0 : ℝ) ≤ 260 * (m : ℝ))]
      have hsq : Real.sqrt (260 * h ^ 14) = Real.sqrt 260 * h ^ 7 := by
        rw [Real.sqrt_mul (by norm_num), show h ^ 14 = (h ^ 7) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      calc Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
          ≤ Real.sqrt (260 * h ^ 14 / (m : ℝ)) := Real.sqrt_le_sqrt key
        _ = Real.sqrt (260 * h ^ 14) / Real.sqrt (m : ℝ) := Real.sqrt_div' _ hmR.le
        _ = Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by rw [hsq]
    calc ∑ j ∈ Ico 1 8, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ)))
        ≤ (Ico 1 8).card • (Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = 7 * Real.sqrt 260 * h ^ 7 / Real.sqrt (m : ℝ) := by
          rw [Nat.card_Ico, nsmul_eq_mul]
          norm_num
          ring
  -- second sum: factor out `√(729 C)/m³` and use the geometric tail bound
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hterm2 : ∀ j : ℕ, Real.sqrt (729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))
      = Real.sqrt (729 * (Cbox8 : ℝ)) / (m : ℝ) ^ 3 * Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) := by
    intro j
    rw [show 729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ))
        = 729 * (Cbox8 : ℝ) * (h ^ (2 * j) / (j.factorial : ℝ)) / ((m : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hm3,
      Real.sqrt_mul (by positivity)]
    ring
  have hL : Real.sqrt (lamJ m h (j0 - 1))
      = Real.sqrt (h ^ (2 * (j0 - 1)) / ((j0 - 1).factorial : ℝ)) / (m : ℝ) ^ 3 := by
    unfold lamJ
    rw [show h ^ (2 * (j0 - 1)) / (((j0 - 1).factorial : ℝ) * (m : ℝ) ^ 6)
        = h ^ (2 * (j0 - 1)) / ((j0 - 1).factorial : ℝ) / ((m : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hm3]
  have hS2 : ∑ j ∈ Ico 8 j0, Real.sqrt (729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))
      ≤ Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt (lamJ m h (j0 - 1)) /
          (1 - Real.sqrt (((j0 : ℝ) - 1) / h ^ 2)) := by
    have hgeo := lambda_tail_geom hh j0 hj0 hρ
    calc ∑ j ∈ Ico 8 j0, Real.sqrt (729 * (Cbox8 : ℝ) * h ^ (2 * j) / ((m : ℝ) ^ 6 * (j.factorial : ℝ)))
        = Real.sqrt (729 * (Cbox8 : ℝ)) / (m : ℝ) ^ 3 *
            ∑ j ∈ Ico 8 j0, Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => hterm2 j
      _ ≤ Real.sqrt (729 * (Cbox8 : ℝ)) / (m : ℝ) ^ 3 *
            (Real.sqrt (h ^ (2 * (j0 - 1)) / ((j0 - 1).factorial : ℝ)) /
              (1 - Real.sqrt (((j0 : ℝ) - 1) / h ^ 2))) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = Real.sqrt (729 * (Cbox8 : ℝ)) * Real.sqrt (lamJ m h (j0 - 1)) /
            (1 - Real.sqrt (((j0 : ℝ) - 1) / h ^ 2)) := by
          rw [hL]
          field_simp
  linarith [hS1, hS2]

theorem lamJ_Jcrit_sub_two {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) (hJ : 2 ≤ Jcrit m h) :
    lamJ m h (Jcrit m h - 2) ≤ ((Jcrit m h : ℝ) - 1) / h ^ 2 := by
  have hJr : (2 : ℝ) ≤ (Jcrit m h : ℝ) := by exact_mod_cast hJ
  have hJne : (Jcrit m h : ℝ) - 1 ≠ 0 := by intro h0; linarith
  have hJ1 : (0 : ℝ) ≤ (Jcrit m h : ℝ) - 1 := by linarith
  have hh2 : 0 < h ^ 2 := by positivity
  -- `λ_{J-1} = λ_{J-2} h²/(J-1)`, i.e. `λ_{J-2} = λ_{J-1} (J-1)/h²`
  have hsucc := lamJ_succ hm h (Jcrit m h - 2)
  have hidx : Jcrit m h - 2 + 1 = Jcrit m h - 1 := by omega
  have hcast : ((Jcrit m h - 2 : ℕ) : ℝ) + 1 = (Jcrit m h : ℝ) - 1 := by
    rw [Nat.cast_sub hJ]
    push_cast
    ring
  rw [hidx, hcast] at hsucc
  have hdiv : lamJ m h (Jcrit m h - 2)
      = lamJ m h (Jcrit m h - 1) * (((Jcrit m h : ℝ) - 1) / h ^ 2) := by
    rw [hsucc]
    field_simp
  have hlt : lamJ m h (Jcrit m h - 1) ≤ 1 := (lamJ_lt_one_of_lt (by omega)).le
  rw [hdiv]
  calc lamJ m h (Jcrit m h - 1) * (((Jcrit m h : ℝ) - 1) / h ^ 2)
      ≤ 1 * (((Jcrit m h : ℝ) - 1) / h ^ 2) :=
        mul_le_mul_of_nonneg_right hlt (div_nonneg hJ1 hh2.le)
    _ = ((Jcrit m h : ℝ) - 1) / h ^ 2 := one_mul _

end GwExponent.Algebra
