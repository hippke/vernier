-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs

/-!
# Box8 (part C): the triple bound at the chirp scales

Difficulty: easy.

Statement: for `m ≥ 1`, `n = m³`:
`tripleBound (1/n) (2^i/n) (2^j/n) (wch m) ≤ Ktri · n⁴ / (4^i 2^j)`, `Ktri = 197568 = 8 · 21³ · 8/3`.

Plan: `8/h³ = 8 n³`, `8/(3ρ²η) = 8 n³/(3 · 4^i 2^j)` (`(2^i)^2 = 4^i`: `← pow_mul`, `mul_comm`,
`pow_mul`). Each factor `16/m^{d+1} + 3(d+1)/(2n) ≤ 21/m^{d+1}` because `m^{d+1} ≤ m³ = n`
(`pow_le_pow_right₀`, `div_le_div_of_nonneg_left`) and `3(d+1)/2 ≤ 9/2`; product
`≤ 21³/(m · m² · m³) = 21³/n²` (`Fin.prod_univ_three`, `mul_le_mul` with nonnegativity). Then
`8 n³ · 21³/n² · 8 n³/(3 · 4^i 2^j) = 197568 n⁴/(4^i 2^j)` (`field_simp`, `ring`).
-/

namespace GwExponent.Algebra

/-- One factor: `16/M + 3(d+1)/(2n) ≤ 21/M` for `M = m^(d+1)`, `n = m³`, `d ≤ 2`, since
`M ≤ n` gives `3(d+1)M ≤ 9n ≤ 10n`. -/
private lemma chirp_factor_real (m : ℕ) (hm : 1 ≤ m) (d : ℕ) (hd : d ≤ 2) :
    16 / (m : ℝ) ^ (d + 1) + 3 * ((d : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2
      ≤ 21 / (m : ℝ) ^ (d + 1) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (0 : ℝ) < (m : ℝ) ^ (d + 1) := pow_pos (by linarith) _
  have hMn : (m : ℝ) ^ (d + 1) ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) _
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  have key : 3 * ((d : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2 ≤ 5 / (m : ℝ) ^ (d + 1) := by
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) hM]
    nlinarith [mul_nonneg (sub_nonneg.2 hd') hM.le]
  have h21 : (21 : ℝ) / (m : ℝ) ^ (d + 1) = 16 / (m : ℝ) ^ (d + 1) + 5 / (m : ℝ) ^ (d + 1) := by
    ring
  rw [h21]
  linarith

/-- The product of the three chirp factors is at most `21³/n²` (with `n = m³`). -/
private lemma chirp_prod (m : ℕ) (hm : 1 ≤ m) :
    ∏ d : Fin 3, (wch m d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2)
      ≤ 21 ^ 3 / ((m : ℝ) ^ 3) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hfac : ∀ d : Fin 3, wch m d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2
      ≤ 21 / (m : ℝ) ^ ((d : ℕ) + 1) := fun d => by
    unfold wch
    exact chirp_factor_real m hm d (by have := d.isLt; omega)
  have hnn : ∀ d : Fin 3, 0 ≤ wch m d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2 :=
    fun d => by unfold wch; positivity
  calc ∏ d : Fin 3, (wch m d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / ((m : ℝ) ^ 3)) / 2)
      ≤ ∏ d : Fin 3, (21 / (m : ℝ) ^ ((d : ℕ) + 1)) :=
        Finset.prod_le_prod₀ (fun d _ => hnn d) (fun d _ => hfac d)
    _ = 21 ^ 3 / ((m : ℝ) ^ 3) ^ 2 := by
        simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num
        field_simp
        ring

/-- Algebraic form of `tripleBound` at the scales `1/n`, `2^i/n`, `2^j/n` (`n > 0`). -/
private lemma tripleBound_scales_eq (n : ℝ) (hn : 0 < n) (i j : ℕ) (w : Fin 3 → ℝ) :
    tripleBound (1 / n) (2 ^ i / n) (2 ^ j / n) w
      = 8 * n ^ 3 * (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / n) / 2))
          * (8 * n ^ 3 / (3 * ((4 : ℝ) ^ i * 2 ^ j))) := by
  have hn0 : n ≠ 0 := hn.ne'
  unfold tripleBound
  have h4 : (4 : ℝ) ^ i = (2 ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  generalize (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * (1 / n) / 2)) = Pr
  field_simp

theorem tripleBound_chirp (m : ℕ) (hm : 1 ≤ m) (i j : ℕ) :
    tripleBound (1 / ((m ^ 3 : ℕ) : ℝ)) ((2 : ℝ) ^ i / ((m ^ 3 : ℕ) : ℝ))
        ((2 : ℝ) ^ j / ((m ^ 3 : ℕ) : ℝ)) (wch m)
      ≤ (Ktri : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 / ((4 : ℝ) ^ i * (2 : ℝ) ^ j) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hcast : ((m ^ 3 : ℕ) : ℝ) = (m : ℝ) ^ 3 := by push_cast; ring
  have hP := chirp_prod m hm
  rw [← hcast] at hP
  have hn : (0 : ℝ) < ((m ^ 3 : ℕ) : ℝ) := by rw [hcast]; positivity
  have hK : (Ktri : ℝ) = 197568 := by norm_num [Ktri]
  rw [tripleBound_scales_eq _ hn i j (wch m), hK]
  generalize ((m ^ 3 : ℕ) : ℝ) = n at hn hP ⊢
  have hX : (0 : ℝ) < (4 : ℝ) ^ i * 2 ^ j := by positivity
  have hn0 : n ≠ 0 := hn.ne'
  have h8 : (0 : ℝ) ≤ 8 * n ^ 3 := by have := pow_pos hn 3; linarith
  have hd : (0 : ℝ) ≤ 8 * n ^ 3 / (3 * ((4 : ℝ) ^ i * 2 ^ j)) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP h8) hd) (le_of_eq ?_)
  field_simp
  ring

end GwExponent.Algebra
