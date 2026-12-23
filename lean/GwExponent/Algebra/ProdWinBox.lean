-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdWinCover
import GwExponent.Algebra.ProdWinTime
import GwExponent.Algebra.Box8Main

/-!
# Box count for the centred chirp window (package `ProdWinBox`)

For `1 ≤ mA ≤ m` with `m³ - mA³` even: every torus box of sides `(1/m, 1/m², 1/m³)` contains at most
`64 Cbox8 m¹² mA⁶` 8-tuples of window samples (`= 64 Cbox8 ρ² n⁶`, `ρ = mA³/m³`), for every sign pattern.
Source: FACTORS.md Lemma 1.1 (b) proof (the notes have `8 Cbox8 ρ² n⁶`; the factor 8 for the two integer
translates per coordinate is added here).

Proof plan.
1. `win_chirpVec` gives `E : WinL m mA ≃ Fin (mA³)` and `v l d = ρ^{d+1} chirpVec mA (E l) d`.
2. `boxCount_scale` with `sc d = ρ^{d+1}` (`> 0`), `M = chirpM m`, `M' = chirpM mA`,
   `P d = ⌈(m/mA)^{2(d+1)}⌉₊`, `j = 8`, `hv` from `chirpVec_abs_le` (`1/32 = 1/(4·8)`), `hB = chirpBoxCount8_explicit mA`.
   `hP`: `mA^{d+1} ≤ P_d ρ^{d+1} m^{d+1}` ⟸ `(m/mA)^{2(d+1)} ≤ P_d` (`Nat.le_ceil`; `field_simp`).
3. `P_d ≤ (m/mA)^{2(d+1)} + 1 ≤ 2 (m/mA)^{2(d+1)}` (`Nat.ceil_lt_add_one`, `1 ≤ m/mA`), so
   `∏_d 2 P_d ≤ 64 (m/mA)^{12}` (`Fin.prod_univ_three`), and `64 (m/mA)^{12} · Cbox8 mA¹⁸ = 64 Cbox8 m¹² mA⁶`.
   `BoxCount` is monotone in the bound (`le_trans`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Scaling identity: `(m/mA)^(2n) · (ρ^n m^n) = mA^n` with `ρ = mA³/m³`. -/
private lemma win_scale_identity {m mA : ℕ} (hm : (0 : ℝ) < m) (hmA : (0 : ℝ) < mA) (n : ℕ) :
    ((m : ℝ) / mA) ^ (2 * n) * (((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ n * (m : ℝ) ^ n) = (mA : ℝ) ^ n := by
  have h1 : ((m : ℝ) / mA) ^ (2 * n) * ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ n = ((mA : ℝ) / m) ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
  rw [← mul_assoc, h1, ← mul_pow, div_mul_cancel₀ _ hm.ne']

/-- Ceiling bound for the window: `2 ⌈x⌉₊ ≤ 4 x` once `x ≥ 1`. -/
private lemma win_ceil_le {x : ℝ} (hx : 1 ≤ x) : 2 * (⌈x⌉₊ : ℝ) ≤ 4 * x := by
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

theorem win_boxCount {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (hpar : 2 ∣ m ^ 3 - mA ^ 3) :
    BoxCount (fun l : WinL m mA => chirpVec m l.1) (chirpM m) 8
      (64 * (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (mA : ℝ) ^ 6) := by
  have hm1 : 1 ≤ m := le_trans hmA1 hmA
  obtain ⟨E, hE⟩ := win_chirpVec hmA1 hmA hpar
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmAR : (0 : ℝ) < mA := by exact_mod_cast hmA1
  have hqR : (1 : ℝ) ≤ (m : ℝ) / mA := by
    rw [le_div_iff₀ hmAR, one_mul]
    exact_mod_cast hmA
  have hρpos : (0 : ℝ) < (mA : ℝ) ^ 3 / (m : ℝ) ^ 3 := by positivity
  -- number of cells per coordinate
  let P : Fin 3 → ℕ := fun d => ⌈((m : ℝ) / mA) ^ (2 * ((d : ℕ) + 1))⌉₊
  have hxge : ∀ d : Fin 3, (1 : ℝ) ≤ ((m : ℝ) / mA) ^ (2 * ((d : ℕ) + 1)) :=
    fun d => one_le_pow₀ hqR
  have hP : ∀ d : Fin 3, ((chirpM mA d : ℕ) : ℝ) ≤
      (P d : ℝ) * ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ ((d : ℕ) + 1) * ((chirpM m d : ℕ) : ℝ) := by
    intro d
    have key := win_scale_identity hmR hmAR ((d : ℕ) + 1)
    have hceil : ((m : ℝ) / mA) ^ (2 * ((d : ℕ) + 1)) ≤ (P d : ℝ) := Nat.le_ceil _
    have hR : (0 : ℝ) ≤ ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ ((d : ℕ) + 1) * (m : ℝ) ^ ((d : ℕ) + 1) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hceil hR
    unfold chirpM
    push_cast
    rw [← key]
    linarith
  have hPprod : ∏ d : Fin 3, (2 * (P d : ℝ)) ≤ 64 * ((m : ℝ) / mA) ^ 12 := by
    have h1 : ∏ d : Fin 3, (2 * (P d : ℝ)) ≤ ∏ d : Fin 3, (4 * ((m : ℝ) / mA) ^ (2 * ((d : ℕ) + 1))) :=
      Finset.prod_le_prod₀ (fun d _ => by positivity) (fun d _ => win_ceil_le (hxge d))
    refine h1.trans (le_of_eq ?_)
    simp [Fin.prod_univ_three]
    ring
  have hM : ∀ d, 1 ≤ chirpM m d := fun d => by
    unfold chirpM
    exact Nat.one_le_pow _ _ (by omega)
  have hM' : ∀ d, 1 ≤ chirpM mA d := fun d => by
    unfold chirpM
    exact Nat.one_le_pow _ _ (by omega)
  have hv := boxCount_scale E (fun l : WinL m mA => chirpVec m l.1) (chirpVec mA)
    (fun d : Fin 3 => ((mA : ℝ) ^ 3 / (m : ℝ) ^ 3) ^ ((d : ℕ) + 1))
    (fun d => pow_pos hρpos _) (fun l d => hE l d) (chirpM m) (chirpM mA) hM hM' P hP
    (j := 8) (by norm_num)
    (fun l d => le_trans (chirpVec_abs_le m (by omega) l.1 d) (by norm_num))
    (chirpBoxCount8_explicit mA hmA1)
  have hB0 : (0 : ℝ) ≤ (Cbox8 : ℝ) * (mA : ℝ) ^ 18 := by positivity
  have hsum : (∏ d : Fin 3, (2 * (P d : ℝ))) * ((Cbox8 : ℝ) * (mA : ℝ) ^ 18)
      ≤ 64 * (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (mA : ℝ) ^ 6 := by
    refine (mul_le_mul_of_nonneg_right hPprod hB0).trans (le_of_eq ?_)
    field_simp
  exact fun e z => le_trans (hv e z) hsum

end GwExponent.Algebra
