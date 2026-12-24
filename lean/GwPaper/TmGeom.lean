-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: cell counts and population, elementary facts

Proof plan (all routine).
* `cellsReal_le_cells`, `one_le_cells`, `cells_start`: `Nat.le_ceil`, `le_max_right`, `le_max_left`; `cellsReal start = 1`
  so `⌈1⌉₊ = 1`.
* `Ppoly_mono`: for `1 ≤ a ≤ b` both factors `5J² − 4` and `35J⁴ − 140J² + 108` are positive for `J ≥ 2`... careful:
  at `J = 1` the second factor is 3 > 0 and on `[1, √2]` it decreases; state monotonicity for `2 ≤ a` (both factors
  increasing and positive there: `nlinarith`). For the coherent family only `Ppoly 1` occurs.
* `cellsReal_semi_mono`: `VOLc π³ (T/n)⁶ ≥ 0` times `Real.sqrt_le_sqrt (Ppoly_mono …)`.
* `cellsReal_coh_mono`: `pow_le_pow_left` on `T m/256`.
* `Nmin_le_cellsReal`: semi: `n ≤ 512` (from `n ∈ nList`, `decide`/`fin_cases`) gives `(T/n)⁶ ≥ (T/512)⁶`, and
  `Ppoly j ≥ Ppoly 2`; coh: `cellsReal (coh m) ≥ cellsReal (coh 1) = (8/3) Nmin` (exact: (2⁶ · √(1/13608000)) /
  √(1728/40824000) = 64/24); positivity of `VOLc`, `π`.
* `gp_mono`, `rho2_mono`, `rho2_nonneg`, `frac_nonneg`: `nlinarith`/`positivity`, `div_le_div_of_nonneg_right`.
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

lemma tmg_Tobs_nonneg : 0 ≤ Tobs := by
  unfold Tobs; norm_num

lemma tmg_VOLc_nonneg : 0 ≤ VOLc := by
  unfold VOLc TAUs; norm_num

lemma tmg_sqrt_Ppoly_two : Real.sqrt (Ppoly 2) = 24 * Real.sqrt (Ppoly 1) := by
  rw [show Ppoly 2 = 24 ^ 2 * Ppoly 1 by norm_num [Ppoly],
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 24 ^ 2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 24)]

lemma tmg_Nmin_eq : Nmin = 3 / 8 * cellsReal (St.coh 1) := by
  simp only [Nmin, cellsReal]
  push_cast
  rw [tmg_sqrt_Ppoly_two]
  ring

lemma tmg_cellsReal_coh_nonneg (m : ℕ) : 0 ≤ cellsReal (St.coh m) := by
  unfold cellsReal
  have hπ : 0 ≤ π ^ 3 := by positivity
  have hX : 0 ≤ (Tobs * (m:ℝ) / 256) ^ 6 :=
    pow_nonneg (div_nonneg (mul_nonneg tmg_Tobs_nonneg (Nat.cast_nonneg _)) (by norm_num)) _
  exact mul_nonneg (mul_nonneg (mul_nonneg tmg_VOLc_nonneg hπ) hX) (Real.sqrt_nonneg _)

theorem cellsReal_le_cells (s : St) : cellsReal s ≤ (cells s : ℝ) := by
  unfold cells
  have h1 : cellsReal s ≤ (⌈cellsReal s⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈cellsReal s⌉₊ : ℝ) ≤ ((max 1 ⌈cellsReal s⌉₊ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  linarith

theorem one_le_cells (s : St) : 1 ≤ cells s := by
  unfold cells
  exact le_max_left _ _

theorem cells_start : cells St.start = 1 := by
  simp [cells, cellsReal]

theorem VOLc_pos : 0 < VOLc := by
  unfold VOLc TAUs
  norm_num

theorem Ppoly_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : Ppoly a ≤ Ppoly b := by
  unfold Ppoly
  have hb : 2 ≤ b := le_trans ha hab
  have hab2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  have ha4 : 4 ≤ a ^ 2 := by nlinarith
  have h1a : 0 ≤ 5 * a ^ 2 - 4 := by nlinarith
  have h1 : 5 * a ^ 2 - 4 ≤ 5 * b ^ 2 - 4 := by nlinarith
  have h2a : 0 ≤ 35 * a ^ 4 - 140 * a ^ 2 + 108 := by nlinarith
  have h2 : 35 * a ^ 4 - 140 * a ^ 2 + 108 ≤ 35 * b ^ 4 - 140 * b ^ 2 + 108 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab2) (by nlinarith : (0:ℝ) ≤ a ^ 2 + b ^ 2 - 4)]
  have hp : (5 * a ^ 2 - 4) * (35 * a ^ 4 - 140 * a ^ 2 + 108)
      ≤ (5 * b ^ 2 - 4) * (35 * b ^ 4 - 140 * b ^ 2 + 108) :=
    mul_le_mul h1 h2 h2a (by linarith)
  exact div_le_div_of_nonneg_right hp (by norm_num)

theorem cellsReal_semi_mono (n : ℕ) {j j' : ℕ} (hj : 2 ≤ j) (hjj : j ≤ j') :
    cellsReal (St.semi n j) ≤ cellsReal (St.semi n j') := by
  have hP : Real.sqrt (Ppoly j) ≤ Real.sqrt (Ppoly j') :=
    Real.sqrt_le_sqrt (Ppoly_mono (by exact_mod_cast hj) (by exact_mod_cast hjj))
  have hπ : 0 ≤ π ^ 3 := by positivity
  have hc : 0 ≤ VOLc * π ^ 3 * (Tobs / (n:ℝ)) ^ 6 :=
    mul_nonneg (mul_nonneg tmg_VOLc_nonneg hπ)
      (pow_nonneg (div_nonneg tmg_Tobs_nonneg (Nat.cast_nonneg _)) _)
  unfold cellsReal
  exact mul_le_mul_of_nonneg_left hP hc

theorem cellsReal_coh_mono {m m' : ℕ} (hmm : m ≤ m') : cellsReal (St.coh m) ≤ cellsReal (St.coh m') := by
  have hm : (m:ℝ) ≤ (m':ℝ) := by exact_mod_cast hmm
  have hpow : (Tobs * (m:ℝ) / 256) ^ 6 ≤ (Tobs * (m':ℝ) / 256) ^ 6 := by
    apply pow_le_pow_left₀ (div_nonneg (mul_nonneg tmg_Tobs_nonneg (Nat.cast_nonneg _)) (by norm_num))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm tmg_Tobs_nonneg) (by norm_num)
  have hπ : 0 ≤ π ^ 3 := by positivity
  have hc : 0 ≤ VOLc * π ^ 3 := mul_nonneg tmg_VOLc_nonneg hπ
  unfold cellsReal
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) (Real.sqrt_nonneg _)

theorem Nmin_le_cellsReal (s : St) (hv : s.Valid) (hs : s ≠ St.start) : Nmin ≤ cellsReal s := by
  cases s with
  | start => exact absurd rfl hs
  | coh m =>
    have h1 : 1 ≤ m := hv.1
    calc Nmin = 3 / 8 * cellsReal (St.coh 1) := tmg_Nmin_eq
      _ ≤ cellsReal (St.coh 1) := by linarith [tmg_cellsReal_coh_nonneg 1]
      _ ≤ cellsReal (St.coh m) := cellsReal_coh_mono h1
  | semi n j =>
    obtain ⟨hn, hj2, hjn⟩ := hv
    have hn512 : n ≤ 512 := by
      simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    have hn0 : 0 < n := by omega
    have hn' : (n:ℝ) ≤ 512 := by exact_mod_cast hn512
    have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
    have hpow : (Tobs / ((512:ℕ):ℝ)) ^ 6 ≤ (Tobs / (n:ℝ)) ^ 6 := by
      apply pow_le_pow_left₀ (div_nonneg tmg_Tobs_nonneg (by norm_num))
      push_cast
      exact div_le_div_of_nonneg_left tmg_Tobs_nonneg hn0' hn'
    have hπ : 0 ≤ π ^ 3 := by positivity
    have hc : 0 ≤ VOLc * π ^ 3 := mul_nonneg tmg_VOLc_nonneg hπ
    have hsj := cellsReal_semi_mono 512 (by norm_num) hj2
    unfold Nmin
    calc cellsReal (St.semi 512 2) ≤ cellsReal (St.semi 512 j) := hsj
      _ ≤ cellsReal (St.semi n j) := by
        unfold cellsReal
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) (Real.sqrt_nonneg _)

theorem frac_nonneg (s : St) : 0 ≤ s.frac := by
  cases s with
  | start => simp [St.frac]
  | coh m => simp only [St.frac]; positivity
  | semi n j => simp only [St.frac]; positivity

theorem gp_mono {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') : gp c ≤ gp c' := by
  have h2 : c ^ 2 ≤ c' ^ 2 := by nlinarith
  have h3 : (1 + c ^ 2) ^ 2 ≤ (1 + c' ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by positivity : (0:ℝ) ≤ 2 + c ^ 2 + c' ^ 2)]
  unfold gp
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith

theorem rho2_nonneg (D c : ℝ) : 0 ≤ rho2 D c := by
  have hg : 0 ≤ gp c := by
    unfold gp
    refine div_nonneg ?_ (by norm_num)
    positivity
  unfold rho2
  refine div_nonneg ?_ (sq_nonneg D)
  exact mul_nonneg (mul_nonneg (by norm_num) tmg_Tobs_nonneg) hg

theorem rho2_mono (D : ℝ) {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') : rho2 D c ≤ rho2 D c' := by
  unfold rho2
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
  exact mul_le_mul_of_nonneg_left (gp_mono hc hcc) (mul_nonneg (by norm_num) tmg_Tobs_nonneg)

end GwPaper.Tm
