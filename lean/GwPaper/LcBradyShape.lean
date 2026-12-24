-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcBradyClosed

/-!
# Part Lc: shape of the Brady track — monotone and within `L/2` bins of the straight line (package `LcBradyShape`)

Statements:
* `lc_brady_nonneg`: for `0 ≤ d`, `0 ≤ bradyTrack L d s`.
* `lc_brady_le`: for `0 ≤ d` and `s < 2^L`, `bradyTrack L d s ≤ d - d / 2^L` (at most the last-leaf shift).
* `lc_brady_mono`: for `0 ≤ d` and `s ≤ s' < 2^L`, `bradyTrack L d s ≤ bradyTrack L d s'` (the track is a monotone
  staircase).
* `lc_brady_dev`: for every `d ∈ ℤ` and `s < 2^L`, `|bradyTrack L d s - d s / 2^L| ≤ L / 2`: the discrete track
  deviates from the straight line of slope `d / 2^L` bins per leaf by at most `L/2` bins.
  (Numerically the worst case is `0.5, 0.75, 0.875, 1.06, …, 1.72` for `L = 1..8`,
  exact rational arithmetic, `d ∈ [-5·2^L, 5·2^L]`.)

Proof plans (induction on `L` generalising `d s`; unfold `bradyTrack`, split `s < 2^L`).
* `lc_brady_nonneg`: `0 ≤ d → 0 ≤ d / 2` (`Int.ediv_nonneg`) and `0 ≤ (d+1)/2`; IH.
* `lc_brady_le`: `L = 0`: `0 ≤ d - d/1 = 0`. Step, case `s < 2^L`: IH gives `≤ d/2 - (d/2)/2^L`; need
  `d/2 - d/2^(L+1) ≤ d - d/2^(L+1)` (`(d/2)/2^L = d/2^(L+1)` by `Int.ediv_ediv_of_nonneg`, and `d/2 ≤ d` for `d ≥ 0`:
  `Int.ediv_le_self`). Case `s ≥ 2^L`: `(d+1)/2 + (d/2 - d/2^(L+1)) = d - d/2^(L+1)` (`lc_ceil_half`).
* `lc_brady_mono`: both in the same half: IH. `s < 2^L ≤ s'`: `τ_{L+1}(d,s) = τ_L(d/2, s) ≤ d/2 - (d/2)/2^L ≤ d/2
  ≤ (d+1)/2 ≤ (d+1)/2 + τ_L(d/2, s' - 2^L)` (`lc_brady_le`, `Int.ediv_nonneg`, `lc_brady_nonneg`, `omega`).
* `lc_brady_dev`: write `d / 2 = d/2 - r` (real), `r = (d % 2)/2 ∈ {0, 1/2}` (`Int.emod_two_eq_zero_or_one`,
  `Int.ediv_add_emod`, cast with `push_cast`), and `(d+1)/2 = d/2 + r` (`lc_ceil_half`). Case `s < 2^L`:
  `E_{L+1}(d, s) = E_L(d/2, s) - r s / 2^L` with `0 ≤ r s / 2^L ≤ 1/2` (`s < 2^L`, `div_le_one`), so
  `|E_{L+1}| ≤ L/2 + 1/2` is not yet enough: prove instead the two-sided statement
  `-L/2 ≤ E_L(d, s) ≤ L/2` by induction, in each case one side gains at most `1/2` and the other side nothing:
  case `s < 2^L`: `E_{L+1} ∈ [E_L - 1/2, E_L]`; case `s = 2^L + s'`: `E_{L+1} = E_L(d/2, s') + r (1 - s'/2^L)
  ∈ [E_L, E_L + 1/2]`. Here `E_L(d, s) := bradyTrack L d s - d s / 2^L` (reals). Use `abs_le` at the end;
  arithmetic by `nlinarith`/`linarith` after `field_simp` with `(2:ℝ)^(L+1) = 2 * 2^L` (`pow_succ`).
-/

namespace GwPaper.Lc

private theorem lcs_div_pow (d : ℤ) (m : ℕ) : d / 2 / 2 ^ m = d / 2 ^ (m + 1) := by
  rw [Int.ediv_ediv_of_nonneg (by norm_num : (0:ℤ) ≤ 2), pow_succ']

theorem lc_brady_nonneg (L : ℕ) {d : ℤ} (hd : 0 ≤ d) (s : ℕ) : 0 ≤ bradyTrack L d s := by
  induction L generalizing d s with
  | zero => simp [bradyTrack]
  | succ L ih =>
    have h0 : 0 ≤ d / 2 := by omega
    unfold bradyTrack
    split_ifs
    · exact ih h0 _
    · have := ih h0 (s - 2 ^ L)
      omega

theorem lc_brady_le (L : ℕ) {d : ℤ} (hd : 0 ≤ d) {s : ℕ} (hs : s < 2 ^ L) :
    bradyTrack L d s ≤ d - d / 2 ^ L := by
  induction L generalizing d s with
  | zero => simp [bradyTrack]
  | succ L ih =>
    have h0 : 0 ≤ d / 2 := by omega
    have hp : (0:ℕ) < 2 ^ L := by positivity
    have hp2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hq := lcs_div_pow d L
    unfold bradyTrack
    split_ifs with h
    · have := ih h0 h
      omega
    · have h' : s - 2 ^ L < 2 ^ L := by omega
      have := ih h0 h'
      omega

theorem lc_brady_mono (L : ℕ) {d : ℤ} (hd : 0 ≤ d) {s s' : ℕ} (hss : s ≤ s') (hs' : s' < 2 ^ L) :
    bradyTrack L d s ≤ bradyTrack L d s' := by
  induction L generalizing d s s' with
  | zero => simp [bradyTrack]
  | succ L ih =>
    have h0 : 0 ≤ d / 2 := by omega
    have hp : (0:ℕ) < 2 ^ L := by positivity
    have hp2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    by_cases h1 : s < 2 ^ L
    · by_cases h2 : s' < 2 ^ L
      · unfold bradyTrack
        simp only [h1, h2, if_true]
        exact ih h0 hss h2
      · have e1 := lc_brady_le L h0 h1
        have e2 := lc_brady_nonneg L h0 (s' - 2 ^ L)
        have e3 : 0 ≤ d / 2 / 2 ^ L := Int.ediv_nonneg h0 (by positivity)
        unfold bradyTrack
        simp only [h1, h2, if_true, if_false]
        omega
    · have h2 : ¬ s' < 2 ^ L := by omega
      unfold bradyTrack
      simp only [h1, h2, if_false]
      have := ih h0 (s := s - 2 ^ L) (s' := s' - 2 ^ L) (by omega) (by omega)
      omega

private theorem lcs_dev_aux (L : ℕ) (d : ℤ) {s : ℕ} (hs : s < 2 ^ L) :
    -((L : ℝ) / 2) ≤ (bradyTrack L d s : ℝ) - (d : ℝ) * ((s : ℝ) / 2 ^ L) ∧
    (bradyTrack L d s : ℝ) - (d : ℝ) * ((s : ℝ) / 2 ^ L) ≤ (L : ℝ) / 2 := by
  induction L generalizing d s with
  | zero =>
    have : s = 0 := by simpa using hs
    subst this
    simp [bradyTrack]
  | succ L ih =>
    have hP : (0:ℝ) < 2 ^ L := by positivity
    obtain ⟨r, hr, hdr⟩ : ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ d = 2 * (d / 2) + r := by
      refine ⟨d % 2, by omega, by omega⟩
    have hr' : (r : ℝ) = 0 ∨ (r : ℝ) = 1 := by
      rcases hr with h | h <;> simp [h]
    have hD : (d : ℝ) = 2 * ((d / 2 : ℤ) : ℝ) + r := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hdr
      simpa using this
    have hceil : (((d + 1) / 2 : ℤ) : ℝ) = ((d / 2 : ℤ) : ℝ) + r := by
      have : (d + 1) / 2 = d / 2 + r := by omega
      rw [this]; push_cast; ring
    have hpow : ((2:ℝ) ^ (L + 1)) = 2 * 2 ^ L := by rw [pow_succ]; ring
    set q : ℝ := ((d / 2 : ℤ) : ℝ) with hq
    unfold bradyTrack
    split_ifs with h
    · have hh : (s : ℝ) < 2 ^ L := by exact_mod_cast h
      have ha0 : 0 ≤ (s : ℝ) / 2 ^ L := by positivity
      have ha1 : (s : ℝ) / 2 ^ L ≤ 1 := by
        rw [div_le_one hP]; exact hh.le
      obtain ⟨i1, i2⟩ := ih (d / 2) h
      have e : (s : ℝ) / 2 ^ (L + 1) = ((s : ℝ) / 2 ^ L) / 2 := by
        rw [hpow]; field_simp
      rw [e, hD]
      push_cast
      set a : ℝ := (s : ℝ) / 2 ^ L
      rcases hr' with h1 | h1 <;> rw [h1] at * <;> constructor <;> nlinarith
    · have hs2 : s - 2 ^ L < 2 ^ L := by
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
        omega
      obtain ⟨i1, i2⟩ := ih (d / 2) hs2
      have hcast : (s : ℝ) = 2 ^ L + ((s - 2 ^ L : ℕ) : ℝ) := by
        have : s = 2 ^ L + (s - 2 ^ L) := by omega
        conv_lhs => rw [this]
        push_cast; ring
      have e : (s : ℝ) / 2 ^ (L + 1) = 1 / 2 + (((s - 2 ^ L : ℕ) : ℝ) / 2 ^ L) / 2 := by
        rw [hcast, hpow]; field_simp
      have ha0 : 0 ≤ ((s - 2 ^ L : ℕ) : ℝ) / 2 ^ L := by positivity
      have ha1 : ((s - 2 ^ L : ℕ) : ℝ) / 2 ^ L ≤ 1 := by
        rw [div_le_one hP]
        have : (s - 2 ^ L : ℕ) < 2 ^ L := hs2
        exact_mod_cast this.le
      rw [e, hD, show (((d + 1) / 2 + bradyTrack L (d / 2) (s - 2 ^ L) : ℤ) : ℝ)
        = (((d + 1) / 2 : ℤ) : ℝ) + (bradyTrack L (d / 2) (s - 2 ^ L) : ℝ) by push_cast; ring, hceil]
      set a : ℝ := ((s - 2 ^ L : ℕ) : ℝ) / 2 ^ L
      rcases hr' with h1 | h1 <;> rw [h1] at * <;> constructor <;> push_cast <;> nlinarith

theorem lc_brady_dev (L : ℕ) (d : ℤ) {s : ℕ} (hs : s < 2 ^ L) :
    |(bradyTrack L d s : ℝ) - (d : ℝ) * s / 2 ^ L| ≤ (L : ℝ) / 2 := by
  obtain ⟨h1, h2⟩ := lcs_dev_aux L d hs
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨h1, h2⟩

end GwPaper.Lc
