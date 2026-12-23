-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValThm5
import GwExponent.Algebra.ValChirpLowDeg
import GwExponent.Algebra.ValChirpBasics

/-!
# VALIANT.md Theorem 5 and Corollary 6 for the Boolean chirp (package `ValMain`, headline theorems)

The expand-and-aggregate family (VALIANT.md 3.1) against the chirp ensemble `chirpMean m h`
(`n = m³` times, two bits per time, `n² = m⁶` labels), under the box-count hypothesis `ChirpBoxCount8 C`
(ORDERED.md sect. 1; part A; the only analytic input).

* `thm5_chirp_local` (Theorem 5, class `F(w)`, `w r² ≤ 1`): if at least `(1-η) n²` labels are detected by a
  statistic with constant `0 < c ≤ 1`, then `c² < 2 D (w r²)³` or `(1-η) c¹⁶ n² ≤ N · 4·729·8¹⁶·C·h¹⁸`.
* `thm5_chirp_mono` (Theorem 5, class `F_mono`, `r² ≤ 1`): `c² < 4 D r⁶` or the same bound on `N`.
* `cor6_chirp_local` (Corollary 6, without the gate-count step): if `2 ≤ m`, `1 ≤ h`, `h² ≤ n` and
  `w h² ≤ n^{1/3}` then `max(D, N) ≥ n² · min(32 c²/125, (1-η) c¹⁶/(4·729·8¹⁶·C·h¹⁸))`, i.e. `n²/polylog`
  for `h = (log n)^a`.
* `cor6_chirp_mono`: if `5 h² ≤ 4 n` then `max(D, N) ≥ min(16 c² n³/(125 h⁶), (1-η) c¹⁶ n²/(4·729·8¹⁶·C·h¹⁸))`.

The gate-count step of Corollary 6 ("cost ≥ max(D, N) - 2n - 1") is a modelling statement about circuits and is
not formalised; `D` and `N` here count features and statistics (duplicates allowed, which only weakens the
hypothesis on the scheme).

Source: VALIANT.md 3.3, Theorem 5, Corollary 6.

Proof plan.
1. `thm5_chirp_local`: `thm5_local` (ValThm5) with `L = Fin (m³)`, `Θ = Label m`, `x = chirpR2 m h`
   (`chirpR2_nonneg`, `timeWeight_chirp_le`), `K = chirpK C m h` (`chirpK_nonneg`, `chirp_frames`),
   `card_label` to rewrite `card Θ = m⁶`. In the second alternative use `lCount_chirp_le` with `δ = c/2`
   (`0 < c/2 ≤ 1`): `m⁶ lCount ≤ 4·729·C·h¹⁸ (8/c)¹⁶`; multiply by `c¹⁶`
   (`(4/(c/2))¹⁶ c¹⁶ = 8¹⁶`: `div_div_eq_mul_div`, `div_pow`, `field_simp`), `N ≥ 0`, `mul_le_mul_of_nonneg_left`.
2. `thm5_chirp_mono`: same with `thm5_mono`.
3. `cor6_chirp_local`: `w r² ≤ w · 5h²/(4m³) ≤ 5/(4m²) ≤ 1` (`chirpR2_le`, `hw`, `m ≥ 2`); apply step 1.
   Case 1: `c² < 2 D (w r²)³ ≤ 2 D (5/(4m²))³` (`pow_le_pow_left₀`) gives `m⁶ · 32c²/125 ≤ D`
   (`le_div_iff₀`, `nlinarith`). Case 2: `(1-η) c¹⁶ m⁶ ≤ N · Q` with `Q = 4·729·8¹⁶·C·h¹⁸ > 0`
   (`chirpBoxCount8_one_le`, `h ≥ 1`), so `m⁶ (1-η) c¹⁶/Q ≤ N` (`div_le_iff₀`). Finish with `min_le_left`/`min_le_right`,
   `le_max_left`/`le_max_right`, `Nat.cast_max`.
4. `cor6_chirp_mono`: `r² ≤ 5h²/(4m³) ≤ 1`; step 2; case 1 gives `D > 16 c² m⁹/(125 h⁶)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The chirp box constant times `4 · 729 · 8¹⁶ · h¹⁸` is positive (`C ≥ 1`, `h ≥ 1`). -/
private lemma chirp_Q_pos {C : ℝ} (hC : ChirpBoxCount8 C) {h : ℝ} (hh : 1 ≤ h) :
    0 < 4 * 729 * 8 ^ 16 * C * h ^ 18 := by
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos (chirpBoxCount8_one_le hC)
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le one_pos hh
  exact mul_pos (mul_pos (by norm_num) hC0) (pow_pos hh0 18)

/-- Scaling identity: `(4 / (c/2))^16 · c^16 = 8^16`. -/
private lemma chirp_scale16 {c : ℝ} (hc : 0 < c) : (4 / (c / 2)) ^ 16 * c ^ 16 = 8 ^ 16 := by
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff (half_pos hc).ne']
  ring

/-- Second alternative of Theorem 5 for the chirp, cleared of the denominators:
`(1-η) c¹⁶ m⁶ ≤ N · 4·729·8¹⁶·C·h¹⁸`. -/
private lemma chirp_second_alt {C : ℝ} (hC0 : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {N : ℕ}
    (hN : (1 - η) * (m : ℝ) ^ 6 ≤ N * ((m : ℝ) ^ 6 * lCount (chirpK C m h) 4 (c / 2))) :
    (1 - η) * c ^ 16 * (m : ℝ) ^ 6 ≤ N * (4 * 729 * 8 ^ 16 * C * h ^ 18) := by
  have hl := lCount_chirp_le hC0 m hm hh (half_pos hc) (by linarith)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc16 : (0 : ℝ) ≤ c ^ 16 := pow_nonneg hc.le 16
  calc (1 - η) * c ^ 16 * (m : ℝ) ^ 6 = c ^ 16 * ((1 - η) * (m : ℝ) ^ 6) := by ring
    _ ≤ c ^ 16 * (N * ((m : ℝ) ^ 6 * lCount (chirpK C m h) 4 (c / 2))) :=
        mul_le_mul_of_nonneg_left hN hc16
    _ = (N * c ^ 16) * ((m : ℝ) ^ 6 * lCount (chirpK C m h) 4 (c / 2)) := by ring
    _ ≤ (N * c ^ 16) * (4 * 729 * C * h ^ 18 * (4 / (c / 2)) ^ 16) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg hN0 hc16)
    _ = N * (4 * 729 * C * h ^ 18) * ((4 / (c / 2)) ^ 16 * c ^ 16) := by ring
    _ = N * (4 * 729 * 8 ^ 16 * C * h ^ 18) := by rw [chirp_scale16 hc]; ring

/-- Corollary 6 case 2 in the form `m⁶ · (1-η) c¹⁶ / Q ≤ N`, with `Q = 4·729·8¹⁶·C·h¹⁸`. -/
private lemma chirp_case2 {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {N : ℕ}
    (hN : (1 - η) * (m : ℝ) ^ 6 ≤ N * ((m : ℝ) ^ 6 * lCount (chirpK C m h) 4 (c / 2))) :
    (m : ℝ) ^ 6 * ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18)) ≤ N := by
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have h3 := chirp_second_alt hC0 m hm hh hc hc1 hN
  rw [show (m : ℝ) ^ 6 * ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18))
      = ((1 - η) * c ^ 16 * (m : ℝ) ^ 6) / (4 * 729 * 8 ^ 16 * C * h ^ 18) by ring,
    div_le_iff₀ (chirp_Q_pos hC hh)]
  exact h3

/-- **VALIANT.md Theorem 5, class `F(w)`, Boolean chirp.** -/
theorem thm5_chirp_local {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    {D N w : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hloc : Sc.Local w)
    (hwr : (w : ℝ) * chirpR2 m h ≤ 1) {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    c ^ 2 < 2 * (D : ℝ) * ((w : ℝ) * chirpR2 m h) ^ 3 ∨
      (1 - η) * c ^ 16 * (m : ℝ) ^ 6 ≤ N * (4 * 729 * 8 ^ 16 * C * h ^ 18) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) ^ 6 := by
    rw [card_label]; push_cast; ring
  have hdet' : (1 - η) * ((Fintype.card (Label m) : ℕ) : ℝ) ≤
      ((detected (chirpMean m h) Sc c).card : ℝ) := by
    rw [hcard]; exact hdet
  rcases thm5_local (chirpMean m h) Sc hloc (chirpR2_nonneg m h) hwr
      (fun θ l => timeWeight_chirp_le m hm h θ l) hc (chirpK C m h)
      (fun j _ => chirpK_nonneg hC m h j) (chirp_frames hC m hm h) hdet' with h1 | h2
  · exact Or.inl h1
  · refine Or.inr (chirp_second_alt hC0 m hm hh hc hc1 ?_)
    rw [hcard] at h2
    exact h2

/-- **VALIANT.md Theorem 5, class `F_mono`, Boolean chirp.** -/
theorem thm5_chirp_mono {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    {D N : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hmono : Sc.Mono)
    (hr1 : chirpR2 m h ≤ 1) {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    c ^ 2 < 4 * (D : ℝ) * chirpR2 m h ^ 3 ∨
      (1 - η) * c ^ 16 * (m : ℝ) ^ 6 ≤ N * (4 * 729 * 8 ^ 16 * C * h ^ 18) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) ^ 6 := by
    rw [card_label]; push_cast; ring
  have hdet' : (1 - η) * ((Fintype.card (Label m) : ℕ) : ℝ) ≤
      ((detected (chirpMean m h) Sc c).card : ℝ) := by
    rw [hcard]; exact hdet
  rcases thm5_mono (chirpMean m h) Sc hmono (chirpR2_nonneg m h) hr1
      (fun θ l => timeWeight_chirp_le m hm h θ l) hc (chirpK C m h)
      (fun j _ => chirpK_nonneg hC m h j) (chirp_frames hC m hm h) hdet' with h1 | h2
  · exact Or.inl h1
  · refine Or.inr (chirp_second_alt hC0 m hm hh hc hc1 ?_)
    rw [hcard] at h2
    exact h2

/-- **VALIANT.md Corollary 6, class `F(w)`** (finite form; `n = m³`, so `m⁶ = n²`, `m = n^{1/3}`). -/
theorem cor6_chirp_local {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 2 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (hhm : h ^ 2 ≤ (m : ℝ) ^ 3) {D N w : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hloc : Sc.Local w)
    (hw : (w : ℝ) * h ^ 2 ≤ m) {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    (m : ℝ) ^ 6 * min (32 * c ^ 2 / 125) ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18)) ≤
      ((max D N : ℕ) : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm0 6
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  -- w r² ≤ w · 5h²/(4m³) ≤ m · 5/(4m³) = 5/(4m²) ≤ 1
  have hwr' : (w : ℝ) * chirpR2 m h ≤ 5 / (4 * (m : ℝ) ^ 2) := by
    calc (w : ℝ) * chirpR2 m h ≤ (w : ℝ) * (5 * h ^ 2 / (4 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (chirpR2_le m hm1 hhm) hw0
      _ = ((w : ℝ) * h ^ 2) * (5 / (4 * (m : ℝ) ^ 3)) := by ring
      _ ≤ (m : ℝ) * (5 / (4 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 5 / (4 * (m : ℝ) ^ 2) := by field_simp
  have h54 : 5 / (4 * (m : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hwr : (w : ℝ) * chirpR2 m h ≤ 1 := le_trans hwr' h54
  have hpow : ((w : ℝ) * chirpR2 m h) ^ 3 ≤ (5 / (4 * (m : ℝ) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hw0 (chirpR2_nonneg m h)) hwr' 3
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) ^ 6 := by
    rw [card_label]; push_cast; ring
  have hdet' : (1 - η) * ((Fintype.card (Label m) : ℕ) : ℝ) ≤
      ((detected (chirpMean m h) Sc c).card : ℝ) := by
    rw [hcard]; exact hdet
  rcases thm5_local (chirpMean m h) Sc hloc (chirpR2_nonneg m h) hwr
      (fun θ l => timeWeight_chirp_le m hm1 h θ l) hc (chirpK C m h)
      (fun j _ => chirpK_nonneg hC m h j) (chirp_frames hC m hm1 h) hdet' with h1 | h2
  · -- case 1: c² < 2 D (w r²)³ ≤ 2 D (5/(4m²))³, so m⁶ · 32c²/125 ≤ D
    have hc2 : c ^ 2 < 2 * (D : ℝ) * (5 / (4 * (m : ℝ) ^ 2)) ^ 3 :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
    have e : 2 * (D : ℝ) * (5 / (4 * (m : ℝ) ^ 2)) ^ 3 * (m : ℝ) ^ 6 = 125 / 32 * D := by
      field_simp
      ring
    have hlt := mul_lt_mul_of_pos_right hc2 hm6
    rw [e] at hlt
    have key : (m : ℝ) ^ 6 * (32 * c ^ 2 / 125) ≤ D := by linarith
    have hD : (m : ℝ) ^ 6 * min (32 * c ^ 2 / 125) ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18))
        ≤ D :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hm6.le).trans key
    rw [Nat.cast_max]
    exact hD.trans (le_max_left _ _)
  · -- case 2: m⁶ (1-η) c¹⁶ / Q ≤ N
    rw [hcard] at h2
    have hB := chirp_case2 hC m hm1 hh hc hc1 h2
    have hD : (m : ℝ) ^ 6 * min (32 * c ^ 2 / 125) ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18))
        ≤ N :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hm6.le).trans hB
    rw [Nat.cast_max]
    exact hD.trans (le_max_right _ _)

/-- **VALIANT.md Corollary 6, class `F_mono`** (finite form). -/
theorem cor6_chirp_mono {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (hhm : 5 * h ^ 2 ≤ 4 * (m : ℝ) ^ 3) {D N : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hmono : Sc.Mono)
    {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    min ((m : ℝ) ^ 9 * (16 * c ^ 2 / (125 * h ^ 6)))
        ((m : ℝ) ^ 6 * ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * C * h ^ 18))) ≤
      ((max D N : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm0 6
  have hm9 : (0 : ℝ) < (m : ℝ) ^ 9 := pow_pos hm0 9
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le one_pos hh
  have hh6 : (0 : ℝ) < 125 * h ^ 6 := mul_pos (by norm_num) (pow_pos hh0 6)
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  -- r² ≤ 5h²/(4m³) ≤ 1
  have hh2 : h ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg h]
  have hs1 : 5 * h ^ 2 / (4 * (m : ℝ) ^ 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hr1 : chirpR2 m h ≤ 1 := le_trans (chirpR2_le m hm hh2) hs1
  have hpow : chirpR2 m h ^ 3 ≤ (5 * h ^ 2 / (4 * (m : ℝ) ^ 3)) ^ 3 :=
    pow_le_pow_left₀ (chirpR2_nonneg m h) (chirpR2_le m hm hh2) 3
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) ^ 6 := by
    rw [card_label]; push_cast; ring
  have hdet' : (1 - η) * ((Fintype.card (Label m) : ℕ) : ℝ) ≤
      ((detected (chirpMean m h) Sc c).card : ℝ) := by
    rw [hcard]; exact hdet
  rcases thm5_mono (chirpMean m h) Sc hmono (chirpR2_nonneg m h) hr1
      (fun θ l => timeWeight_chirp_le m hm h θ l) hc (chirpK C m h)
      (fun j _ => chirpK_nonneg hC m h j) (chirp_frames hC m hm h) hdet' with h1 | h2
  · -- case 1: c² < 4 D r⁶ ... ≤ 4 D (5h²/(4m³))³, so m⁹ · 16c²/(125h⁶) ≤ D
    have hc2 : c ^ 2 < 4 * (D : ℝ) * (5 * h ^ 2 / (4 * (m : ℝ) ^ 3)) ^ 3 :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
    have e : 4 * (D : ℝ) * (5 * h ^ 2 / (4 * (m : ℝ) ^ 3)) ^ 3 * (m : ℝ) ^ 9
        = 125 * h ^ 6 / 16 * D := by
      field_simp
      ring
    have hlt := mul_lt_mul_of_pos_right hc2 hm9
    rw [e] at hlt
    have key : (m : ℝ) ^ 9 * (16 * c ^ 2 / (125 * h ^ 6)) ≤ D := by
      rw [show (m : ℝ) ^ 9 * (16 * c ^ 2 / (125 * h ^ 6)) = (16 * (c ^ 2 * (m : ℝ) ^ 9)) / (125 * h ^ 6)
        by ring, div_le_iff₀ hh6]
      linarith
    rw [Nat.cast_max]
    exact (min_le_left _ _ |>.trans key).trans (le_max_left _ _)
  · -- case 2: m⁶ (1-η) c¹⁶ / Q ≤ N
    rw [hcard] at h2
    have hB := chirp_case2 hC m hm hh hc hc1 h2
    rw [Nat.cast_max]
    exact (min_le_right _ _ |>.trans hB).trans (le_max_right _ _)

end GwExponent.Algebra
