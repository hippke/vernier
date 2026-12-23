-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevCor44
import GwExponent.Algebra.Unconditional

/-!
# Cor 4.4 for the chirp: blocks of 8 colour classes, explicit constants, no hypothesis on the chirp

Source: LEVELSET.md Cor 4.4 with `Γ_t ≤ C_0 h^{16}/(8! n²)` (Lemma 1.2 (c)), `C_0 = 729 Cbox8`, `n² = m⁶`.

Statements (`m ≥ 1`, `μ = chirpMean m h`, `b = 8`, `d = e + 1` blocks, `j = 8(e+1)` colour classes):
* `cor44_chirp`: `c² (8!)^{e+1} m^{6(e+1)} ≤ 4 (4(e+1)K)^{e+1} R^e (729 Cbox8 h^{16})^{e+1}`.
* `cor44_chirp_max`: if `h ≠ 0`, `1 ≤ e` and `4(e+1) K · 729 Cbox8 h^{16} ≤ 8! m⁶`, then
  `min 1 (c²/4) · 8! m⁶ / (4 (e+1) K · 729 Cbox8 h^{16}) ≤ R`;
  with `4(e+1) = j/2` this is the notes' `max_t R_t ≥ min(1, c²/4) · 2 · 8! n² / (j K C_0 h^{16})`.

Plan. `cor44` / `cor44_max` with `Kf = 729 Cbox8 h^{16}/m⁶` (`chirp_frame_uncond m hm h 8 le_rfl`,
`h^(2*8) = h^16` by `norm_num`); `Kf > 0` from `h ≠ 0` (`pow_pos`/`Even.pow_pos`, `Cbox8 > 0` by `norm_num [Cbox8]`
or `Nat.cast_pos`), `m > 0`. Clear denominators (`div_pow`, `field_simp`, `ring`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem cor44_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {e R : ℕ} (χ : CIdx m → Fin (e + 1) × Fin 8)
    {T : (Fin e → Fin 8 → CIdx m) → (Fin 8 → CIdx m) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin 8 → CIdx m) → ℝ} {C : (Fin e → Fin R) → (Fin 8 → CIdx m) → ℝ}
    (hTk : IsBlockTucker T R p C) {c K : ℝ} (hc : 0 < c) (hσ : 0 < bNormSq T)
    (hsp : BSpread (chirpMean m h) T c K) :
    c ^ 2 * ((Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6) ^ (e + 1) ≤
      4 * (4 * (e + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * (729 * (Cbox8 : ℝ) * h ^ 16) ^ (e + 1) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm6 : (m : ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 hm0.ne'
  have hh : 0 ≤ h ^ (2 * 8) := by rw [pow_mul]; positivity
  have hKf0 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hh) (by positivity)
  have hK16 : (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) * (m : ℝ) ^ 6 =
      729 * (Cbox8 : ℝ) * h ^ 16 := by
    rw [div_mul_cancel₀ _ hm6]
  have key := cor44 (chirpMean m h) χ hT hTk (chirp_frame_uncond m hm h 8 le_rfl) hKf0 hc hσ hsp
  calc c ^ 2 * ((Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6) ^ (e + 1)
      = (c ^ 2 * (Nat.factorial 8 : ℝ) ^ (e + 1)) * ((m : ℝ) ^ 6) ^ (e + 1) := by ring
    _ ≤ (4 * (4 * (e + 1) * K) ^ (e + 1) * (R : ℝ) ^ e *
          (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) ^ (e + 1)) * ((m : ℝ) ^ 6) ^ (e + 1) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = 4 * (4 * (e + 1) * K) ^ (e + 1) * (R : ℝ) ^ e *
          ((729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) * (m : ℝ) ^ 6) ^ (e + 1) := by
        rw [mul_pow]; ring
    _ = 4 * (4 * (e + 1) * K) ^ (e + 1) * (R : ℝ) ^ e * (729 * (Cbox8 : ℝ) * h ^ 16) ^ (e + 1) := by
        rw [hK16]

theorem cor44_chirp_max (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) {e R : ℕ} (he : 1 ≤ e)
    (χ : CIdx m → Fin (e + 1) × Fin 8)
    {T : (Fin e → Fin 8 → CIdx m) → (Fin 8 → CIdx m) → ℝ} (hT : BSetML χ T)
    {p : Fin e → Fin R → (Fin 8 → CIdx m) → ℝ} {C : (Fin e → Fin R) → (Fin 8 → CIdx m) → ℝ}
    (hTk : IsBlockTucker T R p C) {c K : ℝ} (hc : 0 < c) (hσ : 0 < bNormSq T)
    (hsp : BSpread (chirpMean m h) T c K)
    (hX : 4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16) ≤ (Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6) :
    min 1 (c ^ 2 / 4) * ((Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6 / (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16)))
      ≤ R := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm6 : (m : ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 hm0.ne'
  have hCb : (0 : ℝ) < (Cbox8 : ℝ) := by
    exact_mod_cast (show 0 < Cbox8 by norm_num [Cbox8])
  have hh16 : 0 < h ^ (2 * 8) := by rw [pow_mul]; positivity
  have hKf0 : 0 < 729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6 :=
    div_pos (mul_pos (mul_pos (by norm_num) hCb) hh16) (pow_pos hm0 6)
  have h16 : h ^ (2 * 8) = h ^ 16 := by norm_num
  have hX' : 4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) ≤
      (Nat.factorial 8 : ℝ) := by
    have hrw : 4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) =
        (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ (2 * 8))) / (m : ℝ) ^ 6 := by ring
    rw [hrw, div_le_iff₀ (pow_pos hm0 6), h16]
    exact hX
  have key := cor44_max (chirpMean m h) he χ hT hTk (chirp_frame_uncond m hm h 8 le_rfl) hKf0 hc hσ hsp hX'
  have e1 : (Nat.factorial 8 : ℝ) * (m : ℝ) ^ 6 / (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16)) =
      (Nat.factorial 8 : ℝ) / (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6)) := by
    have hrw : 4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6) =
        (4 * (e + 1) * K * (729 * (Cbox8 : ℝ) * h ^ 16)) / (m : ℝ) ^ 6 := by
      rw [h16]; ring
    rw [hrw, div_div_eq_mul_div]
  rw [e1]
  exact key

end GwExponent.Algebra
