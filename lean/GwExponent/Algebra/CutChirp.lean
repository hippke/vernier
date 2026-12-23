-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutGeom
import GwExponent.Algebra.Unconditional

/-!
# LOWER.md Lemma 3.1 for the Boolean chirp, no hypotheses (package `CutChirp`)

For a set-multilinear `T` on `j` rows (colouring `χ : CIdx m → Fin j`) of flattening rank `≤ R` across a cut
with both sides `≥ 8`:
`E_θ |T(μ_θ)| ≤ 729 Cbox8 · √(2^j) · √(R λ_j) / n · ‖T‖`, `n = m³`, `λ_j = lamJ m h j`.

Proof plan.
1. `chirp_frame_geom`: `chirp_frame_uncond m hm h k hk` has constant `729 Cbox8 h^{2k} / m⁶`; rewrite
   `h^{2k} = (h²)^k` (`pow_mul`) to get the form `C0 · H^k / D` with `C0 = 729 Cbox8`, `H = h²`,
   `D = m⁶` (`Cbox8 ≥ 0`: `Nat.cast_nonneg`).
2. `cut_transfer_chirp`: `cut_transfer_geom` with `κ = Fin j` (`Fintype.card_fin`), then
   `√(R h^{2j}/j!) / m⁶ = √(R · lamJ m h j) / m³` (unfold `lamJ`; `Real.sqrt_div'`/`Real.sqrt_mul`,
   `Real.sqrt_sq` for `m³ ≥ 0`, `(m³)² = m⁶`; `m ≥ 1` so `m ≠ 0`; `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The unconditional chirp frame bound, rewritten with the geometric form `C0 · H^k / D`
(`h^(2k) = (h²)^k`). -/
theorem chirp_frame_geom (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (k : ℕ) (hk : 8 ≤ k) :
    FrameBound (chirpMean m h) k (729 * (Cbox8 : ℝ) * (h ^ 2) ^ k / (m : ℝ) ^ 6) := by
  have h1 := chirp_frame_uncond m hm h k hk
  rw [pow_mul] at h1
  exact h1

/-- Radicand identity: `√(R (h²)^j / j!) / m⁶ = √(R λ_j) / m³` for `m ≥ 1`. -/
private lemma sqrt_chirp_rad (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j R : ℕ) :
    Real.sqrt ((R : ℝ) * (h ^ 2) ^ j / (j.factorial : ℝ)) / (m : ℝ) ^ 6 =
      Real.sqrt ((R : ℝ) * lamJ m h j) / (m : ℝ) ^ 3 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hmpos 3
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have e1 : (R : ℝ) * (h ^ 2) ^ j / (j.factorial : ℝ) =
      ((m : ℝ) ^ 3) ^ 2 * ((R : ℝ) * lamJ m h j) := by
    unfold lamJ
    rw [← pow_mul, mul_comm 2 j]
    field_simp
  rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm3.le]
  field_simp

theorem cut_transfer_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (χ : CIdx m → Fin j)
    (A : Finset (Fin j)) (hA8 : 8 ≤ A.card) (hB8 : 8 ≤ Aᶜ.card) {R : ℕ}
    (T : (Fin j → CIdx m) → ℝ) (hT : SetML χ T) (hR : CutRankLE A R T) :
    resp (chirpMean m h) T ≤
      729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * Real.sqrt (R * lamJ m h j) / (m : ℝ) ^ 3 * tNorm T := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  have hH : (0 : ℝ) ≤ h ^ 2 := sq_nonneg h
  have hD : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmpos 6
  have hfr : ∀ k : ℕ, 8 ≤ k →
      FrameBound (chirpMean m h) k (729 * (Cbox8 : ℝ) * (h ^ 2) ^ k / (m : ℝ) ^ 6) :=
    fun k hk => chirp_frame_geom m hm h k hk
  have key := cut_transfer_geom (chirpMean m h) (C0 := 729 * (Cbox8 : ℝ)) (H := h ^ 2)
    (D := (m : ℝ) ^ 6) hC0 hH hD hfr χ A hA8 hB8 T hT hR
  rw [Fintype.card_fin] at key
  refine key.trans (le_of_eq ?_)
  linear_combination (729 * (Cbox8 : ℝ) * Real.sqrt (2 ^ j) * tNorm T) * sqrt_chirp_rad m hm h j R

end GwExponent.Algebra
