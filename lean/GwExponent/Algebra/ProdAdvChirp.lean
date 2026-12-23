-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdAdvBound
import GwExponent.Algebra.ProdWinFrame
import GwExponent.Algebra.CutChirp

/-!
# FACTORS (3.0) for the chirp: full frame (any block) and centred window (package `ProdAdvChirp`)

Under (F-L) at degrees `[24, J1]`, H2_j with constant `N'` and cut ranks `R_j ≤ ρ_j (s + 1)` (the hypotheses of
`degree_bound_chirp`, CutMain, at every degree of `f`):
* `l1Adv_chirp_full` (Lemma 1.1 (a), any factor): `γ₁(f) ≤ advB (729 Cbox8) h² m⁶ ρ J1 · N' · √(s + 1)`;
* `l1Adv_chirp_window` (Lemma 1.1 (b), `f` depending only on the centred window of `mA³` samples):
  `γ₁(f) ≤ advB (729·64 Cbox8) (mA³h²/m³) (mA¹⁸/m¹²) ρ J1 · N' · √(s + 1)`.
No hypothesis on the chirp. Source: FACTORS.md (3.0), Lemma 1.1 (a), (b), Thm 1.2.

Proof plan.
1. `l1Adv_chirp_full`: `l1Adv_le_advB` with `μ = chirpMean m h`, `C0 = 729 Cbox8`, `H = h²`, `Dn = m⁶`,
   `hfr = chirp_frame_geom` (CutChirp), `m⁶ > 0`.
2. `l1Adv_chirp_window`: `l1Adv_zeroOut` (rewrite `γ₁` for `zeroOut (winSet m mA) (chirpMean m h)`), then
   `l1Adv_le_advB` with `hfr = win_frame`, `mA¹⁸/m¹² > 0`, `mA³h²/m³ ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem l1Adv_chirp_full (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (f : (CIdx m → Bool) → ℝ) (hσ : 0 < nullVar f)
    {J1 : ℕ} (hFL : ∀ S : Finset (CIdx m), walsh f S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (R : ℕ → ℕ) {sz N : ℝ} (hsz : 0 ≤ sz) (hR : ∀ j ∈ Icc 24 J1, (R j : ℝ) ≤ ρ j * (sz + 1))
    (hdec : ∀ j ∈ Icc 24 J1, ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
        (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R j) (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    l1Adv (chirpMean m h) f ≤ advB (729 * (Cbox8 : ℝ)) (h ^ 2) ((m : ℝ) ^ 6) ρ J1 * N * Real.sqrt (sz + 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) := by positivity
  exact l1Adv_le_advB (chirpMean m h) (C0 := 729 * (Cbox8 : ℝ)) (H := h ^ 2) (Dn := (m : ℝ) ^ 6) hC0
    (sq_nonneg h) (pow_pos hmpos 6) (fun k hk => chirp_frame_geom m hm h k hk) f hσ hFL ρ R hsz hR hdec

theorem l1Adv_chirp_window {m mA : ℕ} (hmA1 : 1 ≤ mA) (hmA : mA ≤ m) (hpar : 2 ∣ m ^ 3 - mA ^ 3) (h : ℝ)
    (f : (CIdx m → Bool) → ℝ) (hwin : DepOn (winSet m mA) f) (hσ : 0 < nullVar f)
    {J1 : ℕ} (hFL : ∀ S : Finset (CIdx m), walsh f S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (R : ℕ → ℕ) {sz N : ℝ} (hsz : 0 ≤ sz) (hR : ∀ j ∈ Icc 24 J1, (R j : ℝ) ≤ ρ j * (sz + 1))
    (hdec : ∀ j ∈ Icc 24 J1, ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
        (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R j) (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    l1Adv (chirpMean m h) f ≤
      advB (729 * 64 * (Cbox8 : ℝ)) ((mA : ℝ) ^ 3 * h ^ 2 / (m : ℝ) ^ 3) ((mA : ℝ) ^ 18 / (m : ℝ) ^ 12) ρ J1 *
        N * Real.sqrt (sz + 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmApos : (0 : ℝ) < (mA : ℝ) := by exact_mod_cast (show 0 < mA by omega)
  have hC0 : (0 : ℝ) ≤ 729 * 64 * (Cbox8 : ℝ) := by positivity
  have hH : (0 : ℝ) ≤ (mA : ℝ) ^ 3 * h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have hD : (0 : ℝ) < (mA : ℝ) ^ 18 / (m : ℝ) ^ 12 := div_pos (pow_pos hmApos 18) (pow_pos hmpos 12)
  rw [← l1Adv_zeroOut (chirpMean m h) hwin]
  exact l1Adv_le_advB (zeroOut (winSet m mA) (chirpMean m h)) (C0 := 729 * 64 * (Cbox8 : ℝ))
    (H := (mA : ℝ) ^ 3 * h ^ 2 / (m : ℝ) ^ 3) (Dn := (mA : ℝ) ^ 18 / (m : ℝ) ^ 12) hC0 hH hD
    (fun k hk => win_frame hmA1 hmA hpar h k hk) f hσ hFL ρ R hsz hR hdec

end GwExponent.Algebra
