-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinFrame
import GwExponent.Algebra.ProdAdvBound

/-!
# FACTORS (3.0) on an interval window at any position (package `WinAdv`)

Difficulty: easy.

Statement: a statistic `f` depending only on the window letters `intSet m a nA` (`1 ≤ nA`, `a + nA ≤ m³`), with
(F-L), cut ranks `R_j ≤ ρ_j (sz + 1)` and H2 (`hdec`), has
  `γ₁(f) ≤ advB (729 Cbox8) (nA h²/m³) (nA⁶/m¹²) ρ J1 · N · √(sz + 1)`,
i.e. FACTORS (3.0) with the window's own `h_A² = ρ h²` and `N_A = ρ⁶ n²`. No hypothesis on the chirp; no
position or parity condition (compare `l1Adv_chirp_window`, ProdAdvChirp, centred windows only).
Source: FACTORS.md (3.0) with Lemma 1.1 (c) and Thm 1.2.

Proof plan.
1. `rw [← l1Adv_zeroOut (chirpMean m h) hwinf]` (ProdZeroOut).
2. `l1Adv_le_advB (zeroOut (intSet m a nA) (chirpMean m h))` with `C0 = 729 Cbox8` (`positivity`),
   `H = nA h²/m³` (`positivity`), `Dn = nA⁶/m¹²` (`positivity`, from `1 ≤ nA`, `1 ≤ m`) and
   `hfr := fun k hk => window_frame_interval hm hnA hwin h k hk`; the remaining arguments are passed through.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem l1Adv_chirp_interval {m : ℕ} (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3) (h : ℝ)
    (f : (CIdx m → Bool) → ℝ) (hwinf : DepOn (intSet m a nA) f) (hσ : 0 < nullVar f)
    {J1 : ℕ} (hFL : ∀ S : Finset (CIdx m), walsh f S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (R : ℕ → ℕ) {sz N : ℝ} (hsz : 0 ≤ sz) (hR : ∀ j ∈ Icc 24 J1, (R j : ℝ) ≤ ρ j * (sz + 1))
    (hdec : ∀ j ∈ Icc 24 J1, ∀ χ : CIdx m → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → CIdx m) → ℝ)
        (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R j) (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    l1Adv (chirpMean m h) f ≤
      advB (729 * (Cbox8 : ℝ)) ((nA : ℝ) * h ^ 2 / (m : ℝ) ^ 3) ((nA : ℝ) ^ 6 / (m : ℝ) ^ 12) ρ J1 *
        N * Real.sqrt (sz + 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnApos : (0 : ℝ) < (nA : ℝ) := by exact_mod_cast (show 0 < nA by omega)
  -- the window's own frame bound, transported to the zeroed-out measure (`l1Adv_zeroOut`)
  rw [← l1Adv_zeroOut (chirpMean m h) hwinf]
  exact l1Adv_le_advB (zeroOut (intSet m a nA) (chirpMean m h)) (by positivity) (by positivity)
    (div_pos (pow_pos hnApos 6) (pow_pos hmpos 12))
    (fun k hk => window_frame_interval hm hnA hwin h k hk) f hσ hFL ρ R hsz hR hdec

end GwExponent.Algebra
