-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Main
import GwExponent.Algebra.ValMain
import GwExponent.Algebra.Box8Main

/-!
# Polynomial detectors for the Boolean chirp: headline theorems without hypotheses on the chirp

The theorems of `Main.lean` (frame estimate, ordered-lift theorem, read-once branching programs) and of
`ValMain.lean` (explicit-feature schemes of the outlier-correlation family) take the box count
`ChirpBoxCount8 C` as a hypothesis. `Box8Main.lean` proves it with the explicit constant
`Cbox8 = 8 · 40320 · 67436800`. This file combines them; nothing else is added.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The box-count constant as a real number is non-negative. -/
private lemma cbox8_nonneg : (0 : ℝ) ≤ (Cbox8 : ℝ) := Nat.cast_nonneg _

/-- Frame estimate at every word length `j ≥ 8` for the chirp ensemble. -/
theorem chirp_frame_uncond (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j : ℕ) (hj : 8 ≤ j) :
    FrameBound (chirpMean m h) j (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) :=
  chirp_frame chirpBoxCount8_explicit m hm h j hj

/-- Read-once oblivious branching programs computing a spread detector for the chirp have at least
`n² / (16 · 729 · Cbox8 · K · h¹⁶) - 1` vertices, for all large `m`. -/
theorem roabp_chirp_asymp_uncond {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (P : ROABP (CIdx m) V), P.WF → ∀ K : ℝ,
        0 < nullVar P.cubeFun →
        IsSpread (chirpMean m (Real.log ((m : ℝ) ^ 3) ^ a)) P.cubeFun c K →
        (m : ℝ) ^ 6 ≤
          16 * 729 * (Cbox8 : ℝ) * K * (Real.log ((m : ℝ) ^ 3) ^ a) ^ 16 *
            ((Fintype.card V : ℝ) + 1) :=
  roabp_chirp_asymp cbox8_nonneg chirpBoxCount8_explicit ha hc

/-- Ordered-lift theorem (spread version) for the chirp. -/
theorem ordered_lift_chirp_asymp_uncond {a B κ c : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hc : 0 < c) :
    ∃ b N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ (f : (CIdx m → Bool) → ℝ) (g : List (CIdx m) → ℝ) (D : ℕ) (k0 K : ℝ),
        SupportedLen g D → (D : ℝ) ≤ ((m : ℝ) ^ 3) ^ B → IsLift f g →
        0 < k0 → k0 ≤ ((m : ℝ) ^ 3) ^ κ → 0 < nullVar f →
        IsSpread (chirpMean m (Real.log ((m : ℝ) ^ 3) ^ a)) f c K →
        (∀ j, lenNormSq g j ≤ (((m : ℝ) ^ 3) ^ B * k0 ^ j) ^ 2 * nullVar f) →
        ((m : ℝ) ^ 3) ^ (2 - 16 * κ) ≤
          4 * 729 * (Cbox8 : ℝ) * K * Real.log ((m : ℝ) ^ 3) ^ (2 * b + 16 * a) * hankelRank g :=
  ordered_lift_chirp_asymp cbox8_nonneg chirpBoxCount8_explicit ha hB hκ hc

/-- Explicit-feature schemes with features on at most `w` time samples: `max(D, N) ≥ c' n² / h¹⁸`. -/
theorem cor6_chirp_local_uncond (m : ℕ) (hm : 2 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (hhm : h ^ 2 ≤ (m : ℝ) ^ 3) {D N w : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hloc : Sc.Local w)
    (hw : (w : ℝ) * h ^ 2 ≤ m) {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    (m : ℝ) ^ 6 * min (32 * c ^ 2 / 125)
        ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * (Cbox8 : ℝ) * h ^ 18)) ≤
      ((max D N : ℕ) : ℝ) :=
  cor6_chirp_local chirpBoxCount8_explicit m hm hh hhm Sc hloc hw hc hc1 hdet

/-- Explicit-feature schemes with monomial features of any degree. -/
theorem cor6_chirp_mono_uncond (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (hhm : 5 * h ^ 2 ≤ 4 * (m : ℝ) ^ 3) {D N : ℕ} (Sc : Scheme (Fin (m ^ 3)) D N) (hmono : Sc.Mono)
    {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hdet : (1 - η) * (m : ℝ) ^ 6 ≤ (detected (chirpMean m h) Sc c).card) :
    min ((m : ℝ) ^ 9 * (16 * c ^ 2 / (125 * h ^ 6)))
        ((m : ℝ) ^ 6 * ((1 - η) * c ^ 16 / (4 * 729 * 8 ^ 16 * (Cbox8 : ℝ) * h ^ 18))) ≤
      ((max D N : ℕ) : ℝ) :=
  cor6_chirp_mono chirpBoxCount8_explicit m hm hh hhm Sc hmono hc hc1 hdet

end GwExponent.Algebra
