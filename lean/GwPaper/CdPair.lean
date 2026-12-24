-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CdPair: pair integral over a set is at most `vol(K) · ∫ f` (package; port of `GwU5.pair_lintegral_le`)

Source: `GwU5.Overlap` (an earlier formalisation, not in this repository; proved there, Mathlib
31ce06e; copy the proof, adapt lemma names if Mathlib renamed them):
`setLIntegral_le_lintegral`, `lintegral_sub_right_eq_self` (translation invariance of Lebesgue measure on
`Fin n → ℝ`), `setLIntegral_const`.
-/

open MeasureTheory

namespace GwPaper.Cr

theorem cd_pair_lintegral_le {n : ℕ} (K : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ENNReal) :
    ∫⁻ θ in K, ∫⁻ θ' in K, f (θ' - θ) ≤ MeasureTheory.volume K * ∫⁻ x, f x := by
  calc ∫⁻ θ in K, ∫⁻ θ' in K, f (θ' - θ)
      ≤ ∫⁻ θ in K, ∫⁻ θ', f (θ' - θ) := by
        apply lintegral_mono
        intro θ
        exact setLIntegral_le_lintegral K _
    _ = ∫⁻ _θ in K, ∫⁻ x, f x := by
        congr 1
        ext θ
        exact lintegral_sub_right_eq_self f θ
    _ = MeasureTheory.volume K * ∫⁻ x, f x := by
        rw [setLIntegral_const, mul_comm]

end GwPaper.Cr
