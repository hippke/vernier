-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgNonbal
import GwExponent.Algebra.YgBal4
import GwExponent.Algebra.YgPair

/-!
# Yg assembly (proved by the designer, no sorry): the sampled estimate for every order `k ≤ 5` and every sign pattern (proof of `yg_disc_all`)

Statement `yg_disc_all_pkg` (byte-identical to `yg_disc_all` in `YgMain.lean`):
`∀ L ≥ 1, ∃ C ≥ 0, ∃ a, ∀ k ∈ [1, 5], ∀ ε, n, t, T, B` with `yeRegime L T B t`, `∀ A`:
`∫_{[-L,L]³} |yeDisc ε t A|^{12/k} ≤ C (1 + log T)^a B⁶ ‖A‖_F^{12/k}`.
Source:, plan item 3; EXTENSION.md (1) + sect. D. Proved (case bookkeeping), the plan below is the proof.

Proof.
`
obtain ⟨C₁, hC₁, a₁, h₁⟩ := yg_disc_nonbal L hL     -- k ∈ [3,5], net ≠ 0
obtain ⟨C₂, hC₂, a₂, h₂⟩ := yg_disc_bal4 L hL       -- k = 4, net = 0
obtain ⟨C₃, hC₃, h₃⟩ := yg_disc_pair L hL           -- k = 2, net = 0, a = 0
refine ⟨C₁ + C₂ + C₃, by positivity, max a₁ a₂, fun k hk1 hk5 ε => ?_⟩
suffices H : ygDiscEst k ε L (C₁ + C₂ + C₃) (max a₁ a₂) from H     -- definitional
`
Every case closes with `yg_disc_mono _ hC (by linarith) (by omega/le_max_left/right/Nat.zero_le)`; `interval_cases k`:
* `k = 1`: `yg_disc_double le_rfl ε` applied to `h₃ (Fin.append ε (ygNeg ε)) (yg_net_double ε)` (after mono);
  `Fin (1 + 1)` and `Fin 2` agree definitionally (if `exact` fails, `show ygDiscEst 2 _ _ _ _` or `simpa using`).
* `k = 2`: `by_cases hn : yeNet ε = 0`; yes: `h₃ ε hn`; no: `yg_disc_double (by norm_num) ε (h₂ (Fin.append ε (ygNeg ε))
  (yg_net_double ε))` (`Fin (2 + 2) = Fin 4` definitionally).
* `k = 3`, `k = 5`: `h₁ k … ε (yg_net_odd (by decide) ε)`.
* `k = 4`: `by_cases hn : yeNet ε = 0`; yes: `h₂ ε hn`; no: `h₁ 4 … ε hn`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Package version of `yg_disc_all` (identical statement). -/
theorem yg_disc_all_pkg (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (k : ℕ), 1 ≤ k → k ≤ 5 → ∀ (ε : Fin k → Bool) (n : ℕ) (t : Fin n → ℝ)
      (T B : ℝ), yeRegime L T B t → ∀ A : (Fin k → Fin n) → ℂ,
        ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a * B ^ 6) * ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) := by
  obtain ⟨C₁, hC₁, a₁, h₁⟩ := yg_disc_nonbal L hL
  obtain ⟨C₂, hC₂, a₂, h₂⟩ := yg_disc_bal4 L hL
  obtain ⟨C₃, hC₃, h₃⟩ := yg_disc_pair L hL
  refine ⟨C₁ + C₂ + C₃, by positivity, max a₁ a₂, fun k hk1 hk5 ε => ?_⟩
  suffices H : ygDiscEst k ε L (C₁ + C₂ + C₃) (max a₁ a₂) from H
  have m1 : ∀ {k} {ε : Fin k → Bool}, ygDiscEst k ε L C₁ a₁ → ygDiscEst k ε L (C₁ + C₂ + C₃) (max a₁ a₂) :=
    fun h => yg_disc_mono h hC₁ (by linarith) (le_max_left _ _)
  have m2 : ∀ {k} {ε : Fin k → Bool}, ygDiscEst k ε L C₂ a₂ → ygDiscEst k ε L (C₁ + C₂ + C₃) (max a₁ a₂) :=
    fun h => yg_disc_mono h hC₂ (by linarith) (le_max_right _ _)
  have m3 : ∀ {k} {ε : Fin k → Bool}, ygDiscEst k ε L C₃ 0 → ygDiscEst k ε L (C₁ + C₂ + C₃) (max a₁ a₂) :=
    fun h => yg_disc_mono h hC₃ (by linarith) (Nat.zero_le _)
  interval_cases k
  · exact yg_disc_double le_rfl ε (m3 (h₃ (Fin.append ε (ygNeg ε)) (yg_net_double ε)))
  · by_cases hn : yeNet ε = 0
    · exact m3 (h₃ ε hn)
    · exact yg_disc_double (by norm_num) ε (m2 (h₂ (Fin.append ε (ygNeg ε)) (yg_net_double ε)))
  · exact m1 (h₁ 3 le_rfl (by norm_num) ε (yg_net_odd (by decide) ε))
  · by_cases hn : yeNet ε = 0
    · exact m2 (h₂ ε hn)
    · exact m1 (h₁ 4 (by norm_num) (by norm_num) ε hn)
  · exact m1 (h₁ 5 (by norm_num) le_rfl ε (yg_net_odd (by decide) ε))

end GwExponent.Algebra
