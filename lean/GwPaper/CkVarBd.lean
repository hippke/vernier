-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkMeanBd
import GwPaper.CkBessel

/-!
# CkVarBd: upper bound for the conditional variance (U6 Lemma R'1 (v))

`ckSig2 s = 1 - |γ̃|² - Σ_a (Re β_a)² ≤ 1 - (Re γ̃)² - (Σ_a Re β_a u_a)² ≤ 1 - A² - B² ≤ τ⁴(K4/3 - 1/4)` for `s = τu`,
`0 ≤ τ ≤ 0.45`, where `A = 1 - τ²/2 ≥ 0`, `B = τ - τ³K4/6 ≥ 0` (`τ² ≤ 0.2025 < 6/K4`).

## Plan
* `ckSig2 = 1 - normSq γ̃ - Σ (re β)²` (`Complex.normSq_apply`, cancel the imaginary parts), `normSq ≥ re²`.
* Cauchy-Schwarz `(Σ re β_a u_a)² ≤ Σ (re β_a)² · Σ u_a² = Σ (re β_a)²` (`Finset.inner_mul_le_norm_mul_norm` /
  `Finset.sum_mul_sq_le_sq_mul_sq`).
* `ck_gm_re_ge`, `ck_beta_dir_ge` and `A, B ≥ 0` give `(re γ̃)² ≥ A²`, `(Σ…)² ≥ B²` (`pow_le_pow_left₀`); then
  `1 - A² - B² = τ⁴(K4/3 - 1/4) - τ⁶K4²/36 ≤ τ⁴(K4/3 - 1/4)` by `nlinarith`/`ring_nf` with `ckK4 = 169/20`.
Expected 60-120 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem ck_sig2_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 9 / 20) {u : Fin 3 → ℝ} (hu : ∑ a, u a ^ 2 = 1) :
    ckSig2 (τ • u) ≤ τ ^ 4 * ((ckK4 : ℝ) / 3 - 1 / 4) := by
  have hK : (ckK4 : ℝ) = 169 / 20 := by unfold ckK4; push_cast; norm_num
  have hA := ck_gm_re_ge hτ0 hu
  have hB := ck_beta_dir_ge hτ0 hu
  set G := (ckGm (τ • u)).re with hG
  set S := ∑ a, (ckBeta (τ • u) a).re * u a with hS
  have hCS : S ^ 2 ≤ ∑ a, (ckBeta (τ • u) a).re ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (ckBeta (τ • u) a).re) u
    rw [hu, mul_one] at this
    exact this
  have hsig : ckSig2 (τ • u) = 1 - Complex.normSq (ckGm (τ • u)) - ∑ a, (ckBeta (τ • u) a).re ^ 2 := by
    unfold ckSig2 ckResVar
    simp only [Complex.normSq_apply]
    have : ∀ a : Fin 3, (ckBeta (τ • u) a).re * (ckBeta (τ • u) a).re
        + (ckBeta (τ • u) a).im * (ckBeta (τ • u) a).im
        = (ckBeta (τ • u) a).re ^ 2 + (ckBeta (τ • u) a).im ^ 2 := fun a => by ring
    simp only [this, Finset.sum_add_distrib]
    ring
  have hnG : G ^ 2 ≤ Complex.normSq (ckGm (τ • u)) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (ckGm (τ • u)).im]
  set A := 1 - τ ^ 2 / 2 with hAd
  set B := τ - τ ^ 3 * (ckK4 : ℝ) / 6 with hBd
  have hA0 : 0 ≤ A := by rw [hAd]; nlinarith
  have hτ2 : τ ^ 2 ≤ 81 / 400 := by nlinarith
  have hB0 : 0 ≤ B := by
    rw [hBd, hK]
    have : τ ^ 3 * (169 / 20) / 6 = τ * (τ ^ 2 * (169 / 120)) := by ring
    rw [this]
    have h3 : τ ^ 2 * (169 / 120) ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hτ0 (sub_nonneg.2 h3)]
  have hGA : A ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hA0 hA 2
  have hSB : B ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have key : 1 - A ^ 2 - B ^ 2 = τ ^ 4 * ((ckK4 : ℝ) / 3 - 1 / 4) - τ ^ 6 * (ckK4 : ℝ) ^ 2 / 36 := by
    rw [hAd, hBd]; ring
  have hpos : 0 ≤ τ ^ 6 * (ckK4 : ℝ) ^ 2 / 36 := by positivity
  rw [hsig]
  linarith

end GwPaper.Cr
