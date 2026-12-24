-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmChebTest
import GwPaper.PmChebNum
import GwPaper.PmRho

/-!
# PmSqrtLaw: incoherent sums reach `D² ∝ T √N` (sufficiency half, all `N`)

Source: paper Sect. 3.1 ("doubling the summed segment count L/T raises D² by √2"), and "D² ∝ T N^(1/2)" behind
the twelfth root. Model: `N` segments of length `T`, each `2F ~ χ²₄(ν)` with `ν = ρ²(T)(1-m) = 0.24 g T (1-m)/D²`
(`PmRho.rho2_Tdata`); the incoherent sum is `χ²_{4N}(Nν)` = `sumSq a` under `gaussPi (4N)` with `Σ a_j² = Nν`.
* `incoherent_detects`: the threshold test `S ≥ 4N + √(8N/α)` has false alarm `≤ α`, and detects with probability `≥ β` every
  source with `D² ≤ 0.24 g T (1-m) √N/(2K)` (`K` as in `PmChebTest`). So a depth with `D² = const · T √N` is always reachable.
* `incoherent_detects_paper`: `α = 0.01`, `β = 0.9`, `K = 70`: `D² ≤ 0.24 g T (1-m) √N/140` suffices.
* `deflection`: the standardized mean shift of the sum is `(E_a S - E_0 S)/√Var_0 S = √N ν/√8`: at fixed deflection `ν ∝ 1/√N`.
NOT covered (report): the necessity half (no test on the sum reaches power `β` at level `α` once `D² ≫ T√N`) needs a CLT
or anti-concentration bound for `χ²_{4N}`; Chebyshev/Cantelli-type moment bounds are too weak at `α = 0.01`, `β = 0.9`.

Proof plan:
* `incoherent_detects`: first conjunct `PmChebTest.falseAlarm_le (4N)`. Second: `PmChebTest.power_ge (4N)` with
  `λ = N · 0.24 g T (1-m)/D² ≥ 2K√N = K√(4N)`: from `hdepth` (`X := 0.24 g T(1-m) > 0` because `D² > 0` and `K > 0`;
  `le_div_iff₀`, `div_le_div_iff₀`; `√(4N) = 2√N`: `Real.sqrt_mul`, `√4 = 2`; `N/√N = √N`: `Real.div_sqrt`), `PmRho.rho2_Tdata`.
* `incoherent_detects_paper`: `incoherent_detects` with `PmChebNum.cheb_paper_const`; `2 * 70 = 140`.
* `deflection`: `PmChiSum.integral_sumSq`, `PmChiSum.variance_sumSq` (with `a = 0`), `√(8N) = √8 √N`, `field_simp`, `Real.sq_sqrt`.

Helper lemmas: `private` or prefix `pmSqrt_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem incoherent_detects (N : ℕ) (hN : 1 ≤ N) (α β K : ℝ) (hα : 0 < α) (hK : √(2 / α) < K)
    (hKβ : (2 + 4 * K) / (K - √(2 / α)) ^ 2 ≤ 1 - β) (g T m D : ℝ) (hD : 0 < D)
    (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)))
    (hdepth : D ^ 2 ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / (2 * K)) :
    gaussPi (4 * N) {x | chebThr (4 * N) α ≤ sumSq 0 x} ≤ ENNReal.ofReal α ∧
      ENNReal.ofReal β ≤ gaussPi (4 * N) {x | chebThr (4 * N) α ≤ sumSq a x} := by
  have hK0 : 0 < K := lt_of_le_of_lt (Real.sqrt_nonneg _) hK
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hD2 : 0 < D ^ 2 := by positivity
  have h4 : √(((4 * N : ℕ)) : ℝ) = 2 * √(N : ℝ) := by
    rw [show ((4 * N : ℕ) : ℝ) = 2 ^ 2 * N by push_cast; ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hdep : D ^ 2 * (2 * K) ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * K)).mp hdepth
  have hX : 0 < 0.24 * g * T * (1 - m) := by
    have h1 : 0 < 0.24 * g * T * (1 - m) * √(N : ℝ) := lt_of_lt_of_le (mul_pos hD2 (by linarith)) hdep
    nlinarith [h1, hsN]
  have hpow : ∑ j, a j ^ 2 = N * (0.24 * g * T * (1 - m) / D ^ 2) := by
    rw [ha, rho2_Tdata]; ring
  have key : K * (2 * √(N : ℝ)) * D ^ 2 ≤ N * (0.24 * g * T * (1 - m)) := by
    have e : 0.24 * g * T * (1 - m) * √(N : ℝ) * √(N : ℝ) = N * (0.24 * g * T * (1 - m)) := by
      linear_combination (0.24 * g * T * (1 - m)) * hNN
    have h2 := mul_le_mul_of_nonneg_right hdep hsN.le
    nlinarith [h2, e]
  have hbound : K * √(((4 * N : ℕ)) : ℝ) ≤ ∑ j, a j ^ 2 := by
    rw [hpow, h4, ← mul_div_assoc, le_div_iff₀ hD2]
    exact key
  exact ⟨falseAlarm_le (4 * N) (by omega) α hα, power_ge (4 * N) (by omega) α β K hα hK hKβ a hbound⟩

theorem incoherent_detects_paper (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D)
    (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)))
    (hdepth : D ^ 2 ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / 140) :
    gaussPi (4 * N) {x | chebThr (4 * N) 0.01 ≤ sumSq 0 x} ≤ ENNReal.ofReal 0.01 ∧
      ENNReal.ofReal 0.9 ≤ gaussPi (4 * N) {x | chebThr (4 * N) 0.01 ≤ sumSq a x} := by
  have hdepth' : D ^ 2 ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / (2 * 70) := by
    norm_num at hdepth ⊢
    linarith [hdepth]
  exact incoherent_detects N hN 0.01 0.9 70 (by norm_num) cheb_paper_const.1 cheb_paper_const.2 g T m D hD a ha
    hdepth'

theorem deflection (N : ℕ) (hN : 1 ≤ N) (ν : ℝ) (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * ν) :
    ((∫ x, sumSq a x ∂(gaussPi (4 * N))) - ∫ x, sumSq 0 x ∂(gaussPi (4 * N))) /
        √(variance (sumSq 0) (gaussPi (4 * N))) = √(N : ℝ) * ν / √8 := by
  have h0 : ∑ j, (0 : Fin (4 * N) → ℝ) j ^ 2 = 0 := by simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN0
  have hNN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hI : (∫ x, sumSq a x ∂(gaussPi (4 * N))) - ∫ x, sumSq 0 x ∂(gaussPi (4 * N)) = N * ν := by
    rw [integral_sumSq, integral_sumSq, h0, ha]; ring
  have hV : variance (sumSq (0 : Fin (4 * N) → ℝ)) (gaussPi (4 * N)) = 8 * N := by
    rw [variance_sumSq, h0]; push_cast; ring
  rw [hI, hV, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  have h8 : √(8 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [div_eq_div_iff (mul_ne_zero h8 hsN.ne') h8]
  linear_combination (-(ν * √8)) * hNN

end GwPaper.Pm
