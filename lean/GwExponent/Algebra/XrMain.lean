-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrFootM
import GwExponent.Algebra.XrReachable
import GwExponent.Theorems

/-!
# Part Xr, headline theorems: true false-alarm probabilities for Gaussian quadratic forms

Source: `G1RC.md`, `G1CORNER.md`, `G1CLASS_S.md` (design and deviations:
the design report). Null law `γ d = N(0, I)` on `Sp d = ℝ^d`; test
`T = 1{xᵀAx - tr A ≥ η}` for an ARBITRARY real symmetric matrix `A` (any signs, rank, bandwidth); data `x + s` under
the signal `s`; `p = P₀(T)` the TRUE null false-alarm probability; `L = ln(1/p)`; `A⁺` the positive part of `A`.
No named hypotheses beyond those of the existing instance theorem `exponent_twelve_gw_footprint`.

1. `xr_main_true_rate` (per-test bound, every symmetric `A`): if `p > 0`, `0 < ε ≤ 1`,
   `8 √L · sᵀA⁺s ≤ ε² ‖A⁺‖_F` and `128 (L + ln(1/ε)) √L · sᵀ(A⁺)²s ≤ ε⁴ ‖(A⁺)²‖_F`, then
   `P_s(T) ≤ e^ε · 9216 e^{80√L} · p`.
2. `xr_main_footprint` (footprint mass, generic label family, pair-response moment of order `2k` as input):
   `μ{l : P_{s l}(T) > e^ε · 9216 e^{80√L} p} ≤ F [(8√L/ε²)^{2k} + (128 (L + ln(1/ε)) √L/ε⁴)^{2k}]`.
3. `xr_main_footprint_gw`: the GW chirp family (`gwSignal`, `k = 3`) with `F = 8 κmax⁶ C_T D^{-12}`
   (from `exponent_twelve_gw_footprint`).
4. `xr_main_nsd` (Anderson): negative semidefinite `A`: `P_s(T) ≤ p` for every `s`.
5. `xr_main_margin` (Lemma M): `P₀(η - u ≤ score) ≤ exp(u/(2λ) + √(u/λ)) P₀(η ≤ score)` for any eigenvalue `λ > 0`.
6. `xr_main_reverse_chernoff` (eigenbasis): `P₀(Λ'(t) ≤ Y) ≥ e^{-I(t) - 40tσ_t}/9216` for every spectrum and `2taᵢ < 1`.
7. `xr_main_proxy` (interface "proxy ≤ C p"): the optimal-tilt Chernoff proxy `e^{-I(t)}` of the threshold `Λ'(t)`
   (tilt cap `4taᵢ ≤ 1`) is at most `9216 e^{80√L} · p`.

Proof plan. 1, 4, 5: `xr_true_rate_matrix`, `xr_nsd_matrix`, `xr_margin_matrix`. 2: `xr_footprint_matrix`.
6: `xr_reverse_chernoff`. 7: `xr_proxy_le`. 3: `xr_footprint_matrix` with `k = 3` (`2 * 3 = 6`) and
`hmom g := exponent_twelve_gw_footprint U hU t hB hD hκ hκm hCT μ htransfer g`; measurability of
`gwSignal U t B D κ` (`xr_gwSignal_measurable`): `U` is a linear map between finite-dimensional spaces
(`LinearMap.continuous_of_finiteDimensional`), composed with a continuous function of `λ`
(`continuous_pi`, `Complex.continuous_exp`, `Complex.continuous_ofReal`, `dot3`/`cubicp` polynomial: `fun_prop`).
-/

open MeasureTheory

namespace GwExponent.Algebra

theorem xr_main_true_rate {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ)
    (s : Sp d) {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1) (hp : 0 < xrNullTailM A η)
    (hG1 : 8 * Real.sqrt (Real.log (1 / xrNullTailM A η)) * qf (xrPosMat A hA) s ≤
      eps ^ 2 * Real.sqrt (frob2 (xrPosMat A hA)))
    (hG2 : 128 * (Real.log (1 / xrNullTailM A η) + Real.log (1 / eps)) *
        Real.sqrt (Real.log (1 / xrNullTailM A η)) * qf (xrPosSqMat A hA) s ≤
      eps ^ 4 * Real.sqrt (frob2 (xrPosSqMat A hA))) :
    xrSigTailM A η s ≤
      Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η := by
  exact xr_true_rate_matrix A hA η s he0 he1 hp hG1 hG2

theorem xr_main_footprint {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ)
    {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1) (hp : 0 < xrNullTailM A η) (k : ℕ) (F : ℝ)
    {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (s : Λ → Sp d) (hs : Measurable s)
    (hmom : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ (2 * k)) ∂μ ≤ ENNReal.ofReal F) :
    μ {l | Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η <
        xrSigTailM A η (s l)} ≤
      ENNReal.ofReal (F * ((8 * Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 2) ^ (2 * k) +
        (128 * (Real.log (1 / xrNullTailM A η) + Real.log (1 / eps)) *
          Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 4) ^ (2 * k))) := by
  exact xr_footprint_matrix A hA η he0 he1 hp k F μ s hs hmom

/-- The GW chirp family is measurable: `U` is continuous (finite-dimensional domain), and the
sampled chirp `λ ↦ (c e^{2πi λ·p(tⱼ)})ⱼ` is continuous (`continuous_pi`, polynomial phases). -/
theorem xr_gwSignal_measurable {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (t : Fin n → ℝ)
    (B D κ : ℝ) : Measurable (gwSignal U t B D κ) := by
  have hU : Continuous U := LinearMap.continuous_of_finiteDimensional U
  have hc : Continuous (fun lam : ℝ × ℝ × ℝ => fun j : Fin n =>
      ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))) := by
    apply continuous_pi
    intro j
    simp only [dot3, cubicp]
    fun_prop
  exact (hU.comp hc).measurable

theorem xr_main_footprint_gw {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ κmax CT : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hκm : κ ≤ κmax) (hCT : 0 ≤ CT) (μ : Measure (ℝ × ℝ × ℝ))
    (htransfer : ∀ Kc : Matrix (Fin n) (Fin n) ℂ,
      ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
        ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) (η : ℝ) {eps : ℝ} (he0 : 0 < eps)
    (he1 : eps ≤ 1) (hp : 0 < xrNullTailM A η) :
    μ {lam | Real.exp eps * xrDtrue (Real.log (1 / xrNullTailM A η)) * xrNullTailM A η <
        xrSigTailM A η (gwSignal U t B D κ lam)} ≤
      ENNReal.ofReal (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ) *
        ((8 * Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 2) ^ 6 +
          (128 * (Real.log (1 / xrNullTailM A η) + Real.log (1 / eps)) *
            Real.sqrt (Real.log (1 / xrNullTailM A η)) / eps ^ 4) ^ 6)) := by
  have h := xr_footprint_matrix A hA η he0 he1 hp 3 (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) μ
    (gwSignal U t B D κ) (xr_gwSignal_measurable U t B D κ)
    (fun g => exponent_twelve_gw_footprint U hU t hB hD hκ hκm hCT μ htransfer g)
  refine h.trans (le_of_eq ?_)
  norm_num

theorem xr_main_nsd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (hneg : ∀ i, hA.eigenvalues i ≤ 0) (η : ℝ) (s : Sp d) :
    xrSigTailM A η s ≤ xrNullTailM A η := by
  exact xr_nsd_matrix A hA hneg η s

theorem xr_main_margin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) {k : Fin d}
    (hk : 0 < hA.eigenvalues k) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    xrNullTailM A (η - u) ≤
      Real.exp (u / (2 * hA.eigenvalues k) + Real.sqrt (u / hA.eigenvalues k)) * xrNullTailM A η := by
  exact xr_margin_matrix A hA hk hu η

theorem xr_main_reverse_chernoff {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ i, 2 * t * a i < 1) :
    Real.exp (-xrRate a t - 40 * t * Real.sqrt (xrSig2 a t)) / 9216 ≤ xrP0 a (xrCgfD a t) := by
  exact xr_reverse_chernoff a ha ht0 ht

theorem xr_main_proxy {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ i, 4 * t * a i ≤ 1) (hp : 0 < xrP0 a (xrCgfD a t)) :
    Real.exp (-xrRate a t) ≤
      xrDtrue (Real.log (1 / xrP0 a (xrCgfD a t))) * xrP0 a (xrCgfD a t) := by
  exact xr_proxy_le a ha ht0 ht hp

end GwExponent.Algebra
