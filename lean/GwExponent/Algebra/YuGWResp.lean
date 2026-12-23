-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuBank
import GwExponent.Algebra.YuPairResp

/-!
# Part Yu, package `YuGWResp`: response of a matched-filter gate to a GW signal

Source: THEOREM.md sect. 8 (matched filter of a template), model sect. 1 (`gwSignal`).
For the template parameter `λg` and the source parameter `λ`, with `c = √κ/(D√B)` and `zⱼ = c e^{2πi λ·p(tⱼ)}`:
`ν = (⟪Ue, Uz⟫² + ⟪U(ie), Uz⟫²)/√2 = |∑ⱼ conj eⱼ zⱼ|²/√2 = κ/(√2 n D² B) · |∑ⱼ e^{2πi (λ-λg)·p(tⱼ)}|²`.

Statements.
* `yu_dot3_sub`: `dot3 (a - b) c = dot3 a c - dot3 b c`.
* `yu_gw_response`: the identity above.

Proof plan.
* `yu_dot3_sub`: `unfold dot3`, `Prod.fst_sub`, `Prod.snd_sub`, `ring`.
* `yu_gw_response`: `unfold response`; the matrix of `yuGate` is `yuPairMat (U e) (U (i e))` (`rfl`); `yu_pairMat_qf`;
  `gwSignal U t B D κ lam = U z` (`rfl`); `yu_U_inner hU` twice. Put `W = ∑ⱼ conj eⱼ * zⱼ`. Then
  `∑ⱼ Re(conj (i eⱼ) zⱼ) = Im W` (`map_mul`, `Complex.conj_I`, `neg_mul`, `Complex.neg_re`, `Complex.mul_re`,
  `Complex.I_re`, `Complex.I_im`; `Complex.re_sum`, `Complex.im_sum`), and `(Re W)² + (Im W)² = ‖W‖²`
  (`Complex.sq_norm`, `Complex.normSq_apply`, `sq`).
  Termwise `conj eⱼ * zⱼ = ((√n)⁻¹ c : ℝ) * e^{2πi (λ-λg)·p(tⱼ)}`: `map_mul`, `Complex.conj_ofReal`,
  `← Complex.exp_conj`, `map_mul`/`map_ofNat`, `Complex.conj_I`, `Complex.conj_ofReal`, `← Complex.exp_add`,
  `yu_dot3_sub`, `push_cast`, `ring_nf` in the exponent (`congr 1`). So `W = ((√n)⁻¹ c) · Σ` (`Finset.mul_sum`) and
  `‖W‖² = (c²/n) ‖Σ‖²` (`norm_mul`, `Complex.norm_real`, `Real.norm_eq_abs`, `sq_abs`, `mul_pow`, `inv_pow`,
  `Real.sq_sqrt` for `n`, `κ`, `B`). Finally `c²/n /√2 = κ/(√2 n D² B)`: `div_pow`, `mul_pow`, `field_simp`, `ring`.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace GwExponent.Algebra

open GwExponent

variable {n d : ℕ}

theorem yu_dot3_sub (a b c : ℝ × ℝ × ℝ) : dot3 (a - b) c = dot3 a c - dot3 b c := by
  unfold dot3
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- Termwise: `conj eⱼ * zⱼ = k * exp(2πi (λ-λg)·p(tⱼ))` with `k = (√n)⁻¹ c`. -/
private lemma yu_conj_mul (c : ℝ) (n' : ℝ) (lamg lam : ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    conj ((((Real.sqrt n')⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (dot3 lamg x : ℂ))) *
      ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam x : ℂ))) =
    (((Real.sqrt n')⁻¹ * c : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) x : ℂ)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have h1 : conj (2 * (Real.pi : ℂ) * Complex.I * (dot3 lamg x : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (dot3 lamg x : ℂ)) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [h1, yu_dot3_sub]
  push_cast
  have : (2 * (Real.pi : ℂ) * Complex.I * ((dot3 lam x : ℂ) - (dot3 lamg x : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * (dot3 lam x : ℂ) +
        -(2 * (Real.pi : ℂ) * Complex.I * (dot3 lamg x : ℂ)) := by ring
  rw [this, Complex.exp_add]
  ring

theorem yu_gw_response (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) {B D κ : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ : 0 ≤ κ)
    (lamg lam : ℝ × ℝ × ℝ) (b : ℝ) (hb : 0 ≤ b) :
    response (yuGate U hU hn t lamg b hb) (gwSignal U t B D κ lam) =
      κ / (Real.sqrt 2 * n * D ^ 2 * B) *
        ‖∑ j, Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ))‖ ^ 2 := by
  set c : ℝ := Real.sqrt κ / (D * Real.sqrt B) with hc
  set k : ℝ := (Real.sqrt n)⁻¹ * c with hk
  set S : ℂ := ∑ j, Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ))
    with hS
  have hqf : response (yuGate U hU hn t lamg b hb) (gwSignal U t B D κ lam) =
      (inner ℝ (U (yuTemplate t lamg)) (gwSignal U t B D κ lam) ^ 2 +
        inner ℝ (U (fun j => Complex.I * yuTemplate t lamg j)) (gwSignal U t B D κ lam) ^ 2) /
        Real.sqrt 2 := by
    unfold response
    exact yu_pairMat_qf _ _ _
  have hterm : ∀ j, conj (yuTemplate t lamg j) *
      ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))) =
      (k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ)) :=
    fun j => yu_conj_mul c n lamg lam (cubicp (t j))
  have h1 : inner ℝ (U (yuTemplate t lamg)) (gwSignal U t B D κ lam) = k * S.re := by
    unfold gwSignal
    rw [yu_U_inner U hU]
    have : ∀ j, (conj (yuTemplate t lamg j) *
        ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ)))).re =
        k * (Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ))).re := by
      intro j
      rw [hterm j, Complex.re_ofReal_mul]
    rw [hS, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => this j
  have h2 : inner ℝ (U (fun j => Complex.I * yuTemplate t lamg j)) (gwSignal U t B D κ lam) =
      k * S.im := by
    unfold gwSignal
    rw [yu_U_inner U hU]
    have : ∀ j, (conj (Complex.I * yuTemplate t lamg j) *
        ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ)))).re =
        k * (Complex.exp (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ))).im := by
      intro j
      have e : conj (Complex.I * yuTemplate t lamg j) *
          ((c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (dot3 lam (cubicp (t j)) : ℂ))) =
          -Complex.I * ((k : ℂ) * Complex.exp
            (2 * Real.pi * Complex.I * (dot3 (lam - lamg) (cubicp (t j)) : ℂ))) := by
        rw [← hterm j, map_mul, Complex.conj_I]
        ring
      rw [e]
      simp [Complex.mul_re, Complex.mul_im]
    rw [hS, Complex.im_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => this j
  rw [hqf, h1, h2]
  have hnorm : ‖S‖ ^ 2 = S.re ^ 2 + S.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk2 : k ^ 2 = κ / (n * D ^ 2 * B) := by
    rw [hk, hc, mul_pow, inv_pow, div_pow, mul_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt hκ,
      Real.sq_sqrt hB.le]
    field_simp
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  calc (((k * S.re) ^ 2 + (k * S.im) ^ 2) / Real.sqrt 2)
      = k ^ 2 * (S.re ^ 2 + S.im ^ 2) / Real.sqrt 2 := by ring
    _ = κ / (Real.sqrt 2 * n * D ^ 2 * B) * ‖S‖ ^ 2 := by
      rw [hnorm, hk2]
      field_simp

end GwExponent.Algebra
