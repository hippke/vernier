-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenDefs
import GwExponent.Algebra.LevCS
import GwExponent.Algebra.LevMarkov
import GwExponent.Algebra.Walsh

/-!
# A spread sum needs a heavy exceptional set (package `TenSpreadMass`)

Let `p = ∑_{t ∈ T} Φ_t` (pointwise), `p` `(c, K)`-spread with `c > 0` and `Var₀ p > 0`, and
`∑_t sd₀(Φ_t) ≤ N0 · sd₀(p)` with `N0 > 0` (root cancellation constant; `N0 ≥ 1` follows, not needed).
If off a label set `E` every piece is weak, `u_{Φ_t}(θ)² ≤ (c/(4 N0))² Var₀ Φ_t` for `θ ∉ E`, then
  `9/(16 K) ≤ mass(E)`.
(DETQ Thm S, first half; the notes conclude `P(E) ≥ 1/(4K)`, the same argument gives `9/(16K)`.)
Source: DETQ.md sect. 1, Thm S, proof. Checked numerically (`check_thmS`, 20000 random finite response models,
worst margin `+0.196`).

Proof plan. Let `σ = √(Var₀ p) > 0`, `Δ = gap μ p ≥ c σ > 0` (`hsp.1`, `mul_pos`), `u = shift μ p`.
* `u θ = ∑_t shift μ (Φ_t) θ` (`shift` is linear: `p = ∑ Φ_t` pointwise, `funext`, expand `mlExt` as sums,
  `Finset.sum_comm`, cf. `lev_mlExt_lin` with a `Finset` index, or induction on `T`).
* Off `E`: `|u θ| ≤ ∑_t |shift Φ_t θ| ≤ ∑_t (c/(4N0)) sd₀(Φ_t) ≤ (c/(4N0)) N0 σ = cσ/4 ≤ Δ/4`
  (`Finset.abs_sum_le_sum_abs`, `Real.sqrt_le_sqrt`/`abs_le_of_sq_le…`: from `x² ≤ a² b` with `a, b ≥ 0` get
  `|x| ≤ a √b` via `Real.sqrt_le_sqrt` and `Real.sqrt_sq_eq_abs`, `Real.sqrt_mul_self`).
* `Δ = eθ u ≤ eθ |u| = onE E |u| + offE E |u|` (`lev_eθ_le_eθ_abs`, `lev_eθ_split`);
  `onE E |u| ≤ √(mass E) √(eθ u²) ≤ √(mass E) √K Δ` (`lev_onE_abs_le`, `hsp.2`, `Real.sqrt_le_sqrt`,
  `Real.sqrt_mul_self` for `√(Δ²) = Δ`); `offE E |u| ≤ Δ/4` (`lev_offE_abs_le_const` with `M = (Δ/4)²`).
* So `3Δ/4 ≤ √(K · mass E) Δ`, divide by `Δ > 0`, square (`Real.sq_sqrt`, `K ≥ 1 > 0` by `lev_spread_K_ge_one`):
  `9/16 ≤ K · mass E`; `div_le_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {π : Type*}

/-- The multilinear extension is additive in the function: `F_{∑ Φ_t}(y) = ∑ F_{Φ_t}(y)`. -/
private lemma tsm_mlExt_sum (T : Finset π) (Φ : π → (ι → Bool) → ℝ) (p : (ι → Bool) → ℝ)
    (hp : ∀ x, p x = ∑ t ∈ T, Φ t x) (y : ι → ℝ) :
    mlExt p y = ∑ t ∈ T, mlExt (Φ t) y := by
  unfold mlExt GwExponent.Streaming.expect
  simp only [hp, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype Θ] [DecidableEq Θ] in
/-- The response is additive over a finite sum of functions: `shift μ (∑ Φ_t) θ = ∑ shift μ Φ_t θ`. -/
private lemma tsm_shift_sum (μ : Θ → ι → ℝ) (T : Finset π) (Φ : π → (ι → Bool) → ℝ)
    (p : (ι → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x) (θ : Θ) :
    shift μ p θ = ∑ t ∈ T, shift μ (Φ t) θ := by
  unfold shift
  rw [tsm_mlExt_sum T Φ p hp (μ θ), tsm_mlExt_sum T Φ p hp 0, Finset.sum_sub_distrib]

theorem ten_spread_mass (μ : Θ → ι → ℝ) (T : Finset π) (Φ : π → (ι → Bool) → ℝ) (p : (ι → Bool) → ℝ)
    (hp : ∀ x, p x = ∑ t ∈ T, Φ t x) {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread μ p c K) (E : Finset Θ)
    (hoff : ∀ θ, θ ∉ E → ∀ t ∈ T, shift μ (Φ t) θ ^ 2 ≤ (c / (4 * N0)) ^ 2 * nullVar (Φ t)) :
    9 / (16 * K) ≤ lmass E := by
  obtain ⟨hgap, hsq⟩ := hsp
  have hN0' : N0 ≠ 0 := hN0.ne'
  have hσpos : 0 < Real.sqrt (nullVar p) := Real.sqrt_pos.mpr hσ
  have hΔpos : 0 < gap μ p := lt_of_lt_of_le (mul_pos hc hσpos) hgap
  -- off E the response is at most `c σ / 4 ≤ Δ / 4`
  have hoffbd : ∀ θ, θ ∉ E → |shift μ p θ| ≤ gap μ p / 4 := by
    intro θ hθ
    have h1 : ∑ t ∈ T, |shift μ (Φ t) θ| ≤ ∑ t ∈ T, (c / (4 * N0)) * Real.sqrt (nullVar (Φ t)) := by
      apply Finset.sum_le_sum
      intro t ht
      have hsqrt : Real.sqrt (nullVar (Φ t)) ^ 2 = nullVar (Φ t) := Real.sq_sqrt (nullVar_nonneg _)
      have ha : 0 ≤ c / (4 * N0) := by positivity
      refine abs_le_of_sq_le_sq ?_ (mul_nonneg ha (Real.sqrt_nonneg _))
      rw [mul_pow, hsqrt]
      exact hoff θ hθ t ht
    have h2 : ∑ t ∈ T, (c / (4 * N0)) * Real.sqrt (nullVar (Φ t))
        = (c / (4 * N0)) * ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) := by
      rw [Finset.mul_sum]
    have h3 : (c / (4 * N0)) * ∑ t ∈ T, Real.sqrt (nullVar (Φ t))
        ≤ (c / (4 * N0)) * (N0 * Real.sqrt (nullVar p)) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    have h4 : (c / (4 * N0)) * (N0 * Real.sqrt (nullVar p)) = c * Real.sqrt (nullVar p) / 4 := by
      field_simp
    have h5 : |∑ t ∈ T, shift μ (Φ t) θ| ≤ ∑ t ∈ T, |shift μ (Φ t) θ| :=
      Finset.abs_sum_le_sum_abs _ _
    rw [tsm_shift_sum μ T Φ p hp θ]
    linarith
  -- Cauchy-Schwarz and Jensen data: `K ≥ 1`
  have hK1 : 1 ≤ K := lev_spread_K_ge_one (u := shift μ p) (σ := Real.sqrt (nullVar p)) hc hσpos hgap hsq
  have hK0 : 0 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  -- decomposition `Δ = eθ u ≤ onE |u| + offE |u|`
  have hΔ_le : gap μ p ≤ onE E (fun θ => |shift μ p θ|) + offE E (fun θ => |shift μ p θ|) := by
    rw [← lev_eθ_split]
    exact lev_eθ_le_eθ_abs (shift μ p)
  -- on E: Cauchy-Schwarz, then the spread bound `E u² ≤ K Δ²`
  have hon := lev_onE_abs_le E (shift μ p)
  have hsqrtK : Real.sqrt (eθ fun θ => shift μ p θ ^ 2) ≤ Real.sqrt K * gap μ p := by
    calc Real.sqrt (eθ fun θ => shift μ p θ ^ 2) ≤ Real.sqrt (K * gap μ p ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt K * gap μ p := by rw [Real.sqrt_mul hK0, Real.sqrt_sq hΔpos.le]
  have hC := mul_le_mul_of_nonneg_left hsqrtK (Real.sqrt_nonneg (lmass E))
  -- off E: every response is at most `Δ / 4`
  have hoff' := lev_offE_abs_le_const E (u := shift μ p) (M := (gap μ p / 4) ^ 2) (by positivity) (by
    intro θ hθ
    have h := hoffbd θ hθ
    have h0 := abs_nonneg (shift μ p θ)
    nlinarith [sq_abs (shift μ p θ)])
  rw [Real.sqrt_sq (by linarith)] at hoff'
  -- `3Δ/4 ≤ √(mass E) √K Δ`
  have hs : 3 / 4 ≤ Real.sqrt (lmass E) * Real.sqrt K := by
    refine le_of_mul_le_mul_right ?_ hΔpos
    nlinarith [hΔ_le, hon, hC, hoff']
  have hmK : (Real.sqrt (lmass E) * Real.sqrt K) * (Real.sqrt (lmass E) * Real.sqrt K)
      = lmass E * K := by
    calc (Real.sqrt (lmass E) * Real.sqrt K) * (Real.sqrt (lmass E) * Real.sqrt K)
        = (Real.sqrt (lmass E) * Real.sqrt (lmass E)) * (Real.sqrt K * Real.sqrt K) := by ring
      _ = lmass E * K := by
        rw [Real.mul_self_sqrt (lev_lmass_nonneg E), Real.mul_self_sqrt hK0]
  have hsq2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3 / 4) hs
  rw [hmK] at hsq2
  rw [div_le_iff₀ (mul_pos (by norm_num) hKpos)]
  nlinarith [hsq2]

end GwExponent.Algebra
