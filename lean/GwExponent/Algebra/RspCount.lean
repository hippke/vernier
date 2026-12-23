-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspCell
import GwExponent.Algebra.TenSpreadMass

/-!
# Thm E (c): sums of form pieces (package `RspCount`)

Source: `RESPFORM.md` sect. 2.3, Thm E (c) (and sect. 0 item 5 / sect. 5).
Pieces `t ∈ T`; piece `t` is a form piece in `r t ≤ R` orthonormal forms `e t` (forms of different pieces arbitrary).
`p = ∑_t Φ t` is `(c, K)`-spread, `c > 0`, `Var₀ p > 0`, `∑_t sd₀(Φ t) ≤ N0 sd₀(p)`, `N0 > 0`, `FrameBound μ 8 K8`, `K8 ≥ 0`:
  `9/(16K) · log(1 + (c/(4 N0))²)⁸ ≤ |T| · R⁸ · K8`,
i.e. `q ≥ 9 N log(1 + c²/(16 N0²))⁸ / (16 K C_0 h¹⁶ R⁸)` for `K8 = C_0 h¹⁶/N`.
Deviation: no junk term `J` (the notes allow `E_θ |u_J| ≤ cσ/8` and get `25/64` for our `9/16`); the reused
`ten_spread_mass` (TenSpreadMass) has no junk slot. Same shape as `tensor_sum_lower` (TenThmS).

Proof plan. `τ = c/(4 N0) > 0`, `L = log(1 + τ²) > 0`.
`E = T.biUnion (fun t => univ.filter (fun θ => τ² * nullVar (Φ t) < shift μ (Φ t) θ ^ 2))`.
1. `hoff`: for `θ ∉ E`, `t ∈ T`: `θ ∉` the filter (`Finset.mem_biUnion`), so `shift² ≤ τ² Var` (`not_lt`).
2. `ten_spread_mass μ T Φ p hp hc hN0 hσ hroot hsp E hoff : 9/(16K) ≤ lmass E`.
3. `lev_lmass_biUnion_le` and `rsp_cell_mass μ (he t ht) (hΦ t ht) hF hτ` per piece; `(r t)^8 K8 ≤ R^8 K8`
   (`pow_le_pow_left₀`, `Nat.cast_le`, `hK8`); `Finset.sum_le_card_nsmul`. So `9/(16K) ≤ |T| R⁸ K8 / L⁸`.
4. Multiply by `L⁸ > 0` (`le_div_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {π : Type*} [DecidableEq π]

theorem rsp_count (μ : Θ → ι → ℝ) {K8 : ℝ} (hF : FrameBound μ 8 K8) (hK8 : 0 ≤ K8) {R : ℕ}
    (T : Finset π) (r : π → ℕ) (hr : ∀ t ∈ T, r t ≤ R) (e : (t : π) → Fin (r t) → ι → ℝ)
    (he : ∀ t ∈ T, RspOrtho (e t)) (Φ : π → (ι → Bool) → ℝ) (hΦ : ∀ t ∈ T, RspFormPiece (e t) (Φ t))
    (p : (ι → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread μ p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤ (T.card : ℝ) * (R : ℝ) ^ 8 * K8 := by
  -- `τ = c / (4 N0) > 0` and `L = log (1 + τ²) > 0`, `L ^ 8 > 0`
  have hτ : 0 < c / (4 * N0) := by positivity
  have hτ2 : 0 < (c / (4 * N0)) ^ 2 := by positivity
  have hL : 0 < Real.log (1 + (c / (4 * N0)) ^ 2) := Real.log_pos (by linarith)
  have hL8 : 0 < Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 := pow_pos hL 8
  -- the exceptional set: labels where some piece is not weak
  let E : Finset Θ := T.biUnion (fun t => univ.filter
    (fun θ => (c / (4 * N0)) ^ 2 * nullVar (Φ t) < shift μ (Φ t) θ ^ 2))
  -- off `E` every piece is weak
  have hoff : ∀ θ, θ ∉ E → ∀ t ∈ T,
      shift μ (Φ t) θ ^ 2 ≤ (c / (4 * N0)) ^ 2 * nullVar (Φ t) := by
    intro θ hθ t ht
    by_contra hcon
    apply hθ
    refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hcon⟩
  -- spread mass of `E` is large
  have h1 : 9 / (16 * K) ≤ lmass E := ten_spread_mass μ T Φ p hp hc hN0 hσ hroot hsp E hoff
  -- union bound over the pieces
  have h2 : lmass E ≤ ∑ t ∈ T, lmass (univ.filter
      (fun θ => (c / (4 * N0)) ^ 2 * nullVar (Φ t) < shift μ (Φ t) θ ^ 2)) :=
    lev_lmass_biUnion_le T _
  -- each piece: its cell has mass at most `r t ^ 8 K8 / L ^ 8 ≤ R ^ 8 K8 / L ^ 8`
  have h3 : ∀ t ∈ T, lmass (univ.filter
      (fun θ => (c / (4 * N0)) ^ 2 * nullVar (Φ t) < shift μ (Φ t) θ ^ 2))
      ≤ (R : ℝ) ^ 8 * K8 / Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 := by
    intro t ht
    have hle : (r t : ℝ) ^ 8 ≤ (R : ℝ) ^ 8 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hr t ht)) 8
    calc _ ≤ (r t : ℝ) ^ 8 * K8 / Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 :=
          rsp_cell_mass μ (he t ht) (hΦ t ht) hF hτ
      _ ≤ (R : ℝ) ^ 8 * K8 / Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hK8) hL8.le
  -- sum over the pieces
  have h4 : ∑ t ∈ T, lmass (univ.filter
      (fun θ => (c / (4 * N0)) ^ 2 * nullVar (Φ t) < shift μ (Φ t) θ ^ 2))
      ≤ (T.card : ℝ) * ((R : ℝ) ^ 8 * K8 / Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8) := by
    have := Finset.sum_le_card_nsmul T _ _ h3
    simpa [nsmul_eq_mul] using this
  -- clear the denominator `L ^ 8`
  have h5 : 9 / (16 * K) ≤ (T.card : ℝ) * ((R : ℝ) ^ 8 * K8) /
      Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 := by
    rw [mul_div_assoc]
    exact h1.trans (h2.trans h4)
  rw [le_div_iff₀ hL8] at h5
  rw [← mul_assoc] at h5
  exact h5

end GwExponent.Algebra
