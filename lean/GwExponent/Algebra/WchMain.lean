-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchHankel
import GwExponent.Algebra.WchTraceHolder

/-!
# Part `Wch`: every detector must read many letters; trace Hölder bound (headline theorems)

Source: `TOEPLITZ.md` sect. 7 (first bullet) and sect. 8 (`window_chi2`, `trace_holder`).

1. `wch_main_window_chi2` (generic, sign model, pointwise, any real mean vector `y`): if `f` depends only on the
   letters in `W`, then `(E_y f - E₀ f)² ≤ (∏_{i ∈ W} (1 + yᵢ²) - 1) Var₀ f`.
2. `wch_main_not_spread` (generic): such an `f` with `0 < Var₀ f` is not `(c, K)`-spread (`c > 0`, any `K`) if
   `∏_{i ∈ W} (1 + μ_θ(i)²) - 1 < c²` at every label `θ`.
3. `wch_main_chirp_letters` (chirp, no hypothesis on the chirp): every `(c, K)`-spread detector for `chirpMean m h`
   with positive null variance that depends only on `W` has `|W| h²/n ≥ ln(1 + c²)`, `n = m³`.
4. `wch_main_hankel`: a statistic of a `d × d` Hankel or Toeplitz matrix of the complex samples reads `2d - 1` times,
   so it cannot be a spread detector unless `(2d - 1) h²/n ≥ ln(1 + c²)`, i.e. `d > n ln(1 + c²)/(2 h²)`.
5. `wch_main_trace_holder`: `|tr A^j| ≤ ‖A‖_op^(j-2) ‖A‖_F²` for complex square `A`, `j ≥ 2`.

Proof plan: each is `exact` of the package theorem (`wch_window_chi2`, `wch_not_spread`, `wch_chirp_spread_letters`,
`wch_chirp_hankel`, `wch_trace_holder`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem wch_main_window_chi2 {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) {W : Finset ι}
    {f : (ι → Bool) → ℝ} (hW : DepOn W f) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ (∏ i ∈ W, (1 + y i ^ 2) - 1) * nullVar f := by
  exact wch_window_chi2 y hW

theorem wch_main_not_spread {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]
    (μ : Θ → ι → ℝ) {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f) {c K : ℝ} (hc : 0 < c) (hsmall : ∀ θ, ∏ i ∈ W, (1 + μ θ i ^ 2) - 1 < c ^ 2) :
    ¬ IsSpread μ f c K := by
  exact wch_not_spread μ hW hσ hc hsmall

theorem wch_main_chirp_letters (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {W : Finset (CIdx m)}
    {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f) (hσ : 0 < nullVar f)
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) f c K) :
    Real.log (1 + c ^ 2) ≤ (W.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by
  exact wch_chirp_spread_letters m hm h hW hσ hc hsp

theorem wch_main_hankel (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {d : ℕ} (hd : 1 ≤ d) (τ : Fin (2 * d - 1) → Fin (m ^ 3))
    (idx : Fin d → Fin d → Fin (2 * d - 1)) (Φ : (Fin d → Fin d → Bool × Bool) → ℝ)
    (hσ : 0 < nullVar (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))))
    {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) c K) :
    Real.log (1 + c ^ 2) ≤ (2 * (d : ℝ) - 1) * h ^ 2 / (m : ℝ) ^ 3 := by
  exact wch_chirp_hankel m hm h hd τ idx Φ hσ hc hsp

theorem wch_main_trace_holder {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {j : ℕ} (hj : 2 ≤ j) :
    ‖Matrix.trace (A ^ j)‖ ≤ specNorm A ^ (j - 2) * cfrob A := by
  exact wch_trace_holder A hj

end GwExponent.Algebra
