-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwQ1.Noncentral

/-!
# GwPaper.Mx — definitions for max-plus frequency tracking (paper Sect. 3.1, Sect. 5.3)

All definitions are complete (no `sorry`). Guide:

* Cells are `Fin n` (the `n` frequency cells of one segment spectrum), segments are indexed by `ℕ`
  (segment `g = 0, 1, …, N`, i.e. `N + 1` segments and `N` boundaries). The per-segment statistic is
  `X g j = 2F_g(j)`.
* `window δ j` : the cells `i` with `|i - j| ≤ δ`.
* `maxplusV X δ g j` : Eq. (maxplus), `V_0(j) = X 0 j`, `V_g(j) = X g j + max_{|i-j| ≤ δ} V_{g-1}(i)`.
* `IsTrack δ N t` : a track `t : Fin (N+1) → Fin n` that moves by at most `δ` cells at each of the
  `N` boundaries; `tracks δ N n` the finite set of them; `trackSum X t = Σ_g X g (t g)`.
* `chiRate v = (v - 4)/2 - 2 log(v/4)`: the Cramér rate of `χ²₄` (paper).
* `sigRate v ν θ = θ v + 2 log(1 - 2θ) - ν θ/(1 - 2θ)`: the Chernoff exponent for a sum of
  non-central `χ²₄(ν_g)` statistics with mean non-centrality `ν` (both tails, by the sign of `θ`).
* `unionVal n δ N v = n (2δ+1)^N exp(-(N+1) chiRate v)`: the union–Chernoff bound of target 2.
* `rhoSq g T D = 0.24 g T / D²` (paper) and `depthSq g T μ v = 0.24 g T (1-μ)/(v-4)` (Eq. trackdepth).
* `maxMeanLB = 4 + 3 (1 - (5/2) e^{-3/2}) (4 e^{-3})`: a lower bound for `E max(X, X')` of two independent
  `χ²₄` (true value 11/2), used for the threshold-free saturation theorem.
* Target 5: `lsResid φ` (least-squares residual of `φ` on `[0,1]` after removing `a + b t`, closed form),
  `ibK` (covariance kernel of integrated Brownian motion on `[0,1]`, diffusion 1), `c1Expr` (the expected
  least-squares residual for that kernel; value `1/420`, not `1/396` as in the source notes),
  `residVar w T = (2π)² w T³ / 420` (phase-residual variance of a segment of length `T` under frequency
  diffusion `w`, by scaling `t ↦ t/T`), `ibPhase B ω t = ∫₀ᵗ B` (phase of a Brownian frequency path), `stepK` (covariance kernel of the increments `W(1+s) - W(s)`).

The laws `GwQ1.chi2 1` (`χ²₄`) and `GwQ1.ncx2 λ` (non-central `χ²₄(λ)`) come from `GwQ1`; `GwQ4.CharFun`
proves `ncx2 0 = chi2 1`, and `GwQ4.Gauss` proves that `‖Z + m‖²` (Z standard Gaussian in ℝ⁴) has law
`ncx2 ‖m‖²`, which is the F-statistic model of the paper.
-/

noncomputable section

namespace GwPaper.Mx

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

/-! ## Target 1: the max-plus recursion and tracks -/

/-- The cells within `δ` of `j`. -/
def window (δ : ℕ) {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  univ.filter fun i => Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ δ

lemma self_mem_window (δ : ℕ) {n : ℕ} (j : Fin n) : j ∈ window δ j := by
  simp [window]

lemma window_nonempty (δ : ℕ) {n : ℕ} (j : Fin n) : (window δ j).Nonempty :=
  ⟨j, self_mem_window δ j⟩

/-- **Eq. (maxplus)**: `V_0(j) = X_0(j)`, `V_g(j) = X_g(j) + max_{|i-j| ≤ δ} V_{g-1}(i)`. -/
def maxplusV {n : ℕ} (X : ℕ → Fin n → ℝ) (δ : ℕ) : ℕ → Fin n → ℝ
  | 0 => fun j => X 0 j
  | g + 1 => fun j => X (g + 1) j + (window δ j).sup' (window_nonempty δ j) (maxplusV X δ g)

/-- A track over `N + 1` segments moving by at most `δ` cells at each of the `N` boundaries. -/
def IsTrack (δ N : ℕ) {n : ℕ} (t : Fin (N + 1) → Fin n) : Prop :=
  ∀ g : Fin N, Int.natAbs ((t g.succ : ℤ) - (t g.castSucc : ℤ)) ≤ δ

instance (δ N : ℕ) {n : ℕ} : DecidablePred (IsTrack (n := n) δ N) := fun t => by
  unfold IsTrack; infer_instance

/-- The finite set of admissible tracks. -/
def tracks (δ N n : ℕ) : Finset (Fin (N + 1) → Fin n) := univ.filter (IsTrack δ N)

/-- The summed statistic along a track. -/
def trackSum {n N : ℕ} (X : ℕ → Fin n → ℝ) (t : Fin (N + 1) → Fin n) : ℝ :=
  ∑ g : Fin (N + 1), X g (t g)

/-! ## Targets 2-4: rates, union bound, depth -/

/-- Cramér rate of `χ²₄`: `I(v) = (v - 4)/2 - 2 log(v/4)`. -/
def chiRate (v : ℝ) : ℝ := (v - 4) / 2 - 2 * Real.log (v / 4)

/-- Chernoff exponent of a sum of non-central `χ²₄` statistics with mean non-centrality `ν`:
`θ v + 2 log(1 - 2θ) - ν θ / (1 - 2θ)` (`0 ≤ θ < 1/2`: upper tail; `θ ≤ 0`: lower tail). -/
def sigRate (v ν θ : ℝ) : ℝ := θ * v + 2 * Real.log (1 - 2 * θ) - ν * θ / (1 - 2 * θ)

/-- The union–Chernoff bound `n (2δ+1)^N exp(-(N+1) I(v))` over all `N + 1`-segment tracks. -/
def unionVal (n δ N : ℕ) (v : ℝ) : ℝ :=
  (n : ℝ) * (2 * (δ : ℝ) + 1) ^ N * Real.exp (-((N : ℝ) + 1) * chiRate v)

/-- `ρ²(T) = 0.24 g T / D²` (paper: 0.75 duty factor, two detectors). -/
def rhoSq (g T D : ℝ) : ℝ := 0.24 * g * T / D ^ 2

/-- Eq. (trackdepth) with per-segment threshold `v`: `D² = 0.24 g T (1 - μ) / (v - 4)`. -/
def depthSq (g T μ v : ℝ) : ℝ := 0.24 * g * T * (1 - μ) / (v - 4)

/-- Lower bound `4 + (b - a) P(X ≤ a) P(X' > b)` for `E max(X, X')`, `a = 3`, `b = 6`, `X, X'` iid `χ²₄`. -/
def maxMeanLB : ℝ := 4 + 3 * (1 - Real.exp (-(3 : ℝ) / 2) * (5 / 2)) * (Real.exp (-3) * 4)

/-! ## Target 5: retained power under Brownian frequency wandering -/

/-- Least-squares residual of `φ` on `[0,1]` after removing the best `a + b t`
(orthonormal basis `1`, `√3 (2t - 1)`): `∫φ² - (∫φ)² - 3 (∫ (2t-1) φ)²`. -/
def lsResid (φ : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, φ t ^ 2) - (∫ t in (0 : ℝ)..1, φ t) ^ 2
    - 3 * (∫ t in (0 : ℝ)..1, (2 * t - 1) * φ t) ^ 2

/-- Covariance kernel of `Φ(t) = ∫₀ᵗ W` for a Brownian motion `W` with `W(0) = 0` and diffusion 1:
`k(s,t) = min² · max / 2 - min³ / 6`. -/
def ibK (s t : ℝ) : ℝ := min s t ^ 2 * max s t / 2 - min s t ^ 3 / 6

/-- Expected least-squares residual for kernel `ibK` on `[0,1]` (trace formula). Value `1/420`. -/
def c1Expr : ℝ :=
  (∫ t in (0 : ℝ)..1, ibK t t) - (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ibK s t)
    - 3 * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, (2 * s - 1) * (2 * t - 1) * ibK s t

/-- Phase-residual variance `(2π)² w T³ / 420` of one segment of length `T` (diffusion `w`). -/
def residVar (w T : ℝ) : ℝ := (2 * π) ^ 2 * w * T ^ 3 / 420

/-- Phase of a Brownian frequency path: `Φ_ω(t) = ∫₀ᵗ B_s(ω) ds` (`B : ℝ≥0 → Ω → ℝ`, e.g. a Mathlib
`ProbabilityTheory.IsBrownianReal` process; diffusion 1, `B_0 = 0`). Its covariance on `[0,1]²` is `ibK`. -/
def ibPhase {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, B s.toNNReal ω

/-- Covariance kernel of the unit-span increments `W(1+s) - W(s)` of a Brownian motion: `1 - |s - u|`
on `[0,1]²`. -/
def stepK (s u : ℝ) : ℝ := 1 - |s - u|

end GwPaper.Mx
