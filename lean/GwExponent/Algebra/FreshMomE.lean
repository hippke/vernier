-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshMomV

/-!
# Linearisation error of the adaptive likelihood ratio (package `FreshMomE`)

Source: FRESH.md, proof, display: `E₀ |L_q - 1 - ∑_{j≤q} μ_{i_j} X_{i_j}|² = E₀ ∑_{j≤q} (L_{j-1} - 1)² μ_{i_j}²
≤ v B ≤ 4 q β⁴ E₀ τ` (`v = q β²`).

Formalised with `eM μ c a T = E₀ (c L - a - S)²` (`S` the adaptive linear term) in the null fresh semantics:
* `eM_le`: `|μ| ≤ β` ⇒ `eM μ c a T ≤ (c - a)² + β² uM μ c T` (the increment of `c L_k - a - S_k` is
  `μ X (c L_k - 1)`; orthogonality of increments).
* `resid_le`: `|μ| ≤ β`, `depth ≤ q`, `q β² ≤ 1/4` ⇒ `eM μ 1 1 T ≤ 4 q β⁴ nR T`.

Proof plan.
* `eM_le`: induction on `T` generalising `c, a`. Node: with `c_b = c (1 + μ_i σ_b)`, `a_b = a + μ_i σ_b`
  (`σ_false = -1`, `σ_true = 1`): `c_b - a_b = (c - a) + μ_i σ_b (c - 1)`, so
  `((c₀ - a₀)² + (c₁ - a₁)²)/2 = (c - a)² + μ_i² (c - 1)² ≤ (c - a)² + β² (c - 1)²`; and
  `uM μ c (node) = (c - 1)² + (uM₀ + uM₁)/2`; `nlinarith [sq_nonneg (c - 1)]` with `μ_i² ≤ β²`.
* `resid_le`: `eM_le` with `c = a = 1`, then `uM_le` and `vM_one_le` (`FreshMomV`);
  `β² ≥ 0`, `q ≥ 0`; `nlinarith`/`calc`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*}

/-- `sgn false = -1`. -/
private theorem sgn_false_eq' : sgn false = -1 := by simp [sgn]

/-- `sgn true = 1`. -/
private theorem sgn_true_eq' : sgn true = 1 := by simp [sgn]

/-- Sum of the squared increments of the centred affine map: for both branches the
`(c_b - a_b)` of a node is `(c - a) + μ sgn b (c - 1)`, so the two squares average to
`(c - a)² + μ² (c - 1)²`. -/
private theorem node_sq_avg (μ : ι → ℝ) (i : ι) (c a : ℝ) :
    ((c * (1 + μ i * sgn false)) - (a + μ i * sgn false)) ^ 2 / 2 +
      ((c * (1 + μ i * sgn true)) - (a + μ i * sgn true)) ^ 2 / 2 =
    (c - a) ^ 2 + μ i ^ 2 * (c - 1) ^ 2 := by
  rw [sgn_false_eq', sgn_true_eq']
  ring

theorem eM_le (μ : ι → ℝ) {β : ℝ} (hβ : ∀ j, |μ j| ≤ β) (c a : ℝ) (T : QTree ι α) :
    T.eM μ c a ≤ (c - a) ^ 2 + β ^ 2 * T.uM μ c := by
  induction T generalizing c a with
  | leaf x => simp [QTree.eM, QTree.uM]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ (c * (1 + μ i * sgn false)) (a + μ i * sgn false)
    have h1 := ih₁ (c * (1 + μ i * sgn true)) (a + μ i * sgn true)
    have hμ : μ i ^ 2 ≤ β ^ 2 :=
      sq_le_sq' (abs_le.mp (hβ i)).1 (abs_le.mp (hβ i)).2
    have hk := node_sq_avg μ i c a
    have h2 : μ i ^ 2 * (c - 1) ^ 2 ≤ β ^ 2 * (c - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    simp only [QTree.eM, QTree.uM]
    nlinarith [h0, h1, hk, h2]

theorem resid_le (μ : ι → ℝ) {β : ℝ} (hβ : ∀ j, |μ j| ≤ β) {q : ℕ} (T : QTree ι α)
    (hq : T.depth ≤ q) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) :
    T.eM μ 1 1 ≤ 4 * q * β ^ 4 * T.nR := by
  have hE := eM_le μ hβ 1 1 T
  have hU := uM_le μ 1 T hq
  have hV := vM_one_le μ hβ T hq hqβ
  have hU' : T.uM μ 1 ≤ q * T.vM μ 1 := hU
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hb : 0 ≤ β ^ 2 := sq_nonneg β
  -- eM ≤ β² uM ≤ β² q V ≤ β² q (4 β² N)
  have e1 : β ^ 2 * T.uM μ 1 ≤ β ^ 2 * (q * T.vM μ 1) :=
    mul_le_mul_of_nonneg_left hU' hb
  have e2 : (q : ℝ) * T.vM μ 1 ≤ (q : ℝ) * (4 * β ^ 2 * T.nR) :=
    mul_le_mul_of_nonneg_left hV hq0
  have e3 : β ^ 2 * (q * T.vM μ 1) ≤ β ^ 2 * (q * (4 * β ^ 2 * T.nR)) :=
    mul_le_mul_of_nonneg_left e2 hb
  simp only [sub_self, zero_pow two_ne_zero] at hE
  nlinarith [hE, e1, e3]

end QTree

end GwExponent.Algebra
