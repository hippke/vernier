-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# Second moment of the adaptive likelihood ratio (package `FreshMomV`)

Source: FRESH.md, proof, second paragraph: with `L_t = ∏_{j≤t} (1 + μ_{i_j} X_{i_j})`, `τ ≤ q` reads,
`B = E₀ (L_q - 1)²`: `B ≤ β² E₀ ∑_{j≤τ} L_{j-1}² ≤ 2 β² (E₀ τ + q B)`, so `B ≤ 4 β² E₀ τ` for `q β² ≤ 1/4`.

Formalised in the null fresh semantics with a multiplier `c` (definitions `vM`, `uM`, `wM`, `nR` in `FreshDefs`):
`vM μ c T = E₀ (c L - 1)²`, `uM μ c T = E₀ ∑_{k<τ} (c L_k - 1)²`, `wM μ c T = E₀ ∑_{k<τ} c² L_k²`. The multiplier
makes every step of the martingale argument a one-line induction on the tree:
* `vM_ge`: `(c-1)² ≤ vM μ c T` (Jensen; the martingale `c L` has mean `c`).
* `vM_le`: `vM μ c T ≤ (c-1)² + β² wM μ c T` (sum of squared martingale increments `c L_k μ X`, `|μ| ≤ β`).
* `wM_le`: `wM μ c T ≤ 2 nR T + 2 uM μ c T` (`c² L_k² ≤ 2 (c L_k - 1)² + 2`).
* `uM_le`: `depth T ≤ q → uM μ c T ≤ q vM μ c T` ("increasing second moments": every partial product is
  dominated by the final one; here directly by induction using `vM_ge`).
* `vM_one_le`: `|μ| ≤ β`, `depth ≤ q`, `q β² ≤ 1/4` ⇒ `vM μ 1 T ≤ 4 β² nR T` (FRESH: `B ≤ 4 β² E₀ τ`).

Proof plan (induction on `T` generalising `c`, and `q` for `uM_le`; at a node put `c_b = c (1 + μ i sgn b)`):
* `vM_ge`: leaf equality. Node: `vM = (vM c₀ t₀ + vM c₁ t₁)/2 ≥ ((c₀-1)² + (c₁-1)²)/2 = (c-1)² + c² μ_i² ≥ (c-1)²`
  (`sgn false = -1`, `sgn true = 1`, `nlinarith`/`ring_nf`, `sq_nonneg`).
* `vM_le`: node: IH for both children; `((c₀-1)² + (c₁-1)²)/2 = (c-1)² + c² μ_i²`, `μ_i² ≤ β²`
  (`sq_le_sq'`/`abs_le` from `hβ i`), and `wM μ c (node) = c² + (wM₀ + wM₁)/2`; `nlinarith`.
* `wM_le`: node: IH; `c² ≤ 2 (c-1)² + 2` (`nlinarith [sq_nonneg (c - 2)]`); `nR (node) = 1 + (nR₀ + nR₁)/2`,
  `uM μ c (node) = (c-1)² + (uM₀ + uM₁)/2`; `linarith`.
* `uM_le`: leaf: `0 ≤ q (c-1)²`. Node: `depth t_b ≤ q - 1` and `1 ≤ q` (from `depth (node) = max + 1 ≤ q`,
  `Nat.sub`; cast with `Nat.cast_sub`); IH gives `uM ≤ (c-1)² + (q-1) vM μ c (node)`, then `vM_ge` for the node.
* `vM_one_le`: `vM_le` (c = 1), `wM_le`, `uM_le` give `V ≤ β² (2 N + 2 q V)`; with `2 q β² ≤ 1/2`:
  `V/2 ≤ V (1 - 2 q β²) ≤ 2 β² N`; `nR_nonneg`, `vM ≥ 0` (`vM_ge`), `nlinarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*}

/-- `sgn false = -1`. -/
private theorem sgn_false_eq : sgn false = -1 := by simp [sgn]

/-- `sgn true = 1`. -/
private theorem sgn_true_eq : sgn true = 1 := by simp [sgn]

theorem vM_ge (μ : ι → ℝ) (c : ℝ) (T : QTree ι α) : (c - 1) ^ 2 ≤ T.vM μ c := by
  induction T generalizing c with
  | leaf a => simp [QTree.vM]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ (c * (1 + μ i * sgn false))
    have h1 := ih₁ (c * (1 + μ i * sgn true))
    simp only [QTree.vM]
    rw [sgn_false_eq] at h0 ⊢
    rw [sgn_true_eq] at h1 ⊢
    nlinarith [sq_nonneg (c * μ i)]

theorem vM_le (μ : ι → ℝ) {β : ℝ} (hβ : ∀ j, |μ j| ≤ β) (c : ℝ) (T : QTree ι α) :
    T.vM μ c ≤ (c - 1) ^ 2 + β ^ 2 * T.wM μ c := by
  induction T generalizing c with
  | leaf a => simp [QTree.vM, QTree.wM]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ (c * (1 + μ i * sgn false))
    have h1 := ih₁ (c * (1 + μ i * sgn true))
    have hμ : μ i ^ 2 ≤ β ^ 2 :=
      sq_le_sq' (abs_le.mp (hβ i)).1 (abs_le.mp (hβ i)).2
    simp only [QTree.vM, QTree.wM]
    rw [sgn_false_eq] at h0 ⊢
    rw [sgn_true_eq] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hμ (sq_nonneg c)]

theorem wM_le (μ : ι → ℝ) (c : ℝ) (T : QTree ι α) : T.wM μ c ≤ 2 * T.nR + 2 * T.uM μ c := by
  induction T generalizing c with
  | leaf a => simp [QTree.wM, QTree.nR, QTree.uM]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ (c * (1 + μ i * sgn false))
    have h1 := ih₁ (c * (1 + μ i * sgn true))
    simp only [QTree.wM, QTree.nR, QTree.uM]
    nlinarith [sq_nonneg (c - 2)]

theorem uM_le (μ : ι → ℝ) (c : ℝ) {q : ℕ} (T : QTree ι α) (hq : T.depth ≤ q) :
    T.uM μ c ≤ q * T.vM μ c := by
  induction T generalizing c q with
  | leaf a => simp only [QTree.uM, QTree.vM]; positivity
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
      have hq' : max (t₀.depth) (t₁.depth) + 1 ≤ q := hq
      exact ⟨q - 1, by omega⟩
    have hq' : max (t₀.depth) (t₁.depth) + 1 ≤ q' + 1 := hq
    have d0 : t₀.depth ≤ q' := by have := le_max_left (t₀.depth) (t₁.depth); omega
    have d1 : t₁.depth ≤ q' := by have := le_max_right (t₀.depth) (t₁.depth); omega
    have h0 := ih₀ (c * (1 + μ i * sgn false)) d0
    have h1 := ih₁ (c * (1 + μ i * sgn true)) d1
    have hg := vM_ge μ c (QTree.node i t₀ t₁)
    simp only [QTree.vM] at hg
    simp only [QTree.uM, QTree.vM]
    push_cast
    nlinarith

theorem vM_one_le (μ : ι → ℝ) {β : ℝ} (hβ : ∀ j, |μ j| ≤ β) {q : ℕ} (T : QTree ι α)
    (hq : T.depth ≤ q) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) : T.vM μ 1 ≤ 4 * β ^ 2 * T.nR := by
  have hV := vM_le μ hβ 1 T
  have hW := wM_le μ 1 T
  have hU := uM_le μ 1 T hq
  have hV0 : 0 ≤ T.vM μ 1 := by
    linarith [vM_ge μ 1 T, show ((1:ℝ) - 1) ^ 2 = 0 by norm_num]
  have hV1 : T.vM μ 1 ≤ β ^ 2 * T.wM μ 1 := by
    simpa using hV
  have e1 : β ^ 2 * T.wM μ 1 ≤ β ^ 2 * (2 * T.nR + 2 * T.uM μ 1) :=
    mul_le_mul_of_nonneg_left hW (sq_nonneg β)
  have e2 : β ^ 2 * T.uM μ 1 ≤ β ^ 2 * (q * T.vM μ 1) :=
    mul_le_mul_of_nonneg_left hU (sq_nonneg β)
  have e3 : (q : ℝ) * β ^ 2 * T.vM μ 1 ≤ 1 / 4 * T.vM μ 1 :=
    mul_le_mul_of_nonneg_right hqβ hV0
  nlinarith

end QTree

end GwExponent.Algebra
