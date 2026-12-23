-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# Fourth moment of an adaptive Rademacher martingale (package `FreshMomF`)

Source: FRESH.md, proof, fourth-moment paragraph: `A` a Rademacher martingale with predictable coefficients
`|a_j| ≤ α 1_{j≤τ}`: `E₀ A⁴ = E₀ ∑_j (6 A_{j-1}² a_j² + a_j⁴) ≤ 6 α² E₀ ∑_{j≤τ} A_{j-1}² + α⁴ E₀ τ`, and
`E₀ ∑_{j<τ} A_j² ≤ q · max_j E₀ A_{j∧τ}² ≤ q α² E₀ τ`. (FRESH.md writes `24 q β² E₀ A_q² + 16 β⁴ E₀ τ` with
`α = 2β`; the constants here are for a general `α`.)

Formalised with `yM a s T = E₀ ∑_{k<τ} (s + A_k)²` and `fM a s T = E₀ (s + A)⁴` (null fresh semantics):
* `yM_le`: `|a| ≤ α`, `depth ≤ q` ⇒ `yM a s T ≤ q (s² + α² nR T)`.
* `fM_le`: `|a| ≤ α` ⇒ `fM a s T ≤ s⁴ + 6 α² yM a s T + α⁴ nR T`.
* `fM_zero_le`: `|a| ≤ α`, `depth ≤ q` ⇒ `fM a 0 T ≤ (6 q + 1) α⁴ nR T`.

Proof plan (induction on `T` generalising `s`, and `q` for `yM_le`; `s_b = s + a_i σ_b`, `σ_b = ∓1`).
* `yM_le`: leaf: `0 ≤ q (s² + α² · 0)`. Node: `1 ≤ q`, `depth t_b ≤ q - 1`; IH:
  `yM ≤ s² + (q-1) ((s₀² + s₁²)/2 + α² (nR₀ + nR₁)/2)`, `(s₀² + s₁²)/2 = s² + a_i² ≤ s² + α²`, and
  `nR (node) = 1 + (nR₀ + nR₁)/2`; `nlinarith` (uses `nR_nonneg`, `a_i² ≤ α²` from `abs_le`/`sq_le_sq'`).
* `fM_le`: node: IH for both children; `(s₀⁴ + s₁⁴)/2 = s⁴ + 6 s² a_i² + a_i⁴` (`ring` after `sgn` cases);
  `yM a s (node) = s² + (yM₀ + yM₁)/2`; bound `a_i² ≤ α²`, `a_i⁴ ≤ α⁴` (`pow_le_pow_left₀`); `nlinarith`.
* `fM_zero_le`: `fM_le` with `s = 0` and `yM_le` with `s = 0`; `α² ≥ 0`; `nlinarith`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*}

/-- `sgn false = -1`. -/
private theorem fmf_sgn_false : sgn false = -1 := by simp [sgn]

/-- `sgn true = 1`. -/
private theorem fmf_sgn_true : sgn true = 1 := by simp [sgn]

/-- Coefficients are bounded: `a_i ^ 2 ≤ al ^ 2` from `|a_i| ≤ al`. -/
private theorem fmf_sq_le {x al : ℝ} (h : |x| ≤ al) : x ^ 2 ≤ al ^ 2 := by
  have h0 : (0 : ℝ) ≤ |x| := abs_nonneg x
  have := pow_le_pow_left₀ h0 h 2
  rwa [sq_abs] at this

/-- Fourth power bound: `a_i ^ 4 ≤ al ^ 4` from `|a_i| ≤ al`. -/
private theorem fmf_pow4_le {x al : ℝ} (h : |x| ≤ al) : x ^ 4 ≤ al ^ 4 := by
  have h2 := fmf_sq_le h
  have h0 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  calc x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ ≤ (al ^ 2) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ = al ^ 4 := by ring

/-- Nonnegativity of the expected number of reads (local copy, to keep this package self-contained). -/
private theorem fmf_nR_nonneg (T : QTree ι α) : 0 ≤ T.nR := by
  induction T with
  | leaf _ => simp [QTree.nR]
  | node _ t₀ t₁ ih₀ ih₁ =>
    simp only [QTree.nR]
    linarith

/-- Second moment bound: `E₀ ∑_{k<τ} (s + A_k)² ≤ q (s² + α² E₀ τ)` for depth at most `q`.
Induction on `T` generalising `s` and `q`; the node case uses the depth budget `q - 1` on the children
and `(s + a_i sgn b)² averaged over b = s² + a_i²`. -/
theorem yM_le (a : ι → ℝ) {al : ℝ} (ha : ∀ j, |a j| ≤ al) (s : ℝ) {q : ℕ} (T : QTree ι α)
    (hq : T.depth ≤ q) : T.yM a s ≤ q * (s ^ 2 + al ^ 2 * T.nR) := by
  induction T generalizing s q with
  | leaf _ =>
    have hs : (0 : ℝ) ≤ q * s ^ 2 := mul_nonneg (Nat.cast_nonneg q) (sq_nonneg s)
    simp only [QTree.yM, QTree.nR]
    linarith
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by simp only [QTree.depth] at hq; omega⟩
    have hd0 : t₀.depth ≤ q' := by simp only [QTree.depth] at hq; omega
    have hd1 : t₁.depth ≤ q' := by simp only [QTree.depth] at hq; omega
    have h0 := ih₀ (s + a i * sgn false) hd0
    have h1 := ih₁ (s + a i * sgn true) hd1
    have hai : (a i) ^ 2 ≤ al ^ 2 := fmf_sq_le (ha i)
    have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg q'
    have hn0 := fmf_nR_nonneg t₀
    have hn1 := fmf_nR_nonneg t₁
    simp only [QTree.yM, QTree.nR]
    simp only [fmf_sgn_false, fmf_sgn_true] at h0 h1 ⊢
    push_cast
    nlinarith [mul_nonneg hq' (sub_nonneg.2 hai), mul_nonneg (sq_nonneg al) (add_nonneg hn0 hn1)]

/-- Fourth moment bound: `E₀ (s + A)⁴ ≤ s⁴ + 6 α² E₀ ∑_{k<τ}(s + A_k)² + α⁴ E₀ τ`. The node case
averages the children, uses `(s + a sgn false)⁴ + (s + a sgn true)⁴ = 2 (s⁴ + 6 s² a² + a⁴)` and
`a² ≤ α²`, `a⁴ ≤ α⁴`. -/
theorem fM_le (a : ι → ℝ) {al : ℝ} (ha : ∀ j, |a j| ≤ al) (s : ℝ) (T : QTree ι α) :
    T.fM a s ≤ s ^ 4 + 6 * al ^ 2 * T.yM a s + al ^ 4 * T.nR := by
  induction T generalizing s with
  | leaf _ => simp [QTree.fM, QTree.yM, QTree.nR]
  | node i t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ (s + a i * sgn false)
    have h1 := ih₁ (s + a i * sgn true)
    have hai : (a i) ^ 2 ≤ al ^ 2 := fmf_sq_le (ha i)
    have hai4 : (a i) ^ 4 ≤ al ^ 4 := fmf_pow4_le (ha i)
    have hn0 := fmf_nR_nonneg t₀
    have hn1 := fmf_nR_nonneg t₁
    have hs2 : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
    simp only [QTree.fM, QTree.yM, QTree.nR]
    simp only [fmf_sgn_false, fmf_sgn_true] at h0 h1 ⊢
    nlinarith [mul_nonneg hs2 (sub_nonneg.2 hai), mul_nonneg (sq_nonneg al) (add_nonneg hn0 hn1),
      mul_le_mul_of_nonneg_left hai (sq_nonneg al)]

/-- Zero-start fourth moment: `E₀ A⁴ ≤ (6 q + 1) α⁴ E₀ τ` for depth at most `q`. Combines `fM_le`
(at `s = 0`) with `yM_le` (at `s = 0`, where `E₀ ∑_{k<τ} A_k² ≤ q α² E₀ τ`). -/
theorem fM_zero_le (a : ι → ℝ) {al : ℝ} (ha : ∀ j, |a j| ≤ al) {q : ℕ} (T : QTree ι α)
    (hq : T.depth ≤ q) : T.fM a 0 ≤ (6 * q + 1) * al ^ 4 * T.nR := by
  have h4 := fM_le a ha 0 T
  have hy := yM_le a ha 0 T hq
  have hn := fmf_nR_nonneg T
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg al)
  nlinarith [hprod, h4, mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (mul_nonneg (pow_nonneg (sq_nonneg al) 1) hn)]

end QTree

end GwExponent.Algebra
