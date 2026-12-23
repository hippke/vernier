-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Gate count of compiled formulas (package `CCSSizeGen`)

* `compileE_length`: `(compileE e gs).1.length = gs.length + e.nodes`.
* `toCirc_size`: `e.toCirc.size = e.nodes`.
* `nodes_linE`: `(linE a S).nodes = 2 · S.length`.
* `nodes_prodE`: `(prodE lin t p).nodes = 2^t - 1 + ∑_{c ∈ [p 2^t, (p+1) 2^t)} (lin c).nodes`.
* `nodes_sumE`: `(sumE F l).nodes = (l.map (fun θ => (F θ).nodes)).sum + l.length`.

Proof plan.
* `compileE_length`: induction on `e` generalizing `gs` (`compileE`, `SExpr.nodes`, `List.length_append`,
  `List.length_singleton`; `omega`).
* `toCirc_size`: `Circuit.size`, `SExpr.toCirc`, `compileE_length`, `List.length_nil`.
* `nodes_linE`: induction on `S` (`linE`, `SExpr.nodes`; `ring`/`omega`).
* `nodes_prodE`: induction on `t` generalizing `p`. `t = 0`: `Ico p (p+1) = {p}` (`Nat.Ico_succ_singleton`),
  `pow_zero`. Step: `prodE lin (t+1) p = mul (prodE lin t (2p)) (prodE lin t (2p+1))`; the two intervals
  `[2p 2^t, (2p+1) 2^t)` and `[(2p+1) 2^t, (2p+2) 2^t)` are consecutive (`Finset.sum_Ico_consecutive`, with
  `2p · 2^t = p · 2^(t+1)`, `pow_succ`, `ring_nf`); `2^(t+1) - 1 = (2^t - 1) + (2^t - 1) + 1` (`Nat.one_le_two_pow`,
  `omega`).
* `nodes_sumE`: induction on `l` (`sumE`, `List.map_cons`, `List.sum_cons`, `List.length_cons`; `omega`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [DecidableEq ι]

/-- Appending the gates of `e` to `gs` adds exactly `e.nodes` gates. -/
theorem compileE_length (e : SExpr ι) (gs : List (Gate ι)) :
    (compileE e gs).1.length = gs.length + e.nodes := by
  induction e generalizing gs with
  | var i => simp [compileE, SExpr.nodes]
  | const c => simp [compileE, SExpr.nodes]
  | add e1 e2 ih1 ih2 =>
    simp only [compileE, SExpr.nodes, List.length_append, List.length_singleton]
    rw [ih2, ih1]
    omega
  | mul e1 e2 ih1 ih2 =>
    simp only [compileE, SExpr.nodes, List.length_append, List.length_singleton]
    rw [ih2, ih1]
    omega

theorem toCirc_size (e : SExpr ι) : e.toCirc.size = e.nodes := by
  simp only [Circuit.size, SExpr.toCirc]
  rw [compileE_length]
  simp

theorem nodes_linE (a : ι → ℝ) (S : List ι) : (linE a S).nodes = 2 * S.length := by
  induction S with
  | nil => simp [linE, SExpr.nodes]
  | cons i S ih =>
    simp only [linE, SExpr.nodes, ih, List.length_cons]
    omega

theorem nodes_prodE (lin : ℕ → SExpr ι) (t p : ℕ) :
    (prodE lin t p).nodes = 2 ^ t - 1 + ∑ c ∈ Ico (p * 2 ^ t) ((p + 1) * 2 ^ t), (lin c).nodes := by
  induction t generalizing p with
  | zero => simp [prodE, Nat.Ico_succ_singleton]
  | succ t ih =>
    simp only [prodE, SExpr.nodes]
    rw [ih (2 * p), ih (2 * p + 1)]
    have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by ring
    have e1 : p * 2 ^ (t + 1) = 2 * p * 2 ^ t := by rw [h2]; ring
    have e2 : (p + 1) * 2 ^ (t + 1) = (2 * p + 1 + 1) * 2 ^ t := by rw [h2]; ring
    have hA : 2 * p * 2 ^ t ≤ (2 * p + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    have hB : (2 * p + 1) * 2 ^ t ≤ (2 * p + 1 + 1) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    have hsum := Finset.sum_Ico_consecutive (fun c => (lin c).nodes) hA hB
    rw [e1, e2, h2]
    omega

theorem nodes_sumE {Θ : Type*} (F : Θ → SExpr ι) (l : List Θ) :
    (sumE F l).nodes = (l.map (fun θ => (F θ).nodes)).sum + l.length := by
  induction l with
  | nil => simp [sumE, SExpr.nodes]
  | cons θ l ih =>
    simp only [sumE, SExpr.nodes, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

end GwExponent.Algebra
