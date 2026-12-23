-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XeRun

/-!
# The formal degree of the canonical circuit (package `XeFDeg`)

Statements (formal degree = part Stab's `degI`: `var ↦ 1`, `const ↦ 0`, `add ↦ max`, `mul ↦ +`).
* `linE_degI_le a S`: `(linE a S).evalI degI ≤ 1`.
* `prodE_degI_le lin t p`: if every `(lin c).evalI degI ≤ 1` then `(prodE lin t p).evalI degI ≤ 2^t`.
* `sumE_degI_le F l D`: if every `(F θ).evalI degI ≤ D` then `(sumE F l).evalI degI ≤ D`.
* `ccExpr_degI_le`: `(ccExpr l wt a addr d e).evalI degI ≤ 2^d`.
* `outDeg_pmCirc_le a m`: `outDeg (PmCirc a m) ≤ 2^(dSel a m)` (every `a`, `m`).

Proof plan.
* `linE_degI_le`: induction on `S`. `[]`: `linE a [] = const 0`, value `0` (`simp [linE, SExpr.evalI, degI]`).
  `i :: S`: value `max (0 + 1) (rest)` (`simp only [linE, SExpr.evalI, degI]`), `max_le` with the induction hypothesis.
* `prodE_degI_le`: induction on `t` generalising `p`. `0`: `prodE lin 0 p = lin p`, bound `1 = 2^0`.
  `t+1`: value `v1 + v2` with `v1, v2 ≤ 2^t`, so `≤ 2^t + 2^t = 2^(t+1)` (`pow_succ`, `omega`).
* `sumE_degI_le`: induction on `l`: `[]` gives `0`; `θ :: l` gives `max (F θ) rest` (`max_le`).
* `ccExpr_degI_le`: `unfold ccExpr`; `sumE_degI_le` with `F θ = mul (const (wt θ)) (prodE ...)`, value
  `0 + v ≤ 2^d` by `prodE_degI_le` and `linE_degI_le` (`simp only [SExpr.evalI, degI, zero_add]`).
* `outDeg_pmCirc_le`: `unfold outDeg PmCirc ccsCirc`; `rw [toCirc_run]`; `exact ccExpr_degI_le ..`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A linear form has formal degree at most `1` (induction on the list of letters). -/
theorem linE_degI_le (a : ι → ℝ) (S : List ι) : (linE a S).evalI degI ≤ 1 := by
  induction S with
  | nil => simp [linE, SExpr.evalI, degI]
  | cons i S ih =>
    simp only [linE, SExpr.evalI, degI] at ih ⊢
    exact max_le (by simp) ih

theorem prodE_degI_le (lin : ℕ → SExpr ι) (hlin : ∀ c, (lin c).evalI degI ≤ 1) (t p : ℕ) :
    (prodE lin t p).evalI degI ≤ 2 ^ t := by
  induction t generalizing p with
  | zero => simpa [prodE] using hlin p
  | succ t ih =>
    have h1 := ih (2 * p)
    have h2 := ih (2 * p + 1)
    simp only [prodE, SExpr.evalI, degI] at h1 h2 ⊢
    rw [pow_succ]
    omega

theorem sumE_degI_le {Θ : Type*} (F : Θ → SExpr ι) (D : ℕ) (hF : ∀ θ, (F θ).evalI degI ≤ D) (l : List Θ) :
    (sumE F l).evalI degI ≤ D := by
  induction l with
  | nil => simp [sumE, SExpr.evalI, degI]
  | cons θ l ih =>
    simp only [sumE, SExpr.evalI, degI] at ih ⊢
    exact max_le (hF θ) ih

theorem ccExpr_degI_le {Θ : Type*} (l : List Θ) (wt : Θ → ℝ) (a : Θ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    (ccExpr l wt a addr d e).evalI degI ≤ 2 ^ d := by
  unfold ccExpr
  refine sumE_degI_le _ (2 ^ d) (fun θ => ?_) l
  simp only [SExpr.evalI, degI, zero_add]
  exact prodE_degI_le _ (fun c => linE_degI_le _ _) d 0

end General

theorem outDeg_pmCirc_le (a : ℝ) (m : ℕ) : outDeg (PmCirc a m) ≤ 2 ^ dSel a m := by
  unfold outDeg PmCirc ccsCirc
  rw [toCirc_run]
  exact ccExpr_degI_le _ _ _ _ _ _

end GwExponent.Algebra
