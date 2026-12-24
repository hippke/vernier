-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcRuleT
import GwPaper.TcCellBox

/-!
# TcPad: the R2 padding contains every rule template of a source in the box (package of Tc, group Ct)

Statements (for `TfMain`'s bank hypothesis `hbank`):
* `tc_toSupp_le_sqrt`: `toSupp g ≤ √(5/4 · Σ g_i²)`: the support of `truncOct` is at most that of its covering ball
  (radius `√5/2`); the executor's R2 pad of a parity bank in direction `e_d` is `√(e_dᵀ gen (5/4) genᵀ e_d)`
  (`twins_bank.BankTile.pad`, `bank.c`), i.e. `√(5/4 Σ_e A_de²) ≥ toSupp (A d ·)`;
* `tc_pad_contains`: if `θ ∈ [blo, bhi]` and `pad_d ≥ toSupp (A d ·)`, the rule template
  `O + A (bccHom (cellIdx (A⁻¹(θ - O) - s)) + s)` lies in `[blo - pad, bhi + pad]` for EVERY shift `s` (so the bank
  of lattice points of the padded box contains the rule templates of all sources in the box).

Proof plans.
* `tc_toSupp_le_sqrt` (15-30 lines): `Real.le_sqrt` (both sides `≥ 0`, `tc_toSupp_nonneg`): show `toSupp g ^ 2 ≤
  5/4 Σ g_i²`. `unfold toSupp`; each of the six branches `|g_i| + |g_j|/2` has
  `(|g_i| + |g_j|/2)² ≤ 5/4 (g_i² + g_j²)` (difference `(|g_i|/2 - |g_j|)² ≥ 0`, `sq_abs`) `≤ 5/4 Σ g²`
  (`Fin.sum_univ_three`, `sq_nonneg`); combine with `max_le` after `pow_le_pow_left` / `sq_le_sq'`, or prove
  `toSupp g ≤ r` via `max_le` with `r = √(…)` and each branch by `Real.le_sqrt_of_sq_le` (`nlinarith`).
* `tc_pad_contains` (10-20 lines): rewrite with `tc_ruleT_eq` (`θ - A δ`, `δ = cellRep … ∈ F ⊆ truncOct` by
  `GwReach.cellRep_mem`); `|(A *ᵥ δ) d| ≤ toSupp (A d ·) ≤ pad d` (`tc_mulVec_supp`); `abs_le`, `hθ d`, `linarith`.
-/

open Matrix

namespace GwPaper.Ct

theorem tc_toSupp_le_sqrt (g : Fin 3 → ℝ) : toSupp g ≤ Real.sqrt (5 / 4 * ∑ i, g i ^ 2) := by
  rw [Fin.sum_univ_three]
  have br : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≤ g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 →
      |a| + |b| / 2 ≤ Real.sqrt (5 / 4 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2)) := by
    intro a b c h
    have h1 : (|a| + |b| / 2) ^ 2 ≤ 5 / 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg c, sq_abs a, sq_abs b, sq_nonneg (|a| / 2 - |b|)]
    have h2 : |a| + |b| / 2 ≤ Real.sqrt (5 / 4 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt h1)
    exact le_trans h2 (Real.sqrt_le_sqrt (by linarith))
  unfold toSupp
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le ?_ ?_)
  · exact br (g 0) (g 1) (g 2) (by linarith)
  · exact br (g 0) (g 2) (g 1) (by linarith)
  · exact br (g 1) (g 0) (g 2) (by linarith)
  · exact br (g 1) (g 2) (g 0) (by linarith)
  · exact br (g 2) (g 0) (g 1) (by linarith)
  · exact br (g 2) (g 1) (g 0) (by linarith)

theorem tc_pad_contains (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (hsub : F ⊆ truncOct) (s θ blo bhi pad : Fin 3 → ℝ)
    (hθ : ∀ d, θ d ∈ Set.Icc (blo d) (bhi d)) (hpad : ∀ d, toSupp (fun e => A d e) ≤ pad d) :
    ∀ d, (O + A *ᵥ (bccHom (GwReach.cellIdx hF (A⁻¹ *ᵥ (θ - O) - s)) + s)) d ∈
      Set.Icc (blo d - pad d) (bhi d + pad d) := by
  intro d
  rw [tc_ruleT_eq A hA O hF s θ]
  have hδ := GwReach.cellRep_mem hF (A⁻¹ *ᵥ (θ - O) - s)
  obtain ⟨h1a, h1b⟩ := abs_le.1 (tc_mulVec_supp A _ (hsub hδ) d)
  have h2 := hpad d
  obtain ⟨h3a, h3b⟩ := hθ d
  rw [Set.mem_Icc]
  simp only [Pi.sub_apply]
  constructor <;> linarith

end GwPaper.Ct
