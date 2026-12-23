-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RspThmE
import GwExponent.Algebra.RspTensor8
import GwExponent.Algebra.LevMarkov

/-!
# Thm E (b): the cell of a form piece is small (package `RspCell`)

Source: `RESPFORM.md` sect. 2.3, Thm E (b).
For a form piece (`RspFormPiece e f`, `e` orthonormal, `r` forms), `FrameBound μ 8 K8`, `τ > 0`:
  `P_θ(τ² Var₀ f < shift²) ≤ r⁸ K8 / log(1 + τ²)⁸`
(the notes' `C_0 h¹⁶ r⁸ / (N ln(1+τ²)⁸)` with `K8 = C_0 h¹⁶/N`). The strict event makes `Var₀ f = 0` harmless (empty event).

Proof plan. `L = log(1 + τ²) > 0` (`Real.log_pos`, `τ² > 0`).
1. The event is contained in `univ.filter (fun θ => L ^ 8 ≤ rspFormSq e (μ θ) ^ 8)`: from `rsp_thmE_level` get `L < s`,
   then `pow_le_pow_left₀ hL.le (le_of_lt _) 8`.
2. `lmass` is monotone under `⊆` (unfold `lmass`; `div_le_div_of_nonneg_right`, `Finset.card_le_card`, `Nat.cast_le`).
3. `lev_lmass_filter_le` with `X θ = rspFormSq e (μ θ) ^ 8` (nonneg: `pow_nonneg (rsp_formSq_nonneg _ _)`), threshold `L ^ 8 > 0`.
4. `rsp_formSq_moment8 μ he hF` and `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem rsp_cell_mass (μ : Θ → ι → ℝ) {r : ℕ} {e : Fin r → ι → ℝ} (he : RspOrtho e) {f : (ι → Bool) → ℝ}
    (hf : RspFormPiece e f) {K8 : ℝ} (hF : FrameBound μ 8 K8) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift μ f θ ^ 2)) ≤
      (r : ℝ) ^ 8 * K8 / Real.log (1 + τ ^ 2) ^ 8 := by
  have hτ2 : 0 < τ ^ 2 := pow_pos hτ 2
  have hL : 0 < Real.log (1 + τ ^ 2) := Real.log_pos (by linarith)
  -- the event is contained in the level set of `rspFormSq e (μ θ) ^ 8` at `L ^ 8`
  have hsub : univ.filter (fun θ => τ ^ 2 * nullVar f < shift μ f θ ^ 2) ⊆
      univ.filter (fun θ => Real.log (1 + τ ^ 2) ^ 8 ≤ rspFormSq e (μ θ) ^ 8) := by
    intro θ hθ
    rw [Finset.mem_filter] at hθ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    exact pow_le_pow_left₀ hL.le (rsp_thmE_level μ he hf θ hθ.2).le 8
  have hmono : lmass (univ.filter (fun θ => τ ^ 2 * nullVar f < shift μ f θ ^ 2)) ≤
      lmass (univ.filter (fun θ => Real.log (1 + τ ^ 2) ^ 8 ≤ rspFormSq e (μ θ) ^ 8)) := by
    unfold lmass
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  refine hmono.trans ((lev_lmass_filter_le (X := fun θ => rspFormSq e (μ θ) ^ 8)
    (fun θ => pow_nonneg (rsp_formSq_nonneg _ _) 8) (pow_pos hL 8)).trans ?_)
  exact div_le_div_of_nonneg_right (rsp_formSq_moment8 μ he hF) (pow_pos hL 8).le

end GwExponent.Algebra
