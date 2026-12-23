-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs

/-!
# Weight splitting and orthogonality of weight spaces (package `TorusOrth`)

Source: DEBORDER.md sect. 1 ("`H = ⊕_q H^{(q)}` is an orthogonal direct sum, `λ(δ)^{⊗j}` acts on `H^{(q)}` by `δ^q`")
and the proof of Thm 2 (b) ("By orthogonality `‖P_j(δ)‖² = ∑_q δ^{2q} ‖P^{(q)}‖² ≥ δ^{2q} ‖P^{(q)}‖²`").

Statements.
* `torus_wt_le`: if `j · ω i ≤ Q` for every letter, every word of length `j` has weight `≤ Q` (Thm 2: `q_max = j_hi ω_max`).
* `torus_split`: if every word has weight `≤ Q`, then `λ(δ)^{⊗j} T = ∑_{q ≤ Q} δ^q T^{(q)}` (pointwise).
* `torus_orth`: `δ^q ‖T^{(q)}‖ ≤ ‖λ(δ)^{⊗j} T‖` for `δ ≥ 0` (orthogonality).
* `torus_tNorm_eq_zero`: `‖T‖ = 0` implies `T = 0`.

Proof plan.
* `wt_le`: `j · wt ω univ w = ∑_k j · ω (w k) ≤ ∑_k Q = j · Q` (`Finset.mul_sum`, `Finset.sum_le_sum`,
  `Finset.sum_const`, `card_univ`, `Fintype.card_fin`); for `j = 0` the weight is `0` (empty sum); for `j ≥ 1` cancel
  (`Nat.le_of_mul_le_mul_left`).
* `split`: `Finset.sum_eq_single (wt ω univ w)` (`mem_range` from the bound); `wtComp`, `scaleT`, `if_pos`/`if_neg`.
* `orth`: square both sides (`Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`/`Real.sqrt_sq` with `pow_nonneg`):
  `δ^{2q} ∑_w (T^{(q)} w)² = ∑_w (δ^q T^{(q)} w)²` and termwise `(δ^q T^{(q)} w)² ≤ (δ^{wt w} T w)²`
  (equal if `wt w = q`, else `0 ≤ square`). `tNorm`, `tNormSq`, `Finset.mul_sum`, `Finset.sum_le_sum`, `mul_pow`, `pow_mul`.
  Final: `δ^q √a = √(δ^{2q} a)` (`Real.sqrt_mul'`, `Real.sqrt_sq`).
* `tNorm_eq_zero`: `Real.sqrt_eq_zero'`, `Finset.sum_eq_zero_iff_of_nonneg` (`sq_nonneg`), `pow_eq_zero_iff`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem torus_wt_le (ω : ι → ℕ) {Q : ℕ} (hQ : ∀ i, j * ω i ≤ Q) (w : Fin j → ι) : wt ω univ w ≤ Q := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [wt]
  · have h1 : j * wt ω univ w ≤ j * Q := by
      unfold wt
      rw [Finset.mul_sum]
      calc ∑ k : Fin j, j * ω (w k) ≤ ∑ _k : Fin j, Q := Finset.sum_le_sum (fun k _ => hQ (w k))
        _ = j * Q := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_left h1 hj

theorem torus_split (ω : ι → ℕ) {Q : ℕ} (hQ : ∀ w : Fin j → ι, wt ω univ w ≤ Q) (δ : ℝ)
    (T : (Fin j → ι) → ℝ) (w : Fin j → ι) :
    scaleT ω δ T w = ∑ q ∈ range (Q + 1), δ ^ q * wtComp ω q T w := by
  have hmem : wt ω univ w ∈ range (Q + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hQ w))
  rw [Finset.sum_eq_single (wt ω univ w)]
  · simp [scaleT, wtComp]
  · intro q _ hq
    simp [wtComp, Ne.symm hq]
  · intro h
    exact absurd hmem h

theorem torus_orth (ω : ι → ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (q : ℕ) (T : (Fin j → ι) → ℝ) :
    δ ^ q * tNorm (wtComp ω q T) ≤ tNorm (scaleT ω δ T) := by
  -- Pointwise: the weight-`q` part of `δ^q T` is dominated by the rescaled tensor.
  have pt : ∀ w : Fin j → ι, (δ ^ q * wtComp ω q T w) ^ 2 ≤ (scaleT ω δ T w) ^ 2 := by
    intro w
    by_cases h : wt ω univ w = q
    · simp [wtComp, scaleT, h]
    · have h0 : δ ^ q * wtComp ω q T w = 0 := by simp [wtComp, h]
      calc (δ ^ q * wtComp ω q T w) ^ 2 = 0 := by rw [h0]; ring
        _ ≤ _ := sq_nonneg _
  have key : tNormSq (fun w => δ ^ q * wtComp ω q T w) ≤ tNormSq (scaleT ω δ T) := by
    unfold tNormSq
    exact Finset.sum_le_sum (fun w _ => pt w)
  have hL : tNormSq (fun w => δ ^ q * wtComp ω q T w) = (δ ^ q) ^ 2 * tNormSq (wtComp ω q T) := by
    unfold tNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    ring
  have h1 : δ ^ q * tNorm (wtComp ω q T) = Real.sqrt ((δ ^ q) ^ 2 * tNormSq (wtComp ω q T)) := by
    unfold tNorm
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hδ q)]
  rw [h1]
  unfold tNorm
  apply Real.sqrt_le_sqrt
  rw [← hL]
  exact key

theorem torus_tNorm_eq_zero {T : (Fin j → ι) → ℝ} (hT : tNorm T = 0) : ∀ w, T w = 0 := by
  intro w
  have h0 : tNormSq T = 0 := by
    have hnn : 0 ≤ tNormSq T := Finset.sum_nonneg (fun w _ => sq_nonneg _)
    unfold tNorm at hT
    rw [Real.sqrt_eq_zero'] at hT
    linarith
  unfold tNormSq at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)] at h0
  exact (pow_eq_zero_iff two_ne_zero).mp (h0 w (Finset.mem_univ w))

end GwExponent.Algebra
