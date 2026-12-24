-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdDefs

/-!
# TdAbelForm: the truncated Abel form of a Poisson mixture and its monotonicity in the mean

For a sequence `a` and `p_j = poisW μ j`:
* `td_abel_eq`: `abelT a J μ = Σ_{j<J} p_j a_j + a_J (1 - Σ_{j<J} p_j)` (summation by parts);
* `td_abelT_mono`: for nondecreasing `a`, `μ ↦ abelT a J μ` is nondecreasing on `[0, ∞)`.

Source: `GwQ1.Bnd_eq`, `GwQ1.Bnd_monotoneOn` (GwQ1/Noncentral.lean) are the case `a_j = chiSf (j+1) t` up to an index
shift; copy their proofs with a generic `a`.

Proof plan.
* `td_abel_eq`: induction on `J`. `J = 0`: `simp [abelT]`. Step: `abelT a (J+1) μ = abelT a J μ + (a (J+1) - a J) *
  (1 - Σ_{i<J+1} p_i)` (`simp only [abelT]; rw [Finset.sum_range_succ]; ring`), then `ih`,
  `Finset.sum_range_succ` on both finite sums, `ring` (the identity is
  `p_J a_J + a_{J+1}(1 - Σ_{≤J}) - a_J (1 - Σ_{<J}) = (a_{J+1} - a_J)(1 - Σ_{≤J})`).
* `td_abelT_mono`: `intro u hu v hv huv; unfold abelT`; `add_le_add_left`, `Finset.sum_le_sum`; for each `j`:
  `0 ≤ a (j+1) - a j` (`ha (Nat.le_succ j)`), and `Σ_{i ≤ j} poisW v i ≤ Σ_{i ≤ j} poisW u i`, because
  `Σ_{i<j+1} poisW μ i = GwQ1.chiSf j (2 * μ)` (`GwQ1.chiSf_eq_sum_poisW j (2 * μ)` with `2 * μ / 2 = μ` by
  `mul_div_cancel_left₀` / `ring_nf`) and `GwQ1.chiSf_antitoneOn j` at `2u ≤ 2v` (both in `Ici 0`); then
  `mul_le_mul_of_nonneg_left (sub_le_sub_left _ 1) hd`.
-/

open MeasureTheory Real Finset
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_abel_eq (a : ℕ → ℝ) (J : ℕ) (μ : ℝ) :
    abelT a J μ = ∑ j ∈ range J, GwQ1.poisW μ j * a j
      + a J * (1 - ∑ j ∈ range J, GwQ1.poisW μ j) := by
  induction J with
  | zero => simp [abelT]
  | succ J ih =>
    have h : abelT a (J + 1) μ = abelT a J μ
        + (a (J + 1) - a J) * (1 - ∑ i ∈ range (J + 1), GwQ1.poisW μ i) := by
      simp only [abelT]
      rw [Finset.sum_range_succ]
      ring
    rw [h, ih]
    simp only [Finset.sum_range_succ]
    ring

theorem td_abelT_mono (a : ℕ → ℝ) (ha : Monotone a) (J : ℕ) :
    MonotoneOn (abelT a J) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu' : (0 : ℝ) ≤ u := Set.mem_Ici.1 hu
  have hv' : (0 : ℝ) ≤ v := Set.mem_Ici.1 hv
  unfold abelT
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hd : 0 ≤ a (j + 1) - a j := sub_nonneg.2 (ha (Nat.le_succ j))
  have key : ∀ μ : ℝ, ∑ i ∈ range (j + 1), GwQ1.poisW μ i = GwQ1.chiSf j (2 * μ) := by
    intro μ
    rw [GwQ1.chiSf_eq_sum_poisW]
    have h2 : 2 * μ / 2 = μ := by ring
    rw [h2]
  have hS : ∑ i ∈ range (j + 1), GwQ1.poisW v i ≤ ∑ i ∈ range (j + 1), GwQ1.poisW u i := by
    rw [key v, key u]
    exact GwQ1.chiSf_antitoneOn j (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
      (by linarith)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hS 1) hd

end GwPaper.Ct
