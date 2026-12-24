-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TaPhaseCos
import PruneTree.Random

/-!
# Ta package `TaRetained`: the cos² and linear retained-power laws for `retPow`/`msPhase`

Statements (all over finite weighted samples, group weights `v`, sample weights `w`, `IsWeights`):
* `ta_retPow_nonneg`, `ta_msPhase_nonneg`: both functionals are `≥ 0`.
* `ta_wmean_min`: the weighted mean minimises the weighted mean square, `Σ w (X - X̄)² ≤ Σ w (X - c)²`.
* `ta_retained_cos2_core` (= `TaMain.ta_retained_cos2`): `msPhase ≤ m ≤ (π/2)²` ⟹ `retCos2 m ≤ retPow`.
* `ta_retained_lin_core` (= `TaMain.ta_retained_lin`): `msPhase ≤ m` ⟹ `retLin m ≤ retPow`.
Source: `vernier/retained.py` (laws `cos2/1`, `linear/1`); `PruneTree/PhaseCos.lean` (ported as `TaPhaseCos`),
`PruneTree.phase_loss` (`PruneTree/Random.lean`, this project).

## Proof plan
* `ta_retPow_nonneg`: `unfold retPow`; `Finset.sum_nonneg`; each term `v g * (C² + S²)` with `hw.1 g hg` and
  `add_nonneg (sq_nonneg _) (sq_nonneg _)` (`mul_nonneg`). `obtain ⟨hv, hv1, hw0, hw1⟩ := hw`.
* `ta_msPhase_nonneg`: same with `Finset.sum_nonneg`, `mul_nonneg (hw0 g hg i hi) (sq_nonneg _)`.
* `ta_wmean_min`: set `m := Σ j, w j * X j`. Pointwise `(X i - c)² = (X i - m)² + 2 (X i - m)(m - c) + (m - c)²`
  (`ring`). Sum: `Σ w (X-c)² = Σ w (X-m)² + 2 (m - c) (Σ w X - m Σ w) + (m - c)² Σ w`; with `h1 : Σ w = 1` the middle
  term is `2 (m-c)(m - m) = 0` and the last is `(m-c)² ≥ 0`. Lean: `have : Σ w (X-c)² = Σ w (X-m)² + (m-c)^2` via
  `simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, ...]` after rewriting the summand by
  `ring`; or: `Finset.sum_congr` to `w i * (X i - m)^2 + (2*(m-c)) * (w i * X i) - (2*(m-c)*m - (m-c)^2) * w i`,
  then `Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `← Finset.mul_sum`, `h1`; `nlinarith [sq_nonneg (m - c)]`.
  `hw` is not needed (keep it).
* `ta_retained_cos2_core`: `obtain ⟨hv, hv1, hw0, hw1⟩ := hw`; `unfold retCos2 retPow; rw [if_pos hm]`;
  `exact ta_phase_loss_cos_sqrt G s v w X c hv hv1 hw0 hw1 m hm hV` (the hypothesis `hV` is `msPhase ... ≤ m`, which
  is definitionally the sum in `ta_phase_loss_cos_sqrt`; use `simpa [msPhase] using hV` if needed).
* `ta_retained_lin_core`: `unfold retLin`; `max_le` of `ta_retPow_nonneg` and the main case
  `1 - m ≤ retPow`. Main case: for each group `PruneTree.phase_loss (s g) (w g) (X g) (hw0 g hg) (hw1 g hg)` gives
  `1 - P g ≤ Σ w (X - X̄)²`, then `ta_wmean_min` gives `≤ Σ w (X - c g)²`. Multiply by `v g ≥ 0` and sum:
  `Σ v (1 - P g) ≤ msPhase ≤ m`, and `Σ v (1 - P g) = 1 - retPow` by `hv1` (`Finset.sum_sub_distrib`,
  `Finset.mul_sum`, `mul_one`). Conclude by `linarith`.
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

theorem ta_retPow_nonneg (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ)
    (hw : IsWeights G s v w) : 0 ≤ retPow G s v w X := by
  obtain ⟨hv, _, _, _⟩ := hw
  unfold retPow
  exact Finset.sum_nonneg (fun g hg => mul_nonneg (hv g hg) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem ta_msPhase_nonneg (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (X : γ → ι → ℝ)
    (c : γ → ℝ) (hw : IsWeights G s v w) : 0 ≤ msPhase G s v w X c := by
  obtain ⟨hv, _, hw0, _⟩ := hw
  unfold msPhase
  exact Finset.sum_nonneg (fun g hg => mul_nonneg (hv g hg)
    (Finset.sum_nonneg (fun i hi => mul_nonneg (hw0 g hg i hi) (sq_nonneg _))))

theorem ta_wmean_min (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (c : ℝ) :
    ∑ i ∈ s, w i * (X i - ∑ j ∈ s, w j * X j) ^ 2 ≤ ∑ i ∈ s, w i * (X i - c) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ j ∈ s, w j * X j := ⟨_, rfl⟩
  rw [← hm]
  have key : ∀ i ∈ s, w i * (X i - c) ^ 2 = w i * (X i - m) ^ 2 + (2 * (m - c)) * (w i * X i)
      - (2 * (m - c) * m - (m - c) ^ 2) * w i := by
    intro i _
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, ← hm]
  nlinarith [sq_nonneg (m - c)]

theorem ta_retained_cos2_core (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (X : γ → ι → ℝ) (c : γ → ℝ) (hw : IsWeights G s v w) (m : ℝ) (hm : m ≤ (π / 2) ^ 2)
    (hV : msPhase G s v w X c ≤ m) :
    retCos2 m ≤ retPow G s v w X := by
  obtain ⟨hv, hv1, hw0, hw1⟩ := hw
  unfold retCos2 retPow
  rw [if_pos hm]
  exact ta_phase_loss_cos_sqrt G s v w X c hv hv1 hw0 hw1 m hm hV

theorem ta_retained_lin_core (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (X : γ → ι → ℝ) (c : γ → ℝ) (hw : IsWeights G s v w) (m : ℝ) (hV : msPhase G s v w X c ≤ m) :
    retLin m ≤ retPow G s v w X := by
  obtain ⟨hv, hv1, hw0, hw1⟩ := hw
  unfold retLin
  apply max_le
  · exact ta_retPow_nonneg G s v w X ⟨hv, hv1, hw0, hw1⟩
  · have hP : ∀ g ∈ G, 1 - ((∑ i ∈ s g, w g i * Real.cos (X g i)) ^ 2
        + (∑ i ∈ s g, w g i * Real.sin (X g i)) ^ 2) ≤ ∑ i ∈ s g, w g i * (X g i - c g) ^ 2 := by
      intro g hg
      exact le_trans (PruneTree.phase_loss (s g) (w g) (X g) (hw0 g hg) (hw1 g hg))
        (ta_wmean_min (s g) (w g) (X g) (hw0 g hg) (hw1 g hg) (c g))
    have hstep : ∑ g ∈ G, v g * (1 - ((∑ i ∈ s g, w g i * Real.cos (X g i)) ^ 2
        + (∑ i ∈ s g, w g i * Real.sin (X g i)) ^ 2)) ≤ msPhase G s v w X c := by
      unfold msPhase
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left (hP g hg) (hv g hg)
    have hid : ∑ g ∈ G, v g * (1 - ((∑ i ∈ s g, w g i * Real.cos (X g i)) ^ 2
        + (∑ i ∈ s g, w g i * Real.sin (X g i)) ^ 2)) = 1 - retPow G s v w X := by
      unfold retPow
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hv1]
    linarith

end GwPaper.Ct
