-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TdAbelForm

/-!
# TdAbelLim: Poisson mixtures of a nondecreasing bounded sequence are nondecreasing in the mean

* `td_abelT_tendsto`: for `0 ≤ a ≤ 1` and `μ ≥ 0`, `abelT a J μ → Σ' j poisW μ j · a j` as `J → ∞`;
* `td_poisMix_mono`: for nondecreasing `a` with `0 ≤ a ≤ 1`, `μ ↦ Σ' j poisW μ j · a j` is nondecreasing on `[0,∞)`.

This replaces the term-wise differentiation of the series (design notes, item 6): limits of monotone functions are monotone.

Proof plan.
* `td_abelT_tendsto`: rewrite with `td_abel_eq` (`funext`/`Filter.Tendsto.congr`). Summability of `p_j a_j`:
  `(GwQ1.summable_poisW μ).of_nonneg_of_le` (`0 ≤ p_j a_j ≤ p_j`, `GwQ1.poisW_nonneg hμ`). First part:
  `Summable.hasSum.tendsto_sum_nat` gives `Σ_{j<J} p_j a_j → Σ' p_j a_j`. Second part `a_J (1 - Σ_{j<J} p_j) → 0`:
  `1 - Σ_{j<J} p_j → 1 - 1 = 0` (`(GwQ1.hasSum_poisW μ).tendsto_sum_nat`, `tendsto_const_nhds.sub`), and
  `0 ≤ a_J (1 - Σ_{j<J} p_j) ≤ 1 - Σ_{j<J} p_j` (`1 - Σ_{j<J} p_j ≥ 0`: `sum_le_tsum` of the nonneg `p` with
  `tsum_poisW`; `mul_le_of_le_one_left`), so `squeeze_zero`. Combine with `Tendsto.add` and `add_zero`.
* `td_poisMix_mono`: `intro u hu v hv huv`; `le_of_tendsto_of_tendsto' (td_abelT_tendsto a h0 h1 u hu)
  (td_abelT_tendsto a h0 h1 v hv) (fun J => td_abelT_mono a ha J hu hv huv)`.

Checked (compiles given the two statements):
```
intro u hu v hv huv
exact le_of_tendsto_of_tendsto' (td_abelT_tendsto a h0 h1 u hu) (td_abelT_tendsto a h0 h1 v hv)
  (fun J => td_abelT_mono a ha J hu hv huv)
```
-/

open MeasureTheory Real Finset Filter Topology
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_abelT_tendsto (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) (μ : ℝ) (hμ : 0 ≤ μ) :
    Tendsto (fun J => abelT a J μ) atTop (𝓝 (∑' j, GwQ1.poisW μ j * a j)) := by
  have hp := GwQ1.poisW_nonneg hμ
  have hsum : Summable (fun j => GwQ1.poisW μ j * a j) :=
    (GwQ1.summable_poisW μ).of_nonneg_of_le (fun j => mul_nonneg (hp j) (h0 j))
      (fun j => mul_le_of_le_one_right (hp j) (h1 j))
  have hA : Tendsto (fun J => ∑ j ∈ range J, GwQ1.poisW μ j * a j) atTop
      (𝓝 (∑' j, GwQ1.poisW μ j * a j)) := hsum.hasSum.tendsto_sum_nat
  have hB : Tendsto (fun J => 1 - ∑ j ∈ range J, GwQ1.poisW μ j) atTop (𝓝 0) := by
    have := (GwQ1.hasSum_poisW μ).tendsto_sum_nat
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hnn : ∀ J, 0 ≤ 1 - ∑ j ∈ range J, GwQ1.poisW μ j := by
    intro J
    have := Summable.sum_le_tsum (range J) (fun j _ => hp j) (GwQ1.summable_poisW μ)
    rw [GwQ1.tsum_poisW] at this
    linarith
  have hC : Tendsto (fun J => a J * (1 - ∑ j ∈ range J, GwQ1.poisW μ j)) atTop (𝓝 0) :=
    squeeze_zero (fun J => mul_nonneg (h0 J) (hnn J))
      (fun J => mul_le_of_le_one_left (hnn J) (h1 J)) hB
  have := hA.add hC
  rw [add_zero] at this
  refine this.congr (fun J => ?_)
  rw [td_abel_eq]

theorem td_poisMix_mono (a : ℕ → ℝ) (ha : Monotone a) (h0 : ∀ j, 0 ≤ a j) (h1 : ∀ j, a j ≤ 1) :
    MonotoneOn (fun μ => ∑' j, GwQ1.poisW μ j * a j) (Set.Ici 0) := by
  intro u hu v hv huv
  exact le_of_tendsto_of_tendsto' (td_abelT_tendsto a h0 h1 u hu) (td_abelT_tendsto a h0 h1 v hv)
    (fun J => td_abelT_mono a ha J hu hv huv)

end GwPaper.Ct
