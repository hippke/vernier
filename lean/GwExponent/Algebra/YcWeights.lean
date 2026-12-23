-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcDefs

/-!
# Yc package `YcWeights`: the partition of unity subordinate to the classes

`ycCnt s Q x = ∑_{c ∈ s} 1_{Q c}(x)` and `ycW s Q c x = 1_{Q c}(x) / ycCnt s Q x` (`= 0` when the count is `0`).

Statements:
* `ycCnt_nonneg`; `ycCnt_ge_one`: `x ∈ Q c`, `c ∈ s` ⟹ `1 ≤ ycCnt s Q x`.
* `ycW_nonneg`, `ycW_le_one` (`0 ≤ w ≤ 1`, no hypothesis), `ycW_eq_zero` (`x ∉ Q c` ⟹ `w = 0`).
* `ycW_sum_one`: `x ∈ ⋃_{c∈s} Q c` ⟹ `∑_{c∈s} ycW s Q c x = 1`.
* `ycW_sum_zero`: `x ∉ ⋃_{c∈s} Q c` ⟹ `∑_{c∈s} ycW s Q c x = 0`.
* `ycW_measurable`: measurable if every `Q c` is.

Source: replaces `disjointed` of the architect's plan (step 1): the classes need not be disjoint, the kernels
`f_c = ycW c · f` sum to `f` on the covered set and `|f_c|² ≤ ycW c |f|²`.

Proof plan:
* `ycCnt_nonneg`: `Finset.sum_nonneg` with `Set.indicator_nonneg`. `ycCnt_ge_one`: `Finset.single_le_sum`
  (terms nonneg) at `c`, `Set.indicator_of_mem`.
* `ycW_nonneg`: `div_nonneg` (`Set.indicator_nonneg`, `ycCnt_nonneg`).
* `ycW_le_one`: by cases `x ∈ Q c`: if not, the numerator is `0`. If yes, `ycCnt s Q x` is a sum of `0/1` terms;
  either it is `0` (then `1/0 = 0 ≤ 1`, `div_zero`) or `≥ 1` (it is a natural number: `ycCnt = (card (s.filter ..) : ℝ)`
  via `Finset.sum_indicator_eq_sum_filter`, `Finset.sum_const`, `nsmul_one`; `Nat.one_le_cast`), then
  `div_le_one_of_le₀`.
* `ycW_eq_zero`: `Set.indicator_of_notMem`, `zero_div`.
* `ycW_sum_one`: `← Finset.sum_div`; numerator sum is `ycCnt s Q x` by definition; `ycCnt ≥ 1 > 0`
  (`Set.mem_iUnion₂` gives `c ∈ s` with `x ∈ Q c`, then `ycCnt_ge_one`), `div_self`.
* `ycW_sum_zero`: `Finset.sum_eq_zero`, each term `ycW_eq_zero` (`x ∉ Q c` for `c ∈ s` from `Set.mem_iUnion₂`).
* `ycW_measurable`: `(measurable_const.indicator (hQ c)).div (Finset.measurable_sum _ (fun c _ =>
  measurable_const.indicator (hQ c)))` (`Measurable.div` on `ℝ`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

variable {ι α : Type*}

/-- `ycCnt` is a natural number: the count of the pieces containing `x`. -/
private lemma ycCnt_natCast (s : Finset ι) (Q : ι → Set α) (x : α) :
    ∃ n : ℕ, ycCnt s Q x = n := by
  classical
  refine ⟨(s.filter (fun c => x ∈ Q c)).card, ?_⟩
  unfold ycCnt
  simp [Set.indicator_apply, Finset.sum_boole]

/-- The count is nonnegative: a sum of indicators. -/
theorem ycCnt_nonneg (s : Finset ι) (Q : ι → Set α) (x : α) : 0 ≤ ycCnt s Q x := by
  unfold ycCnt
  exact Finset.sum_nonneg (fun c _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)

/-- If `x ∈ Q c` with `c ∈ s`, the count at `x` is at least one. -/
theorem ycCnt_ge_one (s : Finset ι) (Q : ι → Set α) {c : ι} (hc : c ∈ s) {x : α} (hx : x ∈ Q c) :
    1 ≤ ycCnt s Q x := by
  unfold ycCnt
  calc (1 : ℝ) = (Q c).indicator (fun _ => (1 : ℝ)) x := by rw [Set.indicator_of_mem hx]
    _ ≤ ∑ c' ∈ s, (Q c').indicator (fun _ => (1 : ℝ)) x :=
        Finset.single_le_sum (fun c' _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x) hc

/-- The partition-of-unity weights are nonnegative. -/
theorem ycW_nonneg (s : Finset ι) (Q : ι → Set α) (c : ι) (x : α) : 0 ≤ ycW s Q c x := by
  unfold ycW
  exact div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x) (ycCnt_nonneg s Q x)

/-- The partition-of-unity weights are at most one (the count is a natural number, `0` or `≥ 1`). -/
theorem ycW_le_one (s : Finset ι) (Q : ι → Set α) (c : ι) (x : α) : ycW s Q c x ≤ 1 := by
  by_cases hx : x ∈ Q c
  · obtain ⟨n, hn⟩ := ycCnt_natCast s Q x
    unfold ycW
    rw [Set.indicator_of_mem hx, hn]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · simp [h0]
    · exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hpos) (Nat.cast_nonneg n)
  · unfold ycW
    rw [Set.indicator_of_notMem hx, zero_div]
    exact zero_le_one

/-- A weight vanishes off its piece. -/
theorem ycW_eq_zero (s : Finset ι) (Q : ι → Set α) (c : ι) {x : α} (hx : x ∉ Q c) : ycW s Q c x = 0 := by
  unfold ycW
  rw [Set.indicator_of_notMem hx, zero_div]

/-- On the union of the pieces the weights sum to one. -/
theorem ycW_sum_one (s : Finset ι) (Q : ι → Set α) {x : α} (hx : x ∈ ⋃ c ∈ s, Q c) :
    ∑ c ∈ s, ycW s Q c x = 1 := by
  obtain ⟨c0, hc0, hxc0⟩ := Set.mem_iUnion₂.mp hx
  have hpos : 0 < ycCnt s Q x := lt_of_lt_of_le one_pos (ycCnt_ge_one s Q hc0 hxc0)
  unfold ycW
  rw [← Finset.sum_div]
  show ycCnt s Q x / ycCnt s Q x = 1
  exact div_self hpos.ne'

/-- Off the union of the pieces all weights vanish. -/
theorem ycW_sum_zero (s : Finset ι) (Q : ι → Set α) {x : α} (hx : x ∉ ⋃ c ∈ s, Q c) :
    ∑ c ∈ s, ycW s Q c x = 0 := by
  apply Finset.sum_eq_zero
  intro c hc
  exact ycW_eq_zero s Q c (fun hxc => hx (Set.mem_iUnion₂.mpr ⟨c, hc, hxc⟩))

/-- The weights are measurable when the pieces are. -/
theorem ycW_measurable [MeasurableSpace α] (s : Finset ι) (Q : ι → Set α) (hQ : ∀ c, MeasurableSet (Q c))
    (c : ι) : Measurable (ycW s Q c) := by
  have hC : Measurable (fun x => ycCnt s Q x) :=
    Finset.measurable_sum s (fun c' _ => measurable_const.indicator (hQ c'))
  unfold ycW
  exact Measurable.div (measurable_const.indicator (hQ c)) hC

end GwExponent.Algebra
