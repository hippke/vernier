-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CgDefs

/-!
# CgLimsup: from "for every ε > 0" to the limsup (generic, in ℝ≥0∞)

If `C ≤ Σ_i c_i · a_i(ε)` for every `ε > 0` with finite weights `c_i`, then `C ≤ Σ_i c_i · limsup_{ε→0+} a_i(ε)`.

## Proof plan
1. `C ≤ limsup (fun ε => Σ_i c_i a_i ε) (𝓝[>] 0)`: the bound holds eventually (`self_mem_nhdsWithin`: `∀ᶠ ε in 𝓝[>] 0, 0 < ε`),
   and `𝓝[>] (0:ℝ)` is `NeBot` (instance); `Filter.le_limsup_of_le`-type lemma, or `liminf_le_limsup` after
   `le_liminf_of_le` (ℝ≥0∞ is a complete lattice, boundedness is automatic: `isBoundedDefault`).
2. `limsup (Σ_i f_i) ≤ Σ_i limsup f_i`: induction over `Finset.univ` (`Finset.induction_on`), using `limsup_add_le`
   (Mathlib/Topology/Algebra/Order/LiminfLimsup.lean; general ordered topological monoid version; the `ENNReal.limsup_add_le`
   of Mathlib/Order/Filter/ENNReal.lean needs `CountableInterFilter`, which `𝓝[>] 0` is not) and `limsup_const` for the base case.
3. `limsup (c_i * a_i) = c_i * limsup a_i`: `ENNReal.limsup_const_mul_of_ne_top (hc i)`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- `limsup (u + v) ≤ limsup u + limsup v` in `ℝ≥0∞` for an arbitrary filter. -/
private lemma cglimsup_add_le {α : Type*} {f : Filter α} (u v : α → ℝ≥0∞) :
    limsup (fun x => u x + v x) f ≤ limsup u f + limsup v f := by
  rw [limsup_le_iff]
  intro y hy
  have hA : limsup u f < ⊤ := lt_of_le_of_lt le_self_add (hy.trans_le le_top)
  have hB : limsup v f < ⊤ := lt_of_le_of_lt le_add_self (hy.trans_le le_top)
  have : (𝓝[>] (limsup u f)).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hA⟩
  have : (𝓝[>] (limsup v f)).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, hB⟩
  obtain ⟨a, haA, haB⟩ : ∃ a, limsup u f < a ∧ a + limsup v f < y := by
    have h1 : ∀ᶠ a in 𝓝[>] (limsup u f), a + limsup v f < y :=
      nhdsWithin_le_nhds (((show Continuous fun a : ℝ≥0∞ => a + limsup v f from continuous_id.add continuous_const).tendsto (limsup u f)).eventually
        (gt_mem_nhds hy))
    exact ((eventually_mem_nhdsWithin).and h1).exists
  obtain ⟨b, hbB, hab⟩ : ∃ b, limsup v f < b ∧ a + b < y := by
    have h1 : ∀ᶠ b in 𝓝[>] (limsup v f), a + b < y :=
      nhdsWithin_le_nhds (((show Continuous fun b : ℝ≥0∞ => a + b from continuous_const.add continuous_id).tendsto (limsup v f)).eventually
        (gt_mem_nhds haB))
    exact ((eventually_mem_nhdsWithin).and h1).exists
  filter_upwards [eventually_lt_of_limsup_lt haA, eventually_lt_of_limsup_lt hbB] with x hx1 hx2
  exact (ENNReal.add_lt_add hx1 hx2).trans hab

theorem cg_le_sum_limsup {ι : Type*} [Fintype ι] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤) (a : ι → ℝ → ℝ≥0∞)
    {C : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → C ≤ ∑ i, c i * a i ε) :
    C ≤ ∑ i, c i * limsup (a i) (𝓝[>] 0) := by
  classical
  have key : ∀ s : Finset ι, limsup (fun ε => ∑ i ∈ s, c i * a i ε) (𝓝[>] (0:ℝ))
      ≤ ∑ i ∈ s, limsup (fun ε => c i * a i ε) (𝓝[>] (0:ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [limsup_const]
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have h3 := cglimsup_add_le (f := 𝓝[>] (0:ℝ)) (fun ε => c j * a j ε)
        (fun ε => ∑ i ∈ s, c i * a i ε)
      exact h3.trans (add_le_add_right ih _)
  have h2 : C ≤ limsup (fun ε => ∑ i, c i * a i ε) (𝓝[>] (0:ℝ)) := by
    apply Filter.le_limsup_of_frequently_le
    · exact (Filter.Eventually.frequently (by
        filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε))
    · exact isBoundedUnder_of ⟨⊤, fun _ => le_top⟩
  refine h2.trans ((key Finset.univ).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ENNReal.limsup_const_mul_of_ne_top (hc i)

end GwPaper.Cr
