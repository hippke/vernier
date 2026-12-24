-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaGood

/-!
# Ca: the generic Gaussian series field — measurability and laws of linear combinations

Setting: `w : Θ → M → V4`, weight `ρ ≥ 0` summable, `|w θ m i| ≤ C_θ ρ m` (`hw`);
`caSerX w ρ θ ω = Σ_m ω_m • w θ m` on `caGood ρ`, `0` elsewhere; `μ = infinitePi N(0,1)`.

**Plan.**
* `ca_ser_summable`: on `caGood ρ`, `|ω m • w θ m i| ≤ C_θ ρ m |ω m|`, so the series is (absolutely) summable in
  `V4` (`Summable.of_norm_bounded`, `pi_norm_le_iff`), and its `i`-th coordinate is `Σ' m, ω m * w θ m i`
  (`tsum_apply`).
* `ca_ser_meas`: `Measurable.ite (ca_good_measurableSet ..)`; on the good set the tsum is the limit of partial sums
  over an exhausting finset sequence: `measurable_of_tendsto_metrizable` (or `Measurable.piecewise` with
  `stronglyMeasurable` limits); coordinates `measurable_pi_apply`.
* `ca_ser_lin_law`: a.e. (on the good set, `ca_good_ae`) the combination equals `Σ' m, c m * ω m` with
  `c m = Σ_{θ∈s} Σ_i a θ i * w θ m i` (`tsum_mul_left`, `Summable.tsum_finsetSum`-type swap), `|c m| ≤ C ρ m`;
  `Measure.map_congr` (`map_congr_ae`) and `ca_series_law`. About 150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

variable {M : Type*} [Countable M]

theorem ca_ser_summable (w : Θ → M → V4) (ρ : M → ℝ) (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m)
    (θ : Θ) {ω : M → ℝ} (hω : ω ∈ caGood ρ) (i : Fin 4) :
    Summable (fun m => ω m * w θ m i) ∧ caSerX w ρ θ ω i = ∑' m, ω m * w θ m i := by
  obtain ⟨C, hC⟩ := hw θ
  have hsum : ∀ j : Fin 4, Summable (fun m => ω m * w θ m j) := by
    intro j
    refine Summable.of_norm_bounded (g := fun m => C * (ρ m * |ω m|)) (hω.mul_left C) ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul]
    have := hC m j
    calc |ω m| * |w θ m j| ≤ |ω m| * (C * ρ m) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = C * (ρ m * |ω m|) := by ring
  refine ⟨hsum i, ?_⟩
  have hV : Summable (fun m => ω m • w θ m) :=
    Pi.summable.2 fun j => by simpa [Pi.smul_apply, smul_eq_mul] using hsum j
  unfold caSerX
  rw [if_pos hω, Pi.tsum_apply hV]
  simp [Pi.smul_apply, smul_eq_mul]

theorem ca_ser_meas (w : Θ → M → V4) (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (θ : Θ) : Measurable (caSerX w ρ θ) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat M
  let F : ℕ → Finset M := fun n => (Finset.range n).preimage e (he.injOn)
  have hF : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone ?_ ?_
    · intro a b hab m hm
      simp only [F, Finset.mem_preimage, Finset.mem_range] at hm ⊢
      omega
    · intro m
      exact ⟨e m + 1, by simp [F]⟩
  have hgood := ca_good_measurableSet ρ hρ0
  let T : ℕ → (M → ℝ) → V4 := fun n ω => if ω ∈ caGood ρ then ∑ m ∈ F n, ω m • w θ m else 0
  have hT : ∀ n, Measurable (T n) := by
    intro n
    refine Measurable.ite hgood ?_ measurable_const
    refine Finset.measurable_sum _ fun m _ => ?_
    exact (measurable_pi_apply m).smul_const _
  refine measurable_of_tendsto_metrizable hT ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ caGood ρ
  · have hV : Summable (fun m => ω m • w θ m) :=
      Pi.summable.2 fun j => by
        simpa [Pi.smul_apply, smul_eq_mul] using (ca_ser_summable w ρ hw θ hω j).1
    have h2 : Tendsto (fun n => ∑ m ∈ F n, ω m • w θ m) atTop (𝓝 (∑' m, ω m • w θ m)) :=
      hV.hasSum.comp hF
    have : (fun n => T n ω) = fun n => ∑ m ∈ F n, ω m • w θ m := by
      funext n; simp [T, hω]
    rw [this]
    unfold caSerX
    rw [if_pos hω]
    exact h2
  · have : (fun n => T n ω) = fun _ => (0 : V4) := by
      funext n; simp [T, hω]
    rw [this]
    unfold caSerX
    rw [if_neg hω]
    exact tendsto_const_nhds

theorem ca_ser_lin_law (w : Θ → M → V4) (ρ : M → ℝ) (hρ0 : ∀ m, 0 ≤ ρ m) (hρ : Summable ρ)
    (hw : ∀ θ, ∃ C, ∀ m i, |w θ m i| ≤ C * ρ m) (s : Finset Θ) (a : Θ → V4) :
    (Measure.infinitePi fun _ : M => gaussianReal 0 1).map
        (fun ω => ∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i) =
      gaussianReal 0 (∑' m, (∑ θ ∈ s, ∑ i, a θ i * w θ m i) ^ 2).toNNReal := by
  classical
  have hw' := hw
  choose C hC using hw
  set c : M → ℝ := fun m => ∑ θ ∈ s, ∑ i, a θ i * w θ m i with hc
  have hcs : Summable fun m => |c m| := by
    refine Summable.of_norm_bounded (g := fun m => (∑ θ ∈ s, ∑ i, |a θ i| * C θ) * ρ m)
      (hρ.mul_left _) ?_
    intro m
    rw [Real.norm_eq_abs, abs_abs]
    simp only [hc]
    calc |∑ θ ∈ s, ∑ i, a θ i * w θ m i|
        ≤ ∑ θ ∈ s, |∑ i, a θ i * w θ m i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ θ ∈ s, ∑ i, |a θ i * w θ m i| :=
          Finset.sum_le_sum fun θ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ θ ∈ s, ∑ i, |a θ i| * (C θ * ρ m) :=
          Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hC θ m i) (abs_nonneg _)
      _ = (∑ θ ∈ s, ∑ i, |a θ i| * C θ) * ρ m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  rw [← ca_series_law c hcs]
  refine Measure.map_congr ?_
  filter_upwards [ca_good_ae ρ hρ0 hρ] with ω hω
  have hs : ∀ θ i, Summable (fun m => ω m * w θ m i) := fun θ i =>
    (ca_ser_summable w ρ hw' θ hω i).1
  have hsc : ∀ θ ∈ s, ∀ i, Summable (fun m => a θ i * (ω m * w θ m i)) :=
    fun θ _ i => (hs θ i).mul_left _
  have h1 : ∀ θ ∈ s, Summable (fun m => ∑ i, a θ i * (ω m * w θ m i)) :=
    fun θ hθ => summable_sum fun i _ => hsc θ hθ i
  have step : ∑ θ ∈ s, ∑ i, a θ i * caSerX w ρ θ ω i
      = ∑ θ ∈ s, ∑ i, ∑' m, a θ i * (ω m * w θ m i) := by
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
    rw [(ca_ser_summable w ρ hw' θ hω i).2, tsum_mul_left]
  rw [step]
  have step2 : ∀ θ ∈ s, ∑ i, ∑' m, a θ i * (ω m * w θ m i)
      = ∑' m, ∑ i, a θ i * (ω m * w θ m i) := by
    intro θ hθ
    rw [Summable.tsum_finsetSum (fun i _ => hsc θ hθ i)]
  rw [Finset.sum_congr rfl step2, ← Summable.tsum_finsetSum h1]
  refine tsum_congr fun m => ?_
  simp only [hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end GwPaper.Cr
