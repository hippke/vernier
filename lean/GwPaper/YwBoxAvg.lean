-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the box average is the average over cell offsets of lattice averages (package)

For a bounded measurable `F` on `ℝ³` and `m ≥ 1`: the uniform average of `F` over `boxM m = [0,m)×[0,m²)×[0,m³)`
equals the average over the offset `δ ∈ [0,1)³` of the lattice average `(1/m⁶) ∑_θ F(θ + δ)`; hence some offset
`δ ∈ [0,1)³` has lattice average at least the box average.

Proof plan. `boxM m` is the disjoint union of the translates `labelR θ +ᵥ cell`, `θ ∈ Label m` (integer parts:
`Int.floor`/`Nat.floor` of the coordinates; `Fin` bounds from the box). Volumes: `volume (boxM m) = m·m²·m³`
(`Real.volume_Ico`, `Measure.volume_eq_prod`, `Measure.prod_prod`), `volume cell = 1`, `card (Label m) = m⁶`
(`Fintype.card_prod`, `Fintype.card_fin`). Integral: `integral_finset_biUnion` (`setIntegral` over a finite
disjoint union) and translation invariance `MeasureTheory.setIntegral_map`/`measure_preimage_add`
(`integral_add_right_eq_self` restricted to `cell`); `setAverage_eq`, `Finset.sum_div`, `integral_finset_sum`.
Existence: if `G(δ) < c` for all `δ ∈ cell` with `c = ⨍_box F`, then `⨍_cell G < c` (`setAverage` of a function
strictly below `c` on a set of positive finite measure: `MeasureTheory.setIntegral_lt_setIntegral`-type lemma or
`exists_not_mem_null_le_integral`/`MeasureTheory.exists_le_setAverage`), contradiction. Integrability: bounded
measurable on finite-measure sets (`Measure.integrableOn_of_bounded`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

/-- The translate `labelR θ + cell`. -/
private noncomputable def ywS {m : ℕ} (θ : Label m) : Set (ℝ × ℝ × ℝ) :=
  (fun δ => labelR θ + δ) '' cell

private lemma yw_mem_cell (δ : ℝ × ℝ × ℝ) :
    δ ∈ cell ↔ (0 ≤ δ.1 ∧ δ.1 < 1) ∧ (0 ≤ δ.2.1 ∧ δ.2.1 < 1) ∧ (0 ≤ δ.2.2 ∧ δ.2.2 < 1) := by
  simp [cell, Set.mem_prod]

private lemma yw_cell_meas : MeasurableSet cell := by
  unfold cell
  exact measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico)

private lemma yw_S_meas {m : ℕ} (θ : Label m) : MeasurableSet (ywS θ) := by
  unfold ywS
  exact ((MeasurableEquiv.addLeft (labelR θ)).measurableEmbedding.measurableSet_image).2 yw_cell_meas

private lemma yw_cell_vol : volume cell = 1 := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ico]

private lemma yw_box_vol (m : ℕ) : volume (boxM m) = ENNReal.ofReal ((m : ℝ) ^ 6) := by
  unfold boxM
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ico, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma yw_floor_one (k : ℕ) (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) : ⌊(k : ℝ) + d⌋₊ = k := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

private lemma yw_S_floor {m : ℕ} (θ : Label m) (x : ℝ × ℝ × ℝ) (hx : x ∈ ywS θ) :
    ⌊x.1⌋₊ = (θ.1 : ℕ) ∧ ⌊x.2.1⌋₊ = (θ.2.1 : ℕ) ∧ ⌊x.2.2⌋₊ = (θ.2.2 : ℕ) := by
  obtain ⟨δ, hδ, rfl⟩ := hx
  rw [yw_mem_cell] at hδ
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hδ
  refine ⟨?_, ?_, ?_⟩
  · exact yw_floor_one _ _ a0 a1
  · exact yw_floor_one _ _ b0 b1
  · exact yw_floor_one _ _ c0 c1

private lemma yw_S_disj {m : ℕ} :
    Set.Pairwise ((↑(Finset.univ : Finset (Label m)) : Set (Label m))) (Function.onFun Disjoint ywS) := by
  intro θ _ θ' _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  apply hne
  obtain ⟨h1, h2, h3⟩ := yw_S_floor θ x hx
  obtain ⟨h1', h2', h3'⟩ := yw_S_floor θ' x hx'
  have e1 : (θ.1 : ℕ) = θ'.1 := h1.symm.trans h1'
  have e2 : (θ.2.1 : ℕ) = θ'.2.1 := h2.symm.trans h2'
  have e3 : (θ.2.2 : ℕ) = θ'.2.2 := h3.symm.trans h3'
  exact Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Fin.ext e3))

private lemma yw_floor_lt (N : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) (N : ℝ)) : ⌊x⌋₊ < N := by
  rw [Nat.floor_lt hx.1]; exact hx.2

private lemma yw_S_sub {m : ℕ} (θ : Label m) : ywS θ ⊆ boxM m := by
  rintro _ ⟨δ, hδ, rfl⟩
  rw [yw_mem_cell] at hδ
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hδ
  have h1 : ((θ.1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast θ.1.isLt
  have h2 : ((θ.2.1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by exact_mod_cast θ.2.1.isLt
  have h3 : ((θ.2.2 : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by exact_mod_cast θ.2.2.isLt
  simp only [boxM, labelR, Set.mem_prod, Set.mem_Ico, Prod.fst_add, Prod.snd_add]
  refine ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩⟩

private lemma yw_box_eq (m : ℕ) : boxM m = ⋃ θ ∈ (Finset.univ : Finset (Label m)), ywS θ := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [boxM, Set.mem_prod, Set.mem_Ico] at hx
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := hx
    have h1 : ⌊x.1⌋₊ < m := yw_floor_lt m x.1 ⟨a0, a1⟩
    have h2 : ⌊x.2.1⌋₊ < m ^ 2 := yw_floor_lt (m ^ 2) x.2.1 ⟨b0, by exact_mod_cast b1⟩
    have h3 : ⌊x.2.2⌋₊ < m ^ 3 := yw_floor_lt (m ^ 3) x.2.2 ⟨c0, by exact_mod_cast c1⟩
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    refine ⟨(⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩), x - labelR (⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩), ?_, by simp⟩
    rw [yw_mem_cell]
    simp only [labelR, Prod.fst_sub, Prod.snd_sub, sub_nonneg, sub_lt_iff_lt_add]
    refine ⟨⟨Nat.floor_le a0, ?_⟩, ⟨Nat.floor_le b0, ?_⟩, ⟨Nat.floor_le c0, ?_⟩⟩
    · linarith [Nat.lt_floor_add_one x.1]
    · linarith [Nat.lt_floor_add_one x.2.1]
    · linarith [Nat.lt_floor_add_one x.2.2]
  · intro x hx
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion] at hx
    obtain ⟨θ, hθ⟩ := hx
    exact yw_S_sub θ hθ

private lemma yw_S_int {m : ℕ} (θ : Label m) (F : ℝ × ℝ × ℝ → ℝ) :
    ∫ x in ywS θ, F x = ∫ δ in cell, F (labelR θ + δ) := by
  unfold ywS
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact (measurePreserving_add_left (volume : Measure (ℝ × ℝ × ℝ)) (labelR θ)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (labelR θ)).measurableEmbedding F cell

private lemma yw_int_on {F : ℝ × ℝ × ℝ → ℝ} (hF : Measurable F) (hb : ∃ C, ∀ θ, |F θ| ≤ C)
    {s : Set (ℝ × ℝ × ℝ)} (hs : volume s ≠ ⊤) : IntegrableOn F s := by
  obtain ⟨C, hC⟩ := hb
  exact Measure.integrableOn_of_bounded hs hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

private lemma yw_shift_meas {m : ℕ} (θ : Label m) {F : ℝ × ℝ × ℝ → ℝ} (hF : Measurable F) :
    Measurable (fun δ => F (labelR θ + δ)) := hF.comp (measurable_const_add _)

private lemma yw_G_int {m : ℕ} (F : ℝ × ℝ × ℝ → ℝ) (hF : Measurable F) (hb : ∃ C, ∀ θ, |F θ| ≤ C) :
    IntegrableOn (fun δ => (∑ θ : Label m, F (labelR θ + δ)) / (Fintype.card (Label m) : ℝ)) cell := by
  have hv : volume cell ≠ ⊤ := by rw [yw_cell_vol]; exact ENNReal.one_ne_top
  refine Integrable.div_const ?_ _
  refine integrable_finsetSum _ fun θ _ => ?_
  obtain ⟨C, hC⟩ := hb
  exact yw_int_on (yw_shift_meas θ hF) ⟨C, fun δ => hC _⟩ hv

private lemma yw_card (m : ℕ) : (Fintype.card (Label m) : ℝ) = (m : ℝ) ^ 6 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem yw_box_cells (m : ℕ) (hm : 1 ≤ m) (F : ℝ × ℝ × ℝ → ℝ) (hF : Measurable F) (hb : ∃ C, ∀ θ, |F θ| ≤ C) :
    ⨍ θ in boxM m, F θ =
      ⨍ δ in cell, (∑ θ : Label m, F (labelR θ + δ)) / (Fintype.card (Label m) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv : volume cell ≠ ⊤ := by rw [yw_cell_vol]; exact ENNReal.one_ne_top
  have hvr : volume.real cell = 1 := by simp [Measure.real, yw_cell_vol]
  have hvb : volume.real (boxM m) = (m : ℝ) ^ 6 := by
    rw [Measure.real, yw_box_vol, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, setAverage_eq, hvr, hvb, yw_card, yw_box_eq, integral_biUnion_finset _
    (fun θ _ => yw_S_meas θ) yw_S_disj (fun θ _ => by
      obtain ⟨C, hC⟩ := hb
      exact yw_int_on hF ⟨C, hC⟩ (by
        have := (yw_S_sub θ); exact ne_top_of_le_ne_top (by rw [yw_box_vol]; exact ENNReal.ofReal_ne_top)
          (measure_mono this)))]
  simp_rw [yw_S_int]
  rw [integral_div, integral_finsetSum _ (fun θ _ => by
    obtain ⟨C, hC⟩ := hb
    exact yw_int_on (yw_shift_meas θ hF) ⟨C, fun δ => hC _⟩ hv)]
  simp [div_eq_inv_mul]

theorem yw_box_exists (m : ℕ) (hm : 1 ≤ m) (F : ℝ × ℝ × ℝ → ℝ) (hF : Measurable F) (hb : ∃ C, ∀ θ, |F θ| ≤ C) :
    ∃ δ ∈ cell, ⨍ θ in boxM m, F θ ≤ (∑ θ : Label m, F (labelR θ + δ)) / (Fintype.card (Label m) : ℝ) := by
  rw [yw_box_cells m hm F hF hb]
  exact exists_setAverage_le (by rw [yw_cell_vol]; exact one_ne_zero)
    (by rw [yw_cell_vol]; exact ENNReal.one_ne_top) (yw_G_int F hF hb)

end GwPaper.Yw
