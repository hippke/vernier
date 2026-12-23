-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YoDefs

/-!
# A uniform random shift hits a union of separated cubes (package `YoHit`, part Yo)

Statement. Let `B = [a₁, a₁+l₁] × [a₂, a₂+l₂] × [a₃, a₃+l₃]` with `lᵢ > 0`, `s` uniform on `B`
(`ProbabilityTheory.cond volume B`), `θ₀ ∈ ℝ³`, `r > 0`, and `G` a finite set of centres whose sup-norm distances
exceed `2r`, such that every cube `cubeR c r` (`c ∈ G`) lies in `θ₀ + B`. Then
`P(θ₀ + s ∈ ⋃_{c ∈ G} cubeR c r) ≥ |G| (2r)³ / (l₁ l₂ l₃)`.
Source: BOOLEAN.md "Boolean test to continuous": "its shifted coordinates hit good balls with probability at least
`c' r³`: there are `Ω(n²)` balls and the difference box has volume `O(n²)`".

Proof plan.
* `volume B = l₁ l₂ l₃` (`labelBox`, `Measure.volume_eq_prod`, `Measure.prod_prod` twice, `Real.volume_Icc`,
  `ENNReal.ofReal_mul`).
* `{s | θ₀ + s ∈ ⋃ cubes} = ⋃_{c ∈ G} cubeR (c - θ₀) r` (`Set.ext`, `cubeR`, `labelBox`, `Set.mem_Icc`,
  `Prod.fst_add`, `Prod.snd_add`, `linarith`), each translated cube `⊆ B` (`hsub`), so
  `cond volume B (⋃) = volume(⋃)/volume B` (`ProbabilityTheory.cond_apply` with `measurableSet_Icc`-products,
  `Set.inter_eq_right.2`).
* Disjointness: a common point gives `‖c - c'‖ ≤ 2r` (sup norm: `Prod.norm_def`, `Real.norm_eq_abs`, `abs_sub_le`
  with the cube bounds), contradicting `hsep`; `measure_biUnion_finset` (`Set.PairwiseDisjoint`), each cube volume
  `(2r)³` (as for `B`; `Real.volume_Icc`, `(c - r + 2r) - (c - r) = 2r`).
* `toReal`: `ENNReal.toReal_div`, `ENNReal.toReal_sum`, `ENNReal.toReal_ofReal`; `Finset.sum_const`, `nsmul_eq_mul`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- Volume of a label box. -/
private lemma volume_labelBox (a₁ a₂ a₃ l₁ l₂ l₃ : ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)) (labelBox a₁ a₂ a₃ l₁ l₂ l₃) =
      ENNReal.ofReal l₁ * (ENNReal.ofReal l₂ * ENNReal.ofReal l₃) := by
  unfold labelBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

/-- A label box is measurable. -/
private lemma measurableSet_labelBox (a₁ a₂ a₃ l₁ l₂ l₃ : ℝ) :
    MeasurableSet (labelBox a₁ a₂ a₃ l₁ l₂ l₃) := by
  unfold labelBox
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- The translated cube `{s | θ₀ + s ∈ cubeR c r}` has volume `(2r)³`. -/
private lemma volume_shiftCube (θ₀ c : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (ℝ × ℝ × ℝ)) {s | θ₀ + s ∈ cubeR c r} = ENNReal.ofReal ((2 * r) ^ 3) := by
  have h : {s : ℝ × ℝ × ℝ | θ₀ + s ∈ cubeR c r} = (fun s => θ₀ + s) ⁻¹' cubeR c r := rfl
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [h, measure_preimage_add (volume : Measure (ℝ × ℝ × ℝ)) θ₀, cubeR, volume_labelBox]
  have h0 : 0 ≤ 2 * r := by linarith
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0]
  congr 1; ring

/-- The translated cube is measurable. -/
private lemma measurableSet_shiftCube (θ₀ c : ℝ × ℝ × ℝ) (r : ℝ) :
    MeasurableSet {s : ℝ × ℝ × ℝ | θ₀ + s ∈ cubeR c r} := by
  have h : {s : ℝ × ℝ × ℝ | θ₀ + s ∈ cubeR c r} = (fun s => θ₀ + s) ⁻¹' cubeR c r := rfl
  rw [h]
  exact (measurable_const_add θ₀) (measurableSet_labelBox _ _ _ _ _ _)

/-- Two cubes with a common point have centres at sup-distance at most `2r`. -/
private lemma norm_sub_le_of_mem_cubeR {c c' x : ℝ × ℝ × ℝ} {r : ℝ} (h : x ∈ cubeR c r)
    (h' : x ∈ cubeR c' r) : ‖c - c'‖ ≤ 2 * r := by
  simp only [cubeR, labelBox, Set.mem_prod, Set.mem_Icc] at h h'
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨d1, d2⟩⟩ := h
  obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨d1', d2'⟩⟩ := h'
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem yo_hit_prob (θ₀ : ℝ × ℝ × ℝ) {a₁ a₂ a₃ l₁ l₂ l₃ r : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hl₃ : 0 < l₃) (hr : 0 < r) (G : Finset (ℝ × ℝ × ℝ))
    (hsub : ∀ c ∈ G, ∀ s : ℝ × ℝ × ℝ, θ₀ + s ∈ cubeR c r → s ∈ labelBox a₁ a₂ a₃ l₁ l₂ l₃)
    (hsep : ∀ c ∈ G, ∀ c' ∈ G, c ≠ c' → 2 * r < ‖c - c'‖) :
    (G.card : ℝ) * (2 * r) ^ 3 / (l₁ * l₂ * l₃) ≤
      ((ProbabilityTheory.cond (volume : Measure (ℝ × ℝ × ℝ)) (labelBox a₁ a₂ a₃ l₁ l₂ l₃))
        {s | θ₀ + s ∈ ⋃ c ∈ G, cubeR c r}).toReal := by
  classical
  set B := labelBox a₁ a₂ a₃ l₁ l₂ l₃ with hB
  set T : ℝ × ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun c => {s | θ₀ + s ∈ cubeR c r} with hT
  have hS : {s : ℝ × ℝ × ℝ | θ₀ + s ∈ ⋃ c ∈ G, cubeR c r} = ⋃ c ∈ G, T c := by
    ext s; simp [hT]
  have hsubS : (⋃ c ∈ G, T c) ⊆ B := by
    intro s hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨c, hc, hs⟩ := hs
    exact hsub c hc s hs
  have hdisj : (G : Set (ℝ × ℝ × ℝ)).PairwiseDisjoint T := by
    intro c hc c' hc' hne
    rw [Function.onFun, Set.disjoint_left]
    intro s h1 h2
    have := norm_sub_le_of_mem_cubeR h1 h2
    have := hsep c hc c' hc' hne
    linarith
  have hmeas : ∀ c ∈ G, MeasurableSet (T c) := fun c _ => measurableSet_shiftCube θ₀ c r
  have hvolS : (volume : Measure (ℝ × ℝ × ℝ)) (⋃ c ∈ G, T c) =
      (G.card : ENNReal) * ENNReal.ofReal ((2 * r) ^ 3) := by
    rw [measure_biUnion_finset hdisj hmeas]
    rw [Finset.sum_congr rfl (fun c _ => volume_shiftCube θ₀ c hr)]
    simp
  have hvolB : (volume : Measure (ℝ × ℝ × ℝ)) B = ENNReal.ofReal (l₁ * l₂ * l₃) := by
    rw [hB, volume_labelBox, ← ENNReal.ofReal_mul hl₂.le, ← ENNReal.ofReal_mul hl₁.le]
    congr 1; ring
  rw [hS, ProbabilityTheory.cond_apply (measurableSet_labelBox _ _ _ _ _ _),
    Set.inter_eq_right.2 hsubS, hvolS, hvolB]
  have hpos : 0 < l₁ * l₂ * l₃ := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_natCast]
  rw [div_eq_inv_mul]

end GwExponent.Algebra
