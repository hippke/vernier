-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbStripGen

/-!
# Yb: area of the `k = 5` strip set (`YbStripArea`)

Mathematics. For `yeNet ε ≠ 0`, `R, δ > 0` and every `y`:
  `∫_v ∫_u 1[(u, v) ∈ ybStrip ε R c δ y] ≤ 2·2δR·3R + 4·2·6δR·3R = 156 δR²`.
The coefficients `(α, β)` of each of the four strips are integer sums of signs with `α + β = yeNet ε ≠ 0`, so
`|α| ≥ 1` or `|β| ≥ 1` (EXTENSION.md B1: "integer group sign sums `s₁ + s₂ = s ≠ 0`"); the band has `α = 1`.

Proof plan.
`yb_strip_coeff` (about 30 lines): `yeNet ε = ∑ ...` with `Fin.sum_univ_five`; `cases ε 0 <;> cases ε 1 <;> ...`
(32 cases) `<;> simp_all [yeSgn, yeNet, Fin.sum_univ_five] <;> norm_num` (the 0-net patterns are excluded by `hε`).
`yb_measurable_strip_ind` (about 20 lines): the set `{p | p.2 ∈ ybStrip ε R c δ p.1.1}` is a finite union of sets
`{p | |p.1.1 - α p.2.1 - β p.2.2| ≤ h ∧ ...}`, measurable by `measurableSet_le` with continuous functions; then
`measurable_const.indicator`.
`yb_strip_lintegral` (about 40 lines): pointwise `indicator (A ∪ B ∪ ...) 1 ≤ indicator A 1 + indicator B 1 + ...`
(`Set.indicator_union_le`-style: prove `Set.indicator_le` by cases on membership, or use
`Set.indicator_union_of_disjoint`-free bound `indicator_union_le`), `lintegral_mono` twice, `lintegral_add_left`
(measurability from `yb_measurableSet_slab`), five applications of `yb_slab_lintegral` (band with `hαβ := Or.inl (by
simp)`, strips with `yb_strip_coeff`), and the arithmetic
`ofReal (2·(2δR)·3R) + 4·ofReal (2·(6δR)·3R) = ofReal (156 δ R²)` (`← ENNReal.ofReal_add`, `ring_nf`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- A signed unit `±1` as a real number. -/
private lemma yb_sgn_cases (b : Bool) : yeSgn b = 1 ∨ yeSgn b = -1 := by
  cases b <;> simp [yeSgn]

/-- A sum of three signs `±1` has absolute value at least `1` (the sum is odd). -/
private lemma yb_three_sign_abs (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : 1 ≤ |a + b + c| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num

/-- The four strip coefficient pairs are not both of absolute value `< 1`. -/
theorem yb_strip_coeff (ε : Fin 5 → Bool) (hε : yeNet ε ≠ 0) :
    (1 ≤ |yeSgn (ε 0) + yeSgn (ε 2) + yeSgn (ε 3)| ∨ 1 ≤ |yeSgn (ε 1) + yeSgn (ε 4)|) ∧
    (1 ≤ |yeSgn (ε 0) + yeSgn (ε 3)| ∨ 1 ≤ |yeSgn (ε 1) + yeSgn (ε 2) + yeSgn (ε 4)|) ∧
    (1 ≤ |yeSgn (ε 1) + yeSgn (ε 2) + yeSgn (ε 3)| ∨ 1 ≤ |yeSgn (ε 0) + yeSgn (ε 4)|) ∧
    (1 ≤ |yeSgn (ε 1) + yeSgn (ε 3)| ∨ 1 ≤ |yeSgn (ε 0) + yeSgn (ε 2) + yeSgn (ε 4)|) := by
  refine ⟨Or.inl ?_, Or.inr ?_, Or.inl ?_, Or.inr ?_⟩
  · exact yb_three_sign_abs _ _ _ (yb_sgn_cases _) (yb_sgn_cases _) (yb_sgn_cases _)
  · exact yb_three_sign_abs _ _ _ (yb_sgn_cases _) (yb_sgn_cases _) (yb_sgn_cases _)
  · exact yb_three_sign_abs _ _ _ (yb_sgn_cases _) (yb_sgn_cases _) (yb_sgn_cases _)
  · exact yb_three_sign_abs _ _ _ (yb_sgn_cases _) (yb_sgn_cases _) (yb_sgn_cases _)

/-- Measurability of the set `{(y-parameter, (u, v)) : (u, v) ∈ ybSlab c L α β (Y p) h}`. -/
private lemma yb_measurableSet_slab_pair (c L α β h : ℝ) {Y : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hY : Measurable Y) :
    MeasurableSet {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ ybSlab c L α β (Y p) h} := by
  have e : {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ ybSlab c L α β (Y p) h} =
      {p | c ≤ p.2.1} ∩ {p | p.2.1 ≤ c + L} ∩
        ({p | c ≤ p.2.2} ∩ {p | p.2.2 ≤ c + L} ∩ {p | |Y p - α * p.2.1 - β * p.2.2| ≤ h}) := by
    ext p
    simp only [ybSlab, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_inter_iff]
  have m1 : Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := by fun_prop
  have m2 : Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := by fun_prop
  have hA : Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => |Y p - α * p.2.1 - β * p.2.2|) := by
    fun_prop
  rw [e]
  exact ((measurableSet_le measurable_const m1).inter (measurableSet_le m1 measurable_const)).inter
    (((measurableSet_le measurable_const m2).inter (measurableSet_le m2 measurable_const)).inter
      (measurableSet_le hA measurable_const))

/-- Joint measurability of the strip indicator in the output and the free pair. -/
theorem yb_measurable_strip_ind (ε : Fin 5 → Bool) (R c δ : ℝ) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) =>
      (ybStrip ε R c δ p.1.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2) := by
  have hY : Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := by fun_prop
  have hS : MeasurableSet {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ ybStrip ε R c δ p.1.1} := by
    unfold ybStrip
    simp only [Set.mem_union, Set.setOf_or]
    exact ((((yb_measurableSet_slab_pair c (3 * R) 1 (-1) (2 * δ * R) (measurable_const (a := (0 : ℝ)))).union
      (yb_measurableSet_slab_pair c (3 * R) _ _ (6 * δ * R) hY)).union
      (yb_measurableSet_slab_pair c (3 * R) _ _ (6 * δ * R) hY)).union
      (yb_measurableSet_slab_pair c (3 * R) _ _ (6 * δ * R) hY)).union
      (yb_measurableSet_slab_pair c (3 * R) _ _ (6 * δ * R) hY)
  have e : (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (ybStrip ε R c δ p.1.1).indicator (fun _ => (1 : ℝ≥0∞)) p.2) =
      {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ ybStrip ε R c δ p.1.1}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    rfl
  rw [e]
  exact measurable_const.indicator hS

/-- Measurability of the indicator of a measurable set of the plane. -/
private lemma yb_meas_ind (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) :=
  measurable_const.indicator hS

/-- Indicator of a union is at most the sum of the indicators. -/
private lemma yb_ind_union_le (s t : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    (s ∪ t).indicator (fun _ => (1 : ℝ≥0∞)) q ≤
      s.indicator (fun _ => (1 : ℝ≥0∞)) q + t.indicator (fun _ => (1 : ℝ≥0∞)) q := by
  by_cases hs : q ∈ s <;> by_cases ht : q ∈ t <;> simp [hs, ht]

/-- Splitting the outer and inner integrals of a sum of two measurable functions. -/
private lemma yb_lintegral_split (f g : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, ∫⁻ u, (f + g) (u, v) = (∫⁻ v, ∫⁻ u, f (u, v)) + ∫⁻ v, ∫⁻ u, g (u, v) := by
  have hF : Measurable fun v => ∫⁻ u, f (u, v) := hf.lintegral_prod_left'
  have inner : ∀ v, ∫⁻ u, (f + g) (u, v) = (∫⁻ u, f (u, v)) + ∫⁻ u, g (u, v) := fun v => by
    have hfv : Measurable fun u : ℝ => f (u, v) :=
      hf.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ => v))
    simp only [Pi.add_apply]
    exact lintegral_add_left hfv _
  simp only [inner]
  exact lintegral_add_left hF _

/-- Union bound for the area of a union of five measurable sets in the plane. -/
private lemma yb_lintegral_union5 (S₁ S₂ S₃ S₄ S₅ : Set (ℝ × ℝ))
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) (h₃ : MeasurableSet S₃)
    (h₄ : MeasurableSet S₄) (h₅ : MeasurableSet S₅) (b₁ b₂ b₃ b₄ b₅ : ℝ≥0∞)
    (e₁ : ∫⁻ v, ∫⁻ u, S₁.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤ b₁)
    (e₂ : ∫⁻ v, ∫⁻ u, S₂.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤ b₂)
    (e₃ : ∫⁻ v, ∫⁻ u, S₃.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤ b₃)
    (e₄ : ∫⁻ v, ∫⁻ u, S₄.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤ b₄)
    (e₅ : ∫⁻ v, ∫⁻ u, S₅.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤ b₅) :
    ∫⁻ v, ∫⁻ u, (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅).indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤
      b₁ + b₂ + b₃ + b₄ + b₅ := by
  have hpt : ∀ q : ℝ × ℝ, (S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅).indicator (fun _ => (1 : ℝ≥0∞)) q ≤
      (S₁.indicator (fun _ => (1 : ℝ≥0∞)) + S₂.indicator (fun _ => (1 : ℝ≥0∞)) +
        S₃.indicator (fun _ => (1 : ℝ≥0∞)) + S₄.indicator (fun _ => (1 : ℝ≥0∞)) +
        S₅.indicator (fun _ => (1 : ℝ≥0∞))) q := by
    intro q
    have k1 := yb_ind_union_le S₁ S₂ q
    have k2 := yb_ind_union_le (S₁ ∪ S₂) S₃ q
    have k3 := yb_ind_union_le (S₁ ∪ S₂ ∪ S₃) S₄ q
    have k4 := yb_ind_union_le (S₁ ∪ S₂ ∪ S₃ ∪ S₄) S₅ q
    simp only [Pi.add_apply]
    exact k4.trans (add_le_add (k3.trans (add_le_add (k2.trans (add_le_add k1 le_rfl)) le_rfl)) le_rfl)
  have m₁ := yb_meas_ind S₁ h₁
  have m₂ := yb_meas_ind S₂ h₂
  have m₃ := yb_meas_ind S₃ h₃
  have m₄ := yb_meas_ind S₄ h₄
  have m₅ := yb_meas_ind S₅ h₅
  have s₂ : Measurable (S₁.indicator (fun _ => (1 : ℝ≥0∞)) + S₂.indicator (fun _ => (1 : ℝ≥0∞))) :=
    m₁.add m₂
  have s₃ : Measurable (S₁.indicator (fun _ => (1 : ℝ≥0∞)) + S₂.indicator (fun _ => (1 : ℝ≥0∞)) +
      S₃.indicator (fun _ => (1 : ℝ≥0∞))) := s₂.add m₃
  have s₄ : Measurable (S₁.indicator (fun _ => (1 : ℝ≥0∞)) + S₂.indicator (fun _ => (1 : ℝ≥0∞)) +
      S₃.indicator (fun _ => (1 : ℝ≥0∞)) + S₄.indicator (fun _ => (1 : ℝ≥0∞))) := s₃.add m₄
  refine le_trans (lintegral_mono fun v => lintegral_mono fun u => hpt (u, v)) ?_
  rw [yb_lintegral_split _ _ s₄, yb_lintegral_split _ _ s₃, yb_lintegral_split _ _ s₂,
    yb_lintegral_split _ _ m₁]
  exact add_le_add (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄) e₅

/-- Area of the strip set: at most `156 δ R²`. -/
theorem yb_strip_lintegral (ε : Fin 5 → Bool) (hε : yeNet ε ≠ 0) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (y : ℝ) :
    ∫⁻ v, ∫⁻ u, (ybStrip ε R c δ y).indicator (fun _ => (1 : ℝ≥0∞)) (u, v) ≤
      ENNReal.ofReal (156 * δ * R ^ 2) := by
  have hL : (0 : ℝ) ≤ 3 * R := by positivity
  have hh1 : (0 : ℝ) ≤ 2 * δ * R := by positivity
  have hh2 : (0 : ℝ) ≤ 6 * δ * R := by positivity
  obtain ⟨k1, k2, k3, k4⟩ := yb_strip_coeff ε hε
  have e1 := yb_slab_lintegral (c := c) (L := 3 * R) (α := 1) (β := -1) (y := 0) (h := 2 * δ * R)
    hL hh1 (Or.inl (by norm_num))
  have e2 := yb_slab_lintegral (c := c) (L := 3 * R) (y := y) (h := 6 * δ * R) hL hh2 k1
  have e3 := yb_slab_lintegral (c := c) (L := 3 * R) (y := y) (h := 6 * δ * R) hL hh2 k2
  have e4 := yb_slab_lintegral (c := c) (L := 3 * R) (y := y) (h := 6 * δ * R) hL hh2 k3
  have e5 := yb_slab_lintegral (c := c) (L := 3 * R) (y := y) (h := 6 * δ * R) hL hh2 k4
  unfold ybStrip
  refine (yb_lintegral_union5 _ _ _ _ _ (yb_measurableSet_slab _ _ _ _ _ _)
    (yb_measurableSet_slab _ _ _ _ _ _) (yb_measurableSet_slab _ _ _ _ _ _)
    (yb_measurableSet_slab _ _ _ _ _ _) (yb_measurableSet_slab _ _ _ _ _ _) _ _ _ _ _ e1 e2 e3 e4 e5).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
  · congr 1
    ring
  all_goals positivity

end GwExponent.Algebra
