-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Coupling
import GwExponent.Charging
import GwExponent.Dichotomy
import GwExponent.StrongFraction

/-!
# The search theorem, conditional on threshold stability

For one fixed seed:

per location `λ`, outside the coupling event (probability `≤ #gates · exp(-1/(32δ))`, by
`weak_shift_tail` applied to the weak gates with `θ = δ³`), `dichotomy` gives
`alarm(x+s) ⇒ x ∈ A_δ ∨ ∃ strong i, x ∈ (Eᵢ)_δ`. Since `δ ≤ h`, `A_δ ⊆ A_h`, so
`P_s(alarm) ≤ P₀(A_h) + ∑_{strong i} P₀((Eᵢ)_δ \ A_h) + #gates·exp(..)`, then the two stability
hypotheses. Integrate over `λ`: `∫ 1[i strong] dμ ≤ Φ / δ¹⁸` (`strong_fraction_le`), and
`∑ᵢ P₀(Eᵢ \ A) ≤ E₀[cost]` (`sum_reach_le_cost`). All quantities are in `ℝ≥0∞`; the power of the
search is the (outer) lintegral on the left, so no measurability of `alarm` is required.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Relaxing a positive event by a larger `u` only enlarges it: thresholds drop. -/
private lemma set_mono_relax (E : PosEvent ι) (bank : ι → Gate d) {u v : ℝ} (huv : u ≤ v) :
    E.set bank u ⊆ E.set bank v := by
  rintro x ⟨c, hc, hall⟩
  refine ⟨c, hc, fun i hi => ?_⟩
  have h := hall i hi
  unfold Gate.Pass at h ⊢
  linarith

/-- The bad event of a gate at a location: a weak gate whose score rises by more than `δ`. -/
private abbrev searchBadSet (S : Search d ι) (sl : Sp d) (δ : ℝ) (i : ι) : Set (Sp d) :=
  {x | response (S.bank i) sl ≤ δ ^ 3 ∧ (S.bank i).score x + δ < (S.bank i).score (x + sl)}

/-- The strong piece of a gate at a location: its response exceeds `δ³` and `x` lies in the
`δ`-relaxed activation event but outside the `h`-relaxed alarm event. -/
private abbrev searchStrongSet (S : Search d ι) (sl : Sp d) (δ h : ℝ) (i : ι) : Set (Sp d) :=
  {x | δ ^ 3 < response (S.bank i) sl ∧ x ∈ (S.act i).set S.bank δ \ S.alarmEv.set S.bank h}

/-- A weak gate's score rises by at most `δ` under the signal, outside an event of probability
at most `exp (-1 / (32 δ))` (`weak_shift_tail`). -/
private lemma searchBadSet_le (S : Search d ι) (sl : Sp d) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (i : ι) :
    γ d (searchBadSet S sl δ i) ≤ ENNReal.ofReal (Real.exp (-1 / (32 * δ))) := by
  by_cases hw : response (S.bank i) sl ≤ δ ^ 3
  · have hset : searchBadSet S sl δ i = {x | (S.bank i).score x + δ < (S.bank i).score (x + sl)} := by
      ext x
      simp only [searchBadSet, Set.mem_ofPred_eq, hw, true_and]
    rw [hset]
    exact weak_shift_tail (S.bank i) sl hδ hδ2 hw
  · have hset : searchBadSet S sl δ i = ∅ := by
      ext x
      simp only [searchBadSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h hw
    rw [hset, measure_empty]
    exact zero_le

/-- Pointwise set inclusion: an alarm at `x + sl` forces `x` into the `h`-relaxed alarm event, or
into a bad coupling event of a weak gate, or into a strong piece. -/
private lemma alarm_subset (S : Search d ι) (sl : Sp d) {δ h : ℝ} (hδh : δ ≤ h) :
    {x | S.alarm (x + sl)} ⊆
      S.alarmEv.set S.bank h ∪ (⋃ i, searchBadSet S sl δ i) ∪
        ⋃ i, searchStrongSet S sl δ h i := by
  intro x hx
  by_cases hB : ∃ i, response (S.bank i) sl ≤ δ ^ 3 ∧
      (S.bank i).score x + δ < (S.bank i).score (x + sl)
  · obtain ⟨i, hi⟩ := hB
    exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩))
  · have hcouple : ∀ i, response (S.bank i) sl ≤ δ ^ 3 →
        (S.bank i).score (x + sl) ≤ (S.bank i).score x + δ := fun i hw =>
      not_lt.mp fun hlt => hB ⟨i, hw, hlt⟩
    rcases dichotomy S x sl (δ ^ 3) δ hcouple hx with hA | ⟨i, hθ, hE⟩
    · exact Or.inl (Or.inl (set_mono_relax S.alarmEv S.bank hδh hA))
    · by_cases hAh : x ∈ S.alarmEv.set S.bank h
      · exact Or.inl (Or.inl hAh)
      · exact Or.inr (Set.mem_iUnion.2 ⟨i, hθ, hE, hAh⟩)

/-- Indicator of a strong piece: its measure is at most the stability bound `w i` when the
response exceeds `δ³`, and zero otherwise. -/
private lemma searchStrongSet_le {Λ : Type*} (S : Search d ι) (s : Λ → Sp d) {δ h : ℝ} (l : Λ)
    (κ ρ : ℝ≥0∞) (i : ι)
    (hstab : γ d ((S.act i).set S.bank δ \ S.alarmEv.set S.bank h) ≤
      κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) :
    γ d (searchStrongSet S (s l) δ h i) ≤
      {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
        (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l := by
  by_cases hl : δ ^ 3 < response (S.bank i) (s l)
  · rw [Set.indicator_of_mem (show l ∈ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} from hl)]
    have hset : searchStrongSet S (s l) δ h i =
        (S.act i).set S.bank δ \ S.alarmEv.set S.bank h := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨hl, hx⟩⟩
    rw [hset]
    exact hstab
  · rw [Set.indicator_of_notMem (show l ∉ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} from hl)]
    have hset : searchStrongSet S (s l) δ h i = ∅ := by
      ext x
      exact ⟨fun hx => absurd hx.1 hl, fun hx => hx.elim⟩
    rw [hset, measure_empty]


theorem search_bound {Λ : Type*} [MeasurableSpace Λ] (S : Search d ι) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s) {δ h : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hδh : δ ≤ h) (Φ κ ρ ρA : ℝ≥0∞)
    (hfoot : ∀ i, ∫⁻ l, ENNReal.ofReal (response (S.bank i) (s l) ^ 6) ∂μ ≤ Φ)
    (hstab : ∀ i, γ d ((S.act i).set S.bank δ \ S.alarmEv.set S.bank h) ≤
      κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ)
    (hstabA : γ d (S.alarmEv.set S.bank h) ≤ γ d (S.alarmEv.set S.bank 0) + ρA) :
    ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ ≤
      γ d (S.alarmEv.set S.bank 0) + ρA +
        (Fintype.card ι : ℝ≥0∞) * (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  -- measurability of the strong-gate sets in the location variable
  have hresp : ∀ i, Measurable fun l => response (S.bank i) (s l) := fun i => by
    have hc : Continuous fun x : Sp d => response (S.bank i) x := by
      unfold response qf
      fun_prop
    exact hc.measurable.comp hs
  have hS : ∀ i, MeasurableSet {l : Λ | δ ^ 3 < response (S.bank i) (s l)} := fun i =>
    measurableSet_lt measurable_const (hresp i)
  -- pointwise bound in the location variable
  have hpt : ∀ l : Λ, γ d {x | S.alarm (x + s l)} ≤
      (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
          (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l := by
    intro l
    have hU : γ d (S.alarmEv.set S.bank h ∪ (⋃ i, searchBadSet S (s l) δ i) ∪
        ⋃ i, searchStrongSet S (s l) δ h i) ≤
        γ d (S.alarmEv.set S.bank h) + ∑ i, γ d (searchBadSet S (s l) δ i) +
          ∑ i, γ d (searchStrongSet S (s l) δ h i) := by
      calc _ ≤ γ d (S.alarmEv.set S.bank h ∪ ⋃ i, searchBadSet S (s l) δ i) +
            γ d (⋃ i, searchStrongSet S (s l) δ h i) := measure_union_le _ _
        _ ≤ (γ d (S.alarmEv.set S.bank h) + γ d (⋃ i, searchBadSet S (s l) δ i)) +
            γ d (⋃ i, searchStrongSet S (s l) δ h i) :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ (γ d (S.alarmEv.set S.bank h) + ∑ i, γ d (searchBadSet S (s l) δ i)) +
            ∑ i, γ d (searchStrongSet S (s l) δ h i) :=
          add_le_add (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
            (measure_iUnion_fintype_le _ _)
    have hB : ∑ i, γ d (searchBadSet S (s l) δ i) ≤
        (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-1 / (32 * δ))) := by
      calc ∑ i, γ d (searchBadSet S (s l) δ i)
          ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-1 / (32 * δ))) :=
            Finset.sum_le_sum fun i _ => searchBadSet_le S (s l) hδ hδ2 i
        _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-1 / (32 * δ))) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hD : ∑ i, γ d (searchStrongSet S (s l) δ h i) ≤
        ∑ i, {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
          (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l :=
      Finset.sum_le_sum fun i _ => searchStrongSet_le S s l κ ρ i (hstab i)
    calc γ d {x | S.alarm (x + s l)}
        ≤ γ d (S.alarmEv.set S.bank h ∪ (⋃ i, searchBadSet S (s l) δ i) ∪
            ⋃ i, searchStrongSet S (s l) δ h i) := measure_mono (alarm_subset S (s l) hδh)
      _ ≤ γ d (S.alarmEv.set S.bank h) + ∑ i, γ d (searchBadSet S (s l) δ i) +
            ∑ i, γ d (searchStrongSet S (s l) δ h i) := hU
      _ ≤ (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
          ∑ i, {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
            (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l :=
          add_le_add (add_le_add hstabA hB) hD
  -- the integral of the pointwise bound
  have hint : ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ ≤
      ∫⁻ l, ((γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
          (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l) ∂μ :=
    lintegral_mono hpt
  have hcalc : ∫⁻ l, ((γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}.indicator
          (fun _ => κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) l) ∂μ =
      (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, (κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) *
          μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} := by
    rw [lintegral_add_left measurable_const,
      lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hS i))]
    simp only [lintegral_const, measure_univ, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => lintegral_indicator_const (hS i) _
  -- each strong fraction is controlled by Markov on the sixth moment
  have hbound : ∀ i, (κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) *
      μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} ≤
      κ * Φ / ENNReal.ofReal (δ ^ 18) * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ := by
    intro i
    have hm : μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} ≤ Φ / ENNReal.ofReal (δ ^ 18) :=
      (strong_fraction_le μ (S.bank i) s hs hδ).trans (ENNReal.div_le_div_right (hfoot i) _)
    calc (κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) *
          μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')}
        = κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) *
            μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} +
          ρ * μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} := by ring
      _ ≤ κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) * (Φ / ENNReal.ofReal (δ ^ 18)) +
          ρ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hm zero_le)
          (mul_le_mul_of_nonneg_left prob_le_one zero_le)
      _ = κ * Φ / ENNReal.ofReal (δ ^ 18) * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) +
          ρ := by
        rw [mul_one, div_eq_mul_inv, div_eq_mul_inv]
        ring
  -- assemble: the cost bound of `sum_reach_le_cost` closes the sum
  calc ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ
      ≤ (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, (κ * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) *
          μ {l' : Λ | δ ^ 3 < response (S.bank i) (s l')} := hcalc ▸ hint
    _ ≤ (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        ∑ i, (κ * Φ / ENNReal.ofReal (δ ^ 18) *
          γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) + ρ) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => hbound i)
    _ = (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        (κ * Φ / ENNReal.ofReal (δ ^ 18) *
          ∑ i, γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0) +
          (Fintype.card ι : ℝ≥0∞) * ρ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ (γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        (κ * Φ / ENNReal.ofReal (δ ^ 18) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) +
          (Fintype.card ι : ℝ≥0∞) * ρ) :=
        add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (sum_reach_le_cost S (γ d))
          zero_le) le_rfl)
    _ = γ d (S.alarmEv.set S.bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
        ring

/-- Randomised version: a finite seed space with weights `p` (summing to one); every quantity of
`search_bound` may depend on the seed, the bounds `Φ κ ρ ρA` may not. -/
theorem search_bound_seeded {Λ Ω : Type*} [MeasurableSpace Λ] [Fintype Ω]
    (S : Ω → Search d ι) (p : Ω → ℝ≥0∞) (hp : ∑ ω, p ω = 1) (μ : Measure Λ)
    [IsProbabilityMeasure μ] (s : Λ → Sp d) (hs : Measurable s) {δ h : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hδh : δ ≤ h) (Φ κ ρ ρA : ℝ≥0∞)
    (hfoot : ∀ ω i, ∫⁻ l, ENNReal.ofReal (response ((S ω).bank i) (s l) ^ 6) ∂μ ≤ Φ)
    (hstab : ∀ ω i, γ d (((S ω).act i).set (S ω).bank δ \ (S ω).alarmEv.set (S ω).bank h) ≤
      κ * γ d (((S ω).act i).set (S ω).bank 0 \ (S ω).alarmEv.set (S ω).bank 0) + ρ)
    (hstabA : ∀ ω, γ d ((S ω).alarmEv.set (S ω).bank h) ≤
      γ d ((S ω).alarmEv.set (S ω).bank 0) + ρA) :
    ∑ ω, p ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ ≤
      ∑ ω, p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) + ρA +
        (Fintype.card ι : ℝ≥0∞) * (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) *
          ∑ ω, p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
  have h1 : ∀ ω, p ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ ≤
      p ω * (γ d ((S ω).alarmEv.set (S ω).bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d)) := fun ω =>
    mul_le_mul_of_nonneg_left (search_bound (S ω) μ s hs hδ hδ2 hδh Φ κ ρ ρA (hfoot ω) (hstab ω)
      (hstabA ω)) zero_le
  have hper : ∀ ω, p ω * (γ d ((S ω).alarmEv.set (S ω).bank 0) + ρA + (Fintype.card ι : ℝ≥0∞) *
          (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d)) =
      p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) + p ω * (ρA + (Fintype.card ι : ℝ≥0∞) *
          (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ))))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * (p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d)) := fun ω => by
    ring
  calc ∑ ω, p ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ
      ≤ ∑ ω, (p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) + p ω * (ρA +
          (Fintype.card ι : ℝ≥0∞) * (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ))))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * (p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d))) :=
        Finset.sum_le_sum fun ω _ => (h1 ω).trans (le_of_eq (hper ω))
    _ = ∑ ω, p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) + (∑ ω, p ω) *
          (ρA + (Fintype.card ι : ℝ≥0∞) * (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ))))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∑ ω, (p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ ω, p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) + ρA +
          (Fintype.card ι : ℝ≥0∞) * (ρ + ENNReal.ofReal (Real.exp (-1 / (32 * δ)))) +
        κ * Φ / ENNReal.ofReal (δ ^ 18) * ∑ ω, p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
        rw [hp, one_mul]
        ring

end GwExponent
