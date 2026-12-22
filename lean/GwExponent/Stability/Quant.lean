-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Stability.Tails
import GwExponent.Stability.Flat
import GwExponent.Stability.ConvexSep
import GwExponent.Stability.PosDirection
import GwExponent.Stability.Rotation
import GwExponent.Stability.SmallBall
import GwExponent.Stability.Arc
import GwExponent.GaussTail

/-!
# Relative threshold stability, non-asymptotic form

Fix `r ≥ 1`, `L ≥ 4`, `η = L⁻⁴`, `ρ = 1/(8L³)`, `u = 8L²δ`, `v = h/(16L²)` with
`u < v`. Let `c` be the small-ball constant of `small_ball_proj r` and `Cf` the constant of
`nearFlat_fail_prob r`. Then
`γ(E_δ \ A_h) ≤ (1 + (u/(v-u))/p) · γ(E \ A) + Irr`, where `p` is a lower bound for the
probability of a good direction and `Irr` bounds the irregular set.

Proof plan.
* **Irregular set** `I` (`γ(I) ≤ Irr`): some gate has `‖gᵢ(x)‖ > L` (`grad_tail`, with
  `exp(-(L-1)²/2)`) or `|Fᵢ(x)| > L²` (`score_tail` with `t = L²/4`); or some clause of `E` is not
  `NearFlat … h r η` (`nearFlat_fail_prob`); or the convex-separation event of
  `convex_sep_fail_prob` (with this `r, L, h`) holds.
* **Good directions.** For regular `x ∈ E_δ \ E \ A_h`: pick a clause `c` of `E` passing with
  relaxation `δ` (exists since `x ∈ E_δ`) and failing at `0` (since `x ∉ E`); `NearFlat` gives `V`;
  `positive_direction` (its `hsep` is the complement of the convex-separation event, using
  `Fᵢ ≥ bᵢ - h ≥ -h` on near gates) gives a unit `w ∈ V` with `⟪w, gᵢ⟫ ≥ L⁻² - η` on near gates.
  If `‖P_V z - w‖ ≤ ρ`, `|⟪gᵢ - P_V gᵢ, z⟫| ≤ Lη` for the `≤ w` near gates of `c`, and
  `|Fᵢ(z)| ≤ L²`, `|⟪gᵢ(x), z⟫| ≤ L²` for all gates, then `⟪gᵢ(x), z⟫ ≥ 1/(4L²)` on near gates
  (`‖gᵢ - P_V gᵢ‖ = infDist ≤ η`, `‖P_V gᵢ‖ ≤ L`, `L ≥ 4`), and `rotation_keeps` gives
  `xₜ ∈ E \ A` for all `t ∈ [u, v]` while `x ∉ E \ A`. By `small_ball_proj`, `gauss_linear_tail_abs`,
  `score_tail`, the set of such `z` has `γ`-measure `≥ p`.
* **Measurable set for the arc bound.** Let `S` be the set of pairs `(x, z)` with `x ∉ I`,
  `x ∈ E_δ \ E \ A_h`, and: there is a clause `c` of `E` passing at `x` with relaxation `δ` such that
  `⟪gᵢ(x), z⟫ ≥ 1/(4L²)` for its near gates, and `|Fᵢ(z)| ≤ L²`, `|⟪gᵢ(x), z⟫| ≤ L²` for all gates
  (finite Boolean combinations of continuous functions, so measurable). `rotation_keeps` shows that
  `S` satisfies the hypothesis of `arc_bound` with `B = E \ A`; the previous step and Tonelli
  (`Measure.prod_apply`, `lintegral` over `x`) give `p · γ(E_δ \ E \ A_h \ I) ≤ (γ ⊗ γ)(S)`.
* **Measurability.** `NearFlat` need not define a measurable set; put the full irregular
  set inside `I' = toMeasurable γ I` (`measure_toMeasurable`, `subset_toMeasurable`) and keep only
  the measurable regularity conditions (`‖gᵢ(x)‖ ≤ L`, `|Fᵢ(x)| ≤ L²`) inside `S`.
* **Conclusion.** `E_δ \ A_h ⊆ (E \ A) ∪ ((E_δ \ E \ A_h) \ I) ∪ I` (as `A ⊆ A_h`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

/-- The probability lower bound for good directions used in `stability_quant`. -/
noncomputable def pGood (c L : ℝ) (r N w : ℕ) : ℝ :=
  c * ((8 * L ^ 3)⁻¹) ^ r - (N * 2 * Real.exp (-(L ^ 2) / 4) + N * 2 * Real.exp (-(L ^ 2) / 2) +
    w * 2 * Real.exp (-(L ^ 2) / 2))

/-- The irregular-set bound used in `stability_quant` (`N` gates, `NE` clauses of width `≤ w`). -/
noncomputable def irrBound (Cf L h : ℝ) (r N NE w : ℕ) : ℝ :=
  N * (Real.exp (-(L - 1) ^ 2 / 2) + 2 * Real.exp (-(L ^ 2) / 4)) +
    NE * w ^ r * Cf * (h / (L⁻¹ ^ 4)) ^ r +
    (N + 1) ^ r * (r * L ^ 3 + 2) ^ r * Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))

/-! ### Auxiliary facts -/

section Aux

variable {d : ℕ}

/-- The quadratic form is continuous in the point. -/
lemma qf_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (fun x : Sp d => qf A x) := by
  unfold qf; fun_prop

/-- The centred score of a gate is continuous. -/
lemma score_cont (g : Gate d) : Continuous (fun x : Sp d => g.score x) := by
  unfold Gate.score; exact (qf_cont g.A).sub continuous_const

/-- The half gradient is continuous in the point. -/
lemma grad_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (fun x : Sp d => mulVecE A x) := by
  unfold mulVecE; fun_prop

/-- The pairing of a gradient at the first point with the second point is jointly continuous. -/
lemma gradInner_cont (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : Sp d × Sp d => inner ℝ (mulVecE A p.1) p.2) :=
  Continuous.inner ((grad_cont A).comp continuous_fst) continuous_snd

/-- Passing a gate (relaxation `u`) is a closed condition. -/
lemma pass_measurableSet (g : Gate d) (u : ℝ) : MeasurableSet {x : Sp d | g.Pass u x} :=
  measurableSet_le measurable_const (score_cont g).measurable

/-- The set where a positive event holds is measurable. -/
lemma posEvent_measurableSet {ι : Type*} (bank : ι → Gate d) (E : PosEvent ι) (u : ℝ) :
    MeasurableSet (E.set bank u) := by
  have hset : E.set bank u = ⋃ c ∈ E.clauses, ⋂ i ∈ c, {x : Sp d | (bank i).Pass u x} := by
    ext x
    simp only [PosEvent.set, PosEvent.Holds, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      exists_prop]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun c _ =>
    Finset.measurableSet_biInter _ fun i _ => pass_measurableSet (bank i) u

/-- The distance from `g` to a subspace is the norm of its orthogonal defect. -/
lemma infDist_eq_norm_sub (V : Submodule ℝ (Sp d)) (g : Sp d) :
    Metric.infDist g V = ‖g - V.starProjection g‖ := by
  rw [← V.dist_starProjection_eq_infDist, dist_eq_norm]

/-- Gaussian tail for a two-sided linear functional with a norm bound `‖q‖ ≤ s`. -/
lemma inner_tail_le (q : Sp d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hq : ‖q‖ ≤ s) :
    γ d {z | t ≤ |inner ℝ q z|} ≤ ENNReal.ofReal (2 * Real.exp (-(t / s) ^ 2 / 2)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hempty : {z : Sp d | t ≤ |inner ℝ (0 : Sp d) z|} = ∅ := by
      ext z
      simp only [inner_zero_left, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact ht
    rw [hempty, measure_empty]
    exact zero_le
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq0
    refine (gauss_linear_tail_abs q ht).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.2
    have hs2 : ‖q‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have key : (t / s) ^ 2 / 2 ≤ t ^ 2 / (2 * ‖q‖ ^ 2) := by
      have e : (t / s) ^ 2 / 2 = t ^ 2 / (2 * s ^ 2) := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have e2 : -t ^ 2 / (2 * ‖q‖ ^ 2) = -(t ^ 2 / (2 * ‖q‖ ^ 2)) := neg_div _ _
    rw [e2]
    have e3 : -(t / s) ^ 2 / 2 = -((t / s) ^ 2 / 2) := neg_div _ _
    rw [e3]
    linarith

/-- Deterministic step: a unit direction `w` of `V` with large inner product with `g`, and a
nearby projection, gives a lower bound on `⟪g, z⟫`. -/
lemma inner_lb_of_near (V : Submodule ℝ (Sp d)) {g z w : Sp d} {L ρ η : ℝ} (hL : 0 ≤ L)
    (hw : w ∈ V) (hLg : ‖V.starProjection g‖ ≤ L) (hρ : ‖V.starProjection z - w‖ ≤ ρ)
    (hgw : L⁻¹ ^ 2 - η ≤ inner ℝ g w)
    (hq : |inner ℝ (g - V.starProjection g) z| ≤ L * η) :
    L⁻¹ ^ 2 - η - L * ρ - L * η ≤ inner ℝ g z := by
  have hsplit : inner ℝ g z = inner ℝ (V.starProjection g) z +
      inner ℝ (g - V.starProjection g) z := by
    rw [← inner_add_left]; congr 1; abel
  have hpz : inner ℝ (V.starProjection g) (z - V.starProjection z) = 0 := by
    have := V.starProjection_inner_eq_zero z (V.starProjection g) (V.starProjection_apply_mem g)
    rwa [real_inner_comm] at this
  have e : inner ℝ (V.starProjection g) z = inner ℝ (V.starProjection g) (V.starProjection z) +
      inner ℝ (V.starProjection g) (z - V.starProjection z) := by
    rw [← inner_add_right]; congr 1; abel
  have hperp : inner ℝ (g - V.starProjection g) w = 0 := V.starProjection_inner_eq_zero g w hw
  rw [inner_sub_left] at hperp
  have hcs : |inner ℝ (V.starProjection g) (V.starProjection z - w)| ≤ L * ρ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hLg hρ (norm_nonneg _) hL)
  have hexp : inner ℝ (V.starProjection g) (V.starProjection z - w) =
      inner ℝ (V.starProjection g) (V.starProjection z) - inner ℝ (V.starProjection g) w :=
    inner_sub_right _ _ _
  have hq' := abs_le.1 hq
  have hcs' := abs_le.1 hcs
  linarith [hq'.1, hcs'.1]

/-- Numerical margin: `1/(4L²)` is below the deterministic lower bound, for `L ≥ 4`. -/
lemma margin_ok {L : ℝ} (hL : 4 ≤ L) :
    1 / (4 * L ^ 2) ≤ L⁻¹ ^ 2 - L⁻¹ ^ 4 - L * (8 * L ^ 3)⁻¹ - L * L⁻¹ ^ 4 := by
  have hL0 : 0 < L := by linarith
  have hu : L⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hL
  have hu0 : 0 < L⁻¹ := inv_pos.2 hL0
  have e1 : 1 / (4 * L ^ 2) = (L⁻¹ ^ 2) / 4 := by field_simp
  have e2 : L * (8 * L ^ 3)⁻¹ = (L⁻¹ ^ 2) / 8 := by field_simp
  have e3 : L * L⁻¹ ^ 4 = L⁻¹ ^ 3 := by field_simp
  rw [e1, e2, e3]
  have hsq : 0 ≤ L⁻¹ ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hu0.le, mul_nonneg (mul_nonneg hsq hu0.le) hu0.le]

end Aux

/-! ### Tail bounds for the irregular set and the good directions -/

section Tails2

variable {d : ℕ}

/-- Measure of a finite union with a uniform per-index bound. -/
lemma measure_iUnion_fintype_ofReal {ι : Type*} [Fintype ι] (B : ι → Set (Sp d)) {a : ℝ}
    (hB : ∀ i, γ d (B i) ≤ ENNReal.ofReal a) :
    γ d (⋃ i, B i) ≤ ENNReal.ofReal (Fintype.card ι * a) := by
  refine (measure_iUnion_fintype_le (γ d) B).trans ?_
  calc ∑ i, γ d (B i) ≤ ∑ _i : ι, ENNReal.ofReal a := Finset.sum_le_sum fun i _ => hB i
    _ = ENNReal.ofReal (Fintype.card ι * a) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- Measure of a finite union over a finset with a uniform per-index bound. -/
lemma measure_biUnion_finset_ofReal {ι : Type*} (s : Finset ι) (B : ι → Set (Sp d)) {a : ℝ}
    (hB : ∀ i ∈ s, γ d (B i) ≤ ENNReal.ofReal a) :
    γ d (⋃ i ∈ s, B i) ≤ ENNReal.ofReal (s.card * a) := by
  refine (measure_biUnion_finset_le (μ := γ d) s B).trans ?_
  calc ∑ i ∈ s, γ d (B i) ≤ ∑ _i ∈ s, ENNReal.ofReal a := Finset.sum_le_sum fun i hi => hB i hi
    _ = ENNReal.ofReal (s.card * a) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- Score tail for one gate: `|F(z)| > L²` has probability at most `2 exp(-L²/4)`. -/
lemma score_bad {L : ℝ} (hL : 4 ≤ L) (g : Gate d) :
    γ d {z | ¬ |g.score z| ≤ L ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-(L ^ 2) / 4)) := by
  have ht : (1 : ℝ) ≤ L ^ 2 / 4 := by nlinarith
  have h := score_tail g ht
  have e : 4 * (L ^ 2 / 4) = L ^ 2 := by ring
  rw [e] at h
  have e2 : -(L ^ 2) / 4 = -(L ^ 2 / 4) := neg_div _ _
  rw [e2]
  refine (measure_mono ?_).trans h
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  exact not_le.1 hz

/-- Gaussian tail for one linear functional of a regular gradient: `|⟪q,z⟫| > L²` has probability
at most `2 exp(-L²/2)` when `‖q‖ ≤ L`. -/
lemma inner_bad {L : ℝ} (hL : 4 ≤ L) (q : Sp d) (hq : ‖q‖ ≤ L) :
    γ d {z | ¬ |inner ℝ q z| ≤ L ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-(L ^ 2) / 2)) := by
  have hL0 : 0 < L := by linarith
  have h := inner_tail_le q (t := L ^ 2) (s := L) (by positivity) hL0 hq
  have e1 : L ^ 2 / L = L := by rw [pow_two, mul_div_assoc, div_self hL0.ne', mul_one]
  have e : -(L ^ 2 / L) ^ 2 / 2 = -(L ^ 2) / 2 := by rw [e1]
  rw [e] at h
  refine (measure_mono ?_).trans h
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  exact (not_le.1 hz).le

/-- Gaussian tail for a near gate of a clause: the orthogonal defect `q` has `‖q‖ ≤ η` and
`|⟪q,z⟫| > L η` has probability at most `2 exp(-L²/2)`. -/
lemma near_inner_bad {L η : ℝ} (hL0 : 0 < L) (hη : 0 < η) (q : Sp d) (near : Prop)
    (hnear : near → ‖q‖ ≤ η) :
    γ d {z | near ∧ ¬ |inner ℝ q z| ≤ L * η} ≤
      ENNReal.ofReal (2 * Real.exp (-(L ^ 2) / 2)) := by
  by_cases hn : near
  · have h := inner_tail_le q (t := L * η) (s := η) (mul_pos hL0 hη) hη (hnear hn)
    have e1 : L * η / η = L := by rw [mul_div_assoc, div_self hη.ne', mul_one]
    have e : -(L * η / η) ^ 2 / 2 = -(L ^ 2) / 2 := by rw [e1]
    rw [e] at h
    refine (measure_mono ?_).trans h
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact (not_le.1 hz.2).le
  · have hempty : {z : Sp d | near ∧ ¬ |inner ℝ q z| ≤ L * η} = ∅ := by
      ext z
      simp [hn]
    rw [hempty, measure_empty]
    exact zero_le

end Tails2

/-! ### Good directions: a measure lower bound at a regular point -/

section Good

variable {d : ℕ}

/-- Four-fold union bound for a Gaussian measure. -/
lemma measure_four_union_le (A B C D : Set (Sp d)) :
    γ d (A ∪ B ∪ C ∪ D) ≤ γ d A + γ d B + γ d C + γ d D := by
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measure_union_le _ _

/-- At a regular point `x`, the set of directions `z` whose projection onto `V` is close to `w`,
with all scores and all gate inner products bounded and the defects of the near gates of `c`
small on `z`, has measure at least `pGood`. -/
lemma good_measure {ι : Type*} [Fintype ι] (r : ℕ) {L c_ : ℝ} (hL : 4 ≤ L)
    (bank : ι → Gate d) (c : Finset ι) (near : ι → Prop) (x : Sp d) (wd : ℕ) (hc : c.card ≤ wd)
    (V : Submodule ℝ (Sp d)) (w : Sp d)
    (hreg : ∀ i, ‖(bank i).grad x‖ ≤ L)
    (hnq : ∀ i ∈ c, near i → ‖(bank i).grad x - V.starProjection ((bank i).grad x)‖ ≤ L⁻¹ ^ 4)
    (hsb : ENNReal.ofReal (c_ * ((8 * L ^ 3)⁻¹) ^ r) ≤
      γ d {z | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹})
    (hp : 0 < pGood c_ L r (Fintype.card ι) wd) :
    ENNReal.ofReal (pGood c_ L r (Fintype.card ι) wd) ≤
      γ d {z | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹ ∧
        (∀ i, |(bank i).score z| ≤ L ^ 2) ∧
        (∀ i, |inner ℝ ((bank i).grad x) z| ≤ L ^ 2) ∧
        (∀ i ∈ c, near i → |inner ℝ ((bank i).grad x - V.starProjection ((bank i).grad x)) z|
          ≤ L * L⁻¹ ^ 4)} := by
  classical
  have hL0 : 0 < L := by linarith
  have hη : 0 < L⁻¹ ^ 4 := by positivity
  set X : Set (Sp d) := {z | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹ ∧
        (∀ i, |(bank i).score z| ≤ L ^ 2) ∧
        (∀ i, |inner ℝ ((bank i).grad x) z| ≤ L ^ 2) ∧
        (∀ i ∈ c, near i → |inner ℝ ((bank i).grad x - V.starProjection ((bank i).grad x)) z|
          ≤ L * L⁻¹ ^ 4)} with hXdef
  -- the three families of bad directions
  have hsub : {z : Sp d | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹} ⊆
      X ∪ (⋃ i, {z : Sp d | ¬ |(bank i).score z| ≤ L ^ 2}) ∪
        (⋃ i, {z : Sp d | ¬ |inner ℝ ((bank i).grad x) z| ≤ L ^ 2}) ∪
        (⋃ i ∈ c, {z : Sp d | near i ∧
          ¬ |inner ℝ ((bank i).grad x - V.starProjection ((bank i).grad x)) z| ≤ L * L⁻¹ ^ 4}) := by
    intro z hz
    by_cases h1 : ∀ i, |(bank i).score z| ≤ L ^ 2
    · by_cases h2 : ∀ i, |inner ℝ ((bank i).grad x) z| ≤ L ^ 2
      · by_cases h3 : ∀ i ∈ c, near i →
            |inner ℝ ((bank i).grad x - V.starProjection ((bank i).grad x)) z| ≤ L * L⁻¹ ^ 4
        · exact Or.inl (Or.inl (Or.inl ⟨hz, h1, h2, h3⟩))
        · push_neg at h3
          obtain ⟨i, hi, hn, hlt⟩ := h3
          exact Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hn, not_le.2 hlt⟩)
      · obtain ⟨i, hi⟩ := not_forall.1 h2
        exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩))
    · obtain ⟨i, hi⟩ := not_forall.1 h1
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)))
  have hU1 := measure_iUnion_fintype_ofReal (d := d)
    (fun i => {z : Sp d | ¬ |(bank i).score z| ≤ L ^ 2}) (fun i => score_bad hL (bank i))
  have hU2 := measure_iUnion_fintype_ofReal (d := d)
    (fun i => {z : Sp d | ¬ |inner ℝ ((bank i).grad x) z| ≤ L ^ 2})
    (fun i => inner_bad hL _ (hreg i))
  have hU3 := measure_biUnion_finset_ofReal (d := d) c
    (fun i => {z : Sp d | near i ∧
      ¬ |inner ℝ ((bank i).grad x - V.starProjection ((bank i).grad x)) z| ≤ L * L⁻¹ ^ 4})
    (fun i hi => near_inner_bad hL0 hη _ (near i) (hnq i hi))
  have hc2 : ENNReal.ofReal (c.card * (2 * Real.exp (-(L ^ 2) / 2))) ≤
      ENNReal.ofReal (wd * (2 * Real.exp (-(L ^ 2) / 2))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  have hA : ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4)) +
      (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2)) +
      (wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4))) +
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) +
      ENNReal.ofReal ((wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfinal : γ d {z : Sp d | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹} ≤
      γ d X + ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4)) +
        (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2)) +
        (wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) := by
    calc γ d {z : Sp d | ‖V.starProjection z - w‖ ≤ (8 * L ^ 3)⁻¹}
        ≤ γ d X + ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4))) +
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) +
          ENNReal.ofReal (c.card * (2 * Real.exp (-(L ^ 2) / 2))) :=
          (measure_mono hsub).trans ((measure_four_union_le _ _ _ _).trans
            (add_le_add (add_le_add (add_le_add le_rfl hU1) hU2) hU3))
      _ ≤ γ d X + ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4))) +
          ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) +
          ENNReal.ofReal ((wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) := by gcongr
      _ = _ := by rw [hA]; ring
  have hsumnn : 0 ≤ (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4)) +
      (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2)) +
      (wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2)) := by positivity
  have hsplit : ENNReal.ofReal (pGood c_ L r (Fintype.card ι) wd) +
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4)) +
        (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 2)) +
        (wd : ℝ) * (2 * Real.exp (-(L ^ 2) / 2))) =
      ENNReal.ofReal (c_ * ((8 * L ^ 3)⁻¹) ^ r) := by
    rw [← ENNReal.ofReal_add hp.le hsumnn]
    congr 1
    unfold pGood
    ring
  apply ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
  rw [hsplit]
  exact hsb.trans hfinal

end Good

/-! ### The pairs `(x, z)` and their measurability -/

section Pairs

variable {d : ℕ}

/-- Generic: a `∀` over a countable index of measurable conditions is measurable. -/
lemma ms_forall {α ι : Type*} [MeasurableSpace α] [Countable ι] {P : ι → α → Prop}
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∀ i, P i a} := by
  have hset : {a | ∀ i, P i a} = ⋂ i, {a | P i a} := by
    ext a; simp
  rw [hset]
  exact MeasurableSet.iInter h

/-- Generic: an `∃` over a countable index of measurable conditions is measurable. -/
lemma ms_exists {α ι : Type*} [MeasurableSpace α] [Countable ι] {P : ι → α → Prop}
    (h : ∀ i, MeasurableSet {a | P i a}) : MeasurableSet {a | ∃ i, P i a} := by
  have hset : {a | ∃ i, P i a} = ⋃ i, {a | P i a} := by
    ext a; simp
  rw [hset]
  exact MeasurableSet.iUnion h

/-- Generic: an implication between two measurable conditions is measurable. -/
lemma ms_imp_pred {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {a | Q a}) :
    MeasurableSet {a | P a → Q a} := by
  have hset : {a | P a → Q a} = {a | P a}ᶜ ∪ {a | Q a} := by
    ext a; simp [imp_iff_not_or]
  rw [hset]
  exact hP.compl.union hQ

/-- Generic: a proposition in front of a measurable condition. -/
lemma ms_prop_and {α : Type*} [MeasurableSpace α] {p : Prop} {Q : α → Prop}
    (hQ : MeasurableSet {a | Q a}) : MeasurableSet {a | p ∧ Q a} := by
  by_cases hp : p
  · simpa [hp] using hQ
  · simp [hp]

/-- Generic: an implication from a proposition to a measurable condition. -/
lemma ms_prop_imp {α : Type*} [MeasurableSpace α] {p : Prop} {Q : α → Prop}
    (hQ : MeasurableSet {a | Q a}) : MeasurableSet {a | p → Q a} := by
  by_cases hp : p
  · simpa [hp] using hQ
  · simp [hp]

/-- The set of pairs `(x, z)`: `x` lies outside `E₀ ∪ A_h`, is regular, and some clause of `E`
passes at `x` with relaxation `δ`, with the near-gate lower bounds, and `z` has bounded scores
and gate inner products. -/
def Ssl {ι : Type*} (bank : ι → Gate d) (E A : PosEvent ι) (δ h L : ℝ) : Set (Sp d × Sp d) :=
  {p | p.1 ∉ E.set bank 0 ∧ p.1 ∉ A.set bank h ∧
    (∀ i, ‖(bank i).grad p.1‖ ≤ L ∧ |(bank i).score p.1| ≤ L ^ 2) ∧
    ∃ c ∈ E.clauses, (∀ i ∈ c, (bank i).Pass δ p.1) ∧
      (∀ i ∈ c, |(bank i).score p.1 - (bank i).b| ≤ h →
        1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad p.1) p.2) ∧
      (∀ i, |(bank i).score p.2| ≤ L ^ 2 ∧ |inner ℝ ((bank i).grad p.1) p.2| ≤ L ^ 2)}

/-- The set of pairs is measurable. -/
lemma Ssl_measurable {ι : Type*} [Fintype ι] (bank : ι → Gate d) (E A : PosEvent ι)
    (δ h L : ℝ) : MeasurableSet (Ssl bank E A δ h L) := by
  have hfst : ∀ T : Set (Sp d), MeasurableSet T → MeasurableSet {p : Sp d × Sp d | p.1 ∈ T} :=
    fun T hT => measurable_fst hT
  have h1 : MeasurableSet {p : Sp d × Sp d | p.1 ∉ E.set bank 0} :=
    (hfst _ (posEvent_measurableSet bank E 0)).compl
  have h2 : MeasurableSet {p : Sp d × Sp d | p.1 ∉ A.set bank h} :=
    (hfst _ (posEvent_measurableSet bank A h)).compl
  have h3 : MeasurableSet {p : Sp d × Sp d | ∀ i, ‖(bank i).grad p.1‖ ≤ L ∧
      |(bank i).score p.1| ≤ L ^ 2} := by
    refine ms_forall fun i => ?_
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le ((((grad_cont (bank i).A).comp continuous_fst).norm).measurable)
        measurable_const
    · exact measurableSet_le ((continuous_abs.comp ((score_cont (bank i)).comp continuous_fst))
        |>.measurable) measurable_const
  have h4 : MeasurableSet {p : Sp d × Sp d | ∃ c ∈ E.clauses, (∀ i ∈ c, (bank i).Pass δ p.1) ∧
      (∀ i ∈ c, |(bank i).score p.1 - (bank i).b| ≤ h →
        1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad p.1) p.2) ∧
      (∀ i, |(bank i).score p.2| ≤ L ^ 2 ∧ |inner ℝ ((bank i).grad p.1) p.2| ≤ L ^ 2)} := by
    have hclause : ∀ c : Finset ι, MeasurableSet {p : Sp d × Sp d |
        (∀ i ∈ c, (bank i).Pass δ p.1) ∧
        (∀ i ∈ c, |(bank i).score p.1 - (bank i).b| ≤ h →
          1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad p.1) p.2) ∧
        (∀ i, |(bank i).score p.2| ≤ L ^ 2 ∧ |inner ℝ ((bank i).grad p.1) p.2| ≤ L ^ 2)} := by
      intro c
      rw [Set.ofPred_and, Set.ofPred_and]
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · refine ms_forall fun i => ?_
        exact ms_prop_imp (hfst _ (pass_measurableSet (bank i) δ))
      · refine ms_forall fun i => ms_prop_imp ?_
        have hnear : MeasurableSet {p : Sp d × Sp d |
            |(bank i).score p.1 - (bank i).b| ≤ h} :=
          measurableSet_le (continuous_abs.comp
            (((score_cont (bank i)).comp continuous_fst).sub continuous_const)).measurable
            measurable_const
        have hgt : MeasurableSet {p : Sp d × Sp d |
            1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad p.1) p.2} :=
          measurableSet_le measurable_const (gradInner_cont (bank i).A).measurable
        exact ms_imp_pred hnear hgt
      · refine ms_forall fun i => ?_
        rw [Set.ofPred_and]
        refine MeasurableSet.inter ?_ ?_
        · exact measurableSet_le ((continuous_abs.comp ((score_cont (bank i)).comp
            continuous_snd)).measurable) measurable_const
        · exact measurableSet_le ((continuous_abs.comp (gradInner_cont (bank i).A)).measurable)
            measurable_const
    refine ms_exists fun c => ?_
    exact ms_prop_and (hclause c)
  unfold Ssl
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact h1.inter (h2.inter (h3.inter h4))

end Pairs

/-! ### One slice of the pair set -/

section Slice

variable {d : ℕ}

/-- The fourth power of `L⁻¹` is below its square for `L ≥ 4`. -/
lemma inv_pow4_lt {L : ℝ} (hL : 4 ≤ L) : L⁻¹ ^ 4 < L⁻¹ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < L⁻¹ := inv_pos.2 hL0
  have hu : L⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hL
  have h2 : 0 < L⁻¹ ^ 2 := by positivity
  have : L⁻¹ ^ 4 = L⁻¹ ^ 2 * L⁻¹ ^ 2 := by ring
  rw [this]
  have h3 : L⁻¹ ^ 2 < 1 := by nlinarith
  nlinarith

/-- For a regular point `x` outside `E₀`, inside `E_δ` and outside `A_h`, with the flatness and
convex-separation properties, the pairs `(x, z)` for good `z` lie in the pair set, so the slice
has measure at least `pGood`. -/
lemma slice_good {ι : Type*} [Fintype ι] (r : ℕ) (hr : 1 ≤ r) {c_ L δ h : ℝ} (hL : 4 ≤ L)
    (hδh : δ ≤ h) (bank : ι → Gate d) (E A : PosEvent ι) (wd : ℕ) (hw : E.WidthLE wd)
    (hsb : ∀ (V : Submodule ℝ (Sp d)) (u : Sp d), Module.finrank ℝ V ≤ r → u ∈ V → ‖u‖ = 1 →
      ENNReal.ofReal (c_ * ((8 * L ^ 3)⁻¹) ^ r) ≤
        γ d {z | ‖V.starProjection z - u‖ ≤ (8 * L ^ 3)⁻¹})
    (hp : 0 < pGood c_ L r (Fintype.card ι) wd)
    (x : Sp d) (hxδ : x ∈ E.set bank δ) (hx0 : x ∉ E.set bank 0) (hxA : x ∉ A.set bank h)
    (hreg : ∀ i, ‖(bank i).grad x‖ ≤ L) (hxs : ∀ i, |(bank i).score x| ≤ L ^ 2)
    (hnf : ∀ c ∈ E.clauses, NearFlat bank c x h r (L⁻¹ ^ 4))
    (hsep : ∀ S : Finset ι, S.Nonempty → S.card ≤ r → ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) →
      ∑ i ∈ S, α i = 1 → (∀ i ∈ S, -h ≤ (bank i).score x) →
        L⁻¹ ^ 2 ≤ ‖∑ i ∈ S, α i • (bank i).grad x‖) :
    ENNReal.ofReal (pGood c_ L r (Fintype.card ι) wd) ≤
      γ d (Prod.mk x ⁻¹' Ssl bank E A δ h L) := by
  have hL0 : 0 < L := by linarith
  have hηpos : 0 < L⁻¹ ^ 4 := by positivity
  have hxδ' : ∃ c ∈ E.clauses, ∀ i ∈ c, (bank i).Pass δ x := hxδ
  obtain ⟨c, hc, hpc⟩ := hxδ'
  have hfail : ∃ i ∈ c, ¬ (bank i).Pass 0 x := by
    by_contra hcon
    push_neg at hcon
    exact hx0 (show ∃ c' ∈ E.clauses, ∀ i ∈ c', (bank i).Pass 0 x from ⟨c, hc, hcon⟩)
  obtain ⟨V, hV, hVnear⟩ := hnf c hc
  obtain ⟨u, huV, hun, hudir⟩ := positive_direction bank c x (hr := hr) (hη := hηpos.le)
    (hηL := inv_pow4_lt hL) hδh (fun i hi => hpc i hi) hfail V hV hVnear
    (fun S _ hne hcard α hα hsum hsc => hsep S hne hcard α hα hsum hsc)
  have hnq : ∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
      ‖(bank i).grad x - V.starProjection ((bank i).grad x)‖ ≤ L⁻¹ ^ 4 := by
    intro i hi hn
    rw [← infDist_eq_norm_sub]
    exact hVnear i hi hn
  have hsb2 := hsb V u (le_trans hV (Nat.sub_le r 1)) huV hun
  have hgood := good_measure r hL bank c (fun i => |(bank i).score x - (bank i).b| ≤ h) x wd
    (hw c hc) V u hreg hnq hsb2 hp
  refine le_trans hgood (measure_mono ?_)
  rintro z ⟨hball, hs, hi, hq⟩
  show x ∉ E.set bank 0 ∧ x ∉ A.set bank h ∧
      (∀ i, ‖(bank i).grad x‖ ≤ L ∧ |(bank i).score x| ≤ L ^ 2) ∧
      ∃ c ∈ E.clauses, (∀ i ∈ c, (bank i).Pass δ x) ∧
        (∀ i ∈ c, |(bank i).score x - (bank i).b| ≤ h →
          1 / (4 * L ^ 2) ≤ inner ℝ ((bank i).grad x) z) ∧
        (∀ i, |(bank i).score z| ≤ L ^ 2 ∧ |inner ℝ ((bank i).grad x) z| ≤ L ^ 2)
  refine ⟨hx0, hxA, fun i => ⟨hreg i, hxs i⟩, c, hc, hpc, ?_, fun i => ⟨hs i, hi i⟩⟩
  intro i hi' hn
  have hLg : ‖V.starProjection ((bank i).grad x)‖ ≤ L :=
    (Submodule.norm_starProjection_apply_le V _).trans (hreg i)
  have hgw' : L⁻¹ ^ 2 - L⁻¹ ^ 4 ≤ inner ℝ ((bank i).grad x) u := by
    rw [real_inner_comm]
    exact hudir i hi' hn
  have hlb := inner_lb_of_near V hL0.le huV hLg hball hgw' (hq i hi' hn)
  have hm := margin_ok hL
  linarith

end Slice

/-! ### The irregular set -/

section Irregular

variable {d : ℕ}

/-- A gate's matrix is symmetric. -/
lemma gate_symm (g : Gate d) : g.A.IsSymm := by
  have h : g.A.conjTranspose = g.A := g.psd.isHermitian
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- The irregular set: some gradient is large, some score is large, some clause is not flat, or
the convex-separation event holds. -/
def irrSet {ι : Type*} (bank : ι → Gate d) (E : PosEvent ι) (h L : ℝ) (r : ℕ) : Set (Sp d) :=
  (⋃ i, {x : Sp d | L < ‖(bank i).grad x‖}) ∪ (⋃ i, {x : Sp d | ¬ |(bank i).score x| ≤ L ^ 2}) ∪
    {x : Sp d | ∃ c ∈ E.clauses, ¬ NearFlat bank c x h r (L⁻¹ ^ 4)} ∪
    {x : Sp d | (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
        ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2}

/-- The irregular set has measure at most `irrBound`, given the flatness bound. -/
lemma irrSet_measure {ι : Type*} [Fintype ι] (bank : ι → Gate d) (E : PosEvent ι) {r : ℕ}
    (hr : 1 ≤ r) {L h Cf : ℝ} (hL : 4 ≤ L) (hh : 0 ≤ h) (hCf : 0 ≤ Cf) (wd : ℕ)
    (hnf : γ d {x : Sp d | ∃ c ∈ E.clauses, ¬ NearFlat bank c x h r (L⁻¹ ^ 4)} ≤
      ENNReal.ofReal (E.clauses.card * (wd : ℝ) ^ r * Cf * (h / (L⁻¹ ^ 4)) ^ r)) :
    γ d (irrSet bank E h L r) ≤
      ENNReal.ofReal (irrBound Cf L h r (Fintype.card ι) E.clauses.card wd) := by
  have hL0 : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have b1 := measure_iUnion_fintype_ofReal (d := d)
    (fun i => {x : Sp d | L < ‖(bank i).grad x‖})
    (fun i => grad_tail (bank i).A (gate_symm (bank i)) (le_of_eq (bank i).frob) hL1)
  have b2 := measure_iUnion_fintype_ofReal (d := d)
    (fun i => {x : Sp d | ¬ |(bank i).score x| ≤ L ^ 2}) (fun i => score_bad hL (bank i))
  have b4 := convex_sep_fail_prob bank hr hL1 hh
  have hunion := measure_four_union_le (d := d) (⋃ i, {x : Sp d | L < ‖(bank i).grad x‖})
    (⋃ i, {x : Sp d | ¬ |(bank i).score x| ≤ L ^ 2})
    {x : Sp d | ∃ c ∈ E.clauses, ¬ NearFlat bank c x h r (L⁻¹ ^ 4)}
    {x : Sp d | (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ ∃ S : Finset ι, S.Nonempty ∧ S.card ≤ r ∧
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i ∈ S, α i = 1 ∧ (∀ i ∈ S, -h ≤ (bank i).score x) ∧
        ‖∑ i ∈ S, α i • (bank i).grad x‖ < L⁻¹ ^ 2}
  -- the four nonnegative summands
  have hN : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have ha1 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp (-(L - 1) ^ 2 / 2) := by positivity
  have ha2 : 0 ≤ (Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4)) := by positivity
  have ha3 : 0 ≤ (E.clauses.card : ℝ) * (wd : ℝ) ^ r * Cf * (h / (L⁻¹ ^ 4)) ^ r := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      hCf) (pow_nonneg (div_nonneg hh (by positivity)) _)
  have hL3 : 0 ≤ (r : ℝ) * L ^ 3 + 2 := by
    have : 0 ≤ L ^ 3 := pow_nonneg hL0.le 3
    have : 0 ≤ (r : ℝ) * L ^ 3 := mul_nonneg (Nat.cast_nonneg _) this
    linarith
  have ha4 : 0 ≤ ((Fintype.card ι : ℝ) + 1) ^ r * ((r : ℝ) * L ^ 3 + 2) ^ r *
      Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r)) := by
    apply mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hL3 _))
    exact (Real.exp_pos _).le
  have hsum : ENNReal.ofReal ((Fintype.card ι : ℝ) * Real.exp (-(L - 1) ^ 2 / 2)) +
      ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(L ^ 2) / 4))) +
      ENNReal.ofReal ((E.clauses.card : ℝ) * (wd : ℝ) ^ r * Cf * (h / (L⁻¹ ^ 4)) ^ r) +
      ENNReal.ofReal (((Fintype.card ι : ℝ) + 1) ^ r * ((r : ℝ) * L ^ 3 + 2) ^ r *
        Real.exp (L ^ 2 * h + 8 - L ^ 2 / (3 * r))) =
      ENNReal.ofReal (irrBound Cf L h r (Fintype.card ι) E.clauses.card wd) := by
    rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (add_nonneg ha1 ha2) ha3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha1 ha2) ha3) ha4]
    congr 1
    unfold irrBound
    ring
  calc γ d (irrSet bank E h L r)
      ≤ _ := hunion
    _ ≤ _ := add_le_add (add_le_add (add_le_add b1 b2) hnf) b4
    _ = _ := hsum

end Irregular

section NotIrr

variable {d : ℕ}

/-- Outside the irregular set every gradient and score is bounded, every clause is flat, and the
convex-separation alternative fails. -/
lemma not_irrSet_props {ι : Type*} [Fintype ι] (bank : ι → Gate d) (E : PosEvent ι) (h L : ℝ)
    (r : ℕ) {x : Sp d} (hx : x ∉ irrSet bank E h L r) :
    (∀ i, ‖(bank i).grad x‖ ≤ L) ∧ (∀ i, |(bank i).score x| ≤ L ^ 2) ∧
      (∀ c ∈ E.clauses, NearFlat bank c x h r (L⁻¹ ^ 4)) ∧
      (∀ S : Finset ι, S.Nonempty → S.card ≤ r → ∀ α : ι → ℝ, (∀ i, 0 ≤ α i) →
        ∑ i ∈ S, α i = 1 → (∀ i ∈ S, -h ≤ (bank i).score x) →
          L⁻¹ ^ 2 ≤ ‖∑ i ∈ S, α i • (bank i).grad x‖) := by
  have hreg : ∀ i, ‖(bank i).grad x‖ ≤ L := by
    intro i
    by_contra hcon
    exact hx (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, not_le.1 hcon⟩))))
  have hxs : ∀ i, |(bank i).score x| ≤ L ^ 2 := by
    intro i
    by_contra hcon
    exact hx (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hcon⟩))))
  have hnf : ∀ c ∈ E.clauses, NearFlat bank c x h r (L⁻¹ ^ 4) := by
    intro c hc
    by_contra hcon
    exact hx (Or.inl (Or.inr ⟨c, hc, hcon⟩))
  refine ⟨hreg, hxs, hnf, ?_⟩
  intro S hne hcard α hα hsum hsc
  by_contra hcon
  exact hx (Or.inr ⟨hreg, S, hne, hcard, α, hα, hsum, hsc, not_le.1 hcon⟩)

end NotIrr

/-! ### Monotonicity in the relaxation and an ENNReal division step -/

section Assembly

variable {d : ℕ}

/-- Relaxing a gate's threshold keeps it passing. -/
lemma pass_mono {g : Gate d} {u v : ℝ} (huv : u ≤ v) {x : Sp d} (hp : g.Pass u x) :
    g.Pass v x := by
  unfold Gate.Pass at *
  linarith

/-- A positive event is monotone in the relaxation. -/
lemma set_mono {ι : Type*} (bank : ι → Gate d) (E : PosEvent ι) {u v : ℝ} (huv : u ≤ v) :
    E.set bank u ⊆ E.set bank v := by
  rintro x ⟨c, hc, hall⟩
  exact ⟨c, hc, fun i hi => pass_mono huv (hall i hi)⟩

/-- Dividing a Markov-type inequality by `ofReal p`. -/
lemma ofReal_div_aux {p k : ℝ} (hp : 0 < p) {X Y : ENNReal}
    (h : ENNReal.ofReal p * X ≤ ENNReal.ofReal k * Y) :
    X ≤ ENNReal.ofReal (k / p) * Y := by
  have hpos : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  calc X = (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal p * X) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    _ ≤ (ENNReal.ofReal p)⁻¹ * (ENNReal.ofReal k * Y) := by gcongr
    _ = ENNReal.ofReal (k / p) * Y := by
        rw [ENNReal.ofReal_div_of_pos hp, ENNReal.div_eq_inv_mul]
        ring

end Assembly

theorem stability_quant (r : ℕ) (hr : 1 ≤ r) : ∃ c Cf : ℝ, 0 < c ∧ 0 ≤ Cf ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (bank : ι → Gate d) (E A : PosEvent ι) (w : ℕ)
      {L δ h : ℝ}, 4 ≤ L → 0 < δ → δ ≤ h → h ≤ L⁻¹ ^ 2 →
      8 * L ^ 2 * δ < h / (16 * L ^ 2) →
      (∀ cl ∈ E.clauses, cl.card ≤ w) →
      0 < pGood c L r (Fintype.card ι) w →
      γ d (E.set bank δ \ A.set bank h) ≤
        ENNReal.ofReal (1 + (8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ)) /
            pGood c L r (Fintype.card ι) w) * γ d (E.set bank 0 \ A.set bank 0) +
          ENNReal.ofReal (irrBound Cf L h r (Fintype.card ι) E.clauses.card w) := by
  obtain ⟨c, hc0, hsb⟩ := small_ball_proj r
  obtain ⟨Cf, hCf0, hnf⟩ := nearFlat_fail_prob r hr
  refine ⟨c, Cf, hc0, hCf0, ?_⟩
  intro d ι _ bank E A w L δ h hL hδ hδh hhL huv hw hp
  have hL0 : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hh : 0 < h := lt_of_lt_of_le hδ hδh
  have hu : 0 < 8 * L ^ 2 * δ := by positivity
  have huv' : 8 * L ^ 2 * δ ≤ h / (16 * L ^ 2) := huv.le
  have hk : 0 < h / (16 * L ^ 2) - 8 * L ^ 2 * δ := by linarith
  have hkpos : 0 ≤ 8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) :=
    div_nonneg hu.le hk.le
  have hρ1 : (8 * L ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hρpos : (0 : ℝ) < (8 * L ^ 3)⁻¹ := by positivity
  -- the small-ball input in the form used by `slice_good`
  have hsb' : ∀ (V : Submodule ℝ (Sp d)) (u : Sp d), Module.finrank ℝ V ≤ r → u ∈ V → ‖u‖ = 1 →
      ENNReal.ofReal (c * ((8 * L ^ 3)⁻¹) ^ r) ≤
        γ d {z | ‖V.starProjection z - u‖ ≤ (8 * L ^ 3)⁻¹} :=
    fun V u hV huV hun => hsb d V hV u huV hun _ hρpos hρ1
  set p := pGood c L r (Fintype.card ι) w with hpdef
  set k := 8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) with hkdef
  set B : Set (Sp d) := E.set bank 0 \ A.set bank 0 with hBdef
  set S : Set (Sp d × Sp d) := Ssl bank E A δ h L with hSdef
  set M : Set (Sp d) := {x : Sp d | ENNReal.ofReal p ≤ γ d (Prod.mk x ⁻¹' S)} with hMdef
  set I : Set (Sp d) := irrSet bank E h L r with hIdef
  -- Step 1: the arc bound for the pair set
  have hBm : MeasurableSet B :=
    (posEvent_measurableSet bank E 0).diff (posEvent_measurableSet bank A 0)
  have hvle : h / (16 * L ^ 2) ≤ Real.pi := by
    have h1 : h / (16 * L ^ 2) ≤ h := div_le_self hh.le (by nlinarith)
    have h2 : h ≤ 1 := by
      have : L⁻¹ ^ 2 ≤ 1 := by
        have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
        have : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
        nlinarith
      linarith
    linarith [Real.pi_gt_three]
  have harc : ((γ d).prod (γ d)) S ≤ ENNReal.ofReal k * γ d B := by
    refine arc_bound B hBm hu huv hvle S (Ssl_measurable bank E A δ h L) ?_
    intro q hq
    obtain ⟨hx0, hxA, hreg, c', hc', hpass, hnear, hzb⟩ := hq
    have hxs : ∀ i, |(bank i).score q.1| ≤ L ^ 2 := fun i => (hreg i).2
    refine ⟨fun hb => hx0 hb.1, fun t ht => ?_⟩
    have hrot := rotation_keeps bank c' A q.1 q.2 (δ := δ) (h := h) (L := L) (by linarith) hδ hδh
      hhL huv' hpass hnear hzb hxs hxA t ht
    exact ⟨⟨c', hc', hrot.1⟩, hrot.2⟩
  -- Step 2: Markov's inequality for the slices of the pair set
  have hmarkov : ENNReal.ofReal p * γ d M ≤ ((γ d).prod (γ d)) S := by
    rw [Measure.prod_apply (Ssl_measurable bank E A δ h L)]
    exact mul_meas_ge_le_lintegral₀
      (measurable_measure_prodMk_left (Ssl_measurable bank E A δ h L)).aemeasurable _
  -- Step 3: every point of `E_δ \ A_h` lies in `B`, in `M` or in the irregular set
  have hcover : E.set bank δ \ A.set bank h ⊆ (B ∪ M) ∪ I := by
    rintro x ⟨hxδ, hxA⟩
    by_cases hx0 : x ∈ E.set bank 0
    · exact Or.inl (Or.inl ⟨hx0, fun hA0 => hxA (set_mono bank A hh.le hA0)⟩)
    by_cases hxI : x ∈ I
    · exact Or.inr hxI
    obtain ⟨hreg, hxs, hnf', hsep⟩ := not_irrSet_props bank E h L r hxI
    exact Or.inl (Or.inr (slice_good r hr hL hδh bank E A w hw hsb' hp x hxδ hx0 hxA
      hreg hxs hnf' hsep))
  -- Step 4: the irregular set
  have hIle := irrSet_measure bank E hr hL hh.le hCf0 w (hnf d bank E.clauses w hw hh (by positivity))
  -- Step 5: combine
  have hMle := ofReal_div_aux hp (hmarkov.trans harc)
  calc γ d (E.set bank δ \ A.set bank h) ≤ γ d ((B ∪ M) ∪ I) := measure_mono hcover
    _ ≤ γ d (B ∪ M) + γ d I := measure_union_le _ _
    _ ≤ (γ d B + γ d M) + γ d I := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (γ d B + ENNReal.ofReal (k / p) * γ d B) +
          ENNReal.ofReal (irrBound Cf L h r (Fintype.card ι) E.clauses.card w) :=
        add_le_add (add_le_add le_rfl hMle) hIle
    _ = ENNReal.ofReal (1 + k / p) * γ d B +
          ENNReal.ofReal (irrBound Cf L h r (Fintype.card ι) E.clauses.card w) := by
        rw [ENNReal.ofReal_add zero_le_one (div_nonneg hkpos hp.le), ENNReal.ofReal_one]
        ring

end GwExponent
