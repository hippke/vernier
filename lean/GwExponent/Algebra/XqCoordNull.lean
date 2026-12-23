-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqSplit
import GwExponent.Algebra.XqChaos

/-!
# Part Xq: the proxy dominates the null probability (package `XqCoordNull`)

Source: `CROSSCORR.md` sect. 2, "p := P₀(T = 1) ≤ p̂ (Markov, and Y_s independent of
Y_b under P₀)". Coordinate form: `gNull κ {z | η ≤ ∑ aᵢ zᵢ²} ≤ xqCProxy a a0 t η` for `t ≥ 0`, `4 t a0 ≤ 1`.
Also `0 < p̂ ≤ 1`.

Proof plan.
* `xq_cproxy_nonneg` / `xq_cproxy_le_one`: `0 ≤ xqG _ _ _ ≤ 1` (`min_le_left`; `le_min` with `Real.exp_pos` and
  `xqMs ≥ 0` (product of `exp / sqrt ≥ 0`: `Finset.prod_nonneg`, `div_nonneg`, `Real.sqrt_nonneg`)), `integral_nonneg`,
  `integral_mono` against the constant `1` (integrable: bounded continuous on a probability measure,
  `Integrable.mono' (integrable_const 1)`), `integral_const`, `measure_univ`.
  `gNull κ` is a probability measure (`Measure.pi` of `gaussianReal`): `inferInstance` after `unfold gNull`.
* `xq_cproxy_pos`: the integrand is `> 0` everywhere (`lt_min one_pos (mul_pos (Real.exp_pos _) hMs)`, `xqMs > 0`
  since every factor is `exp/√(·) > 0`, `1 - 2 t aᵢ ≥ 1/2` on small `i` by `xq_one_sub_ge` with `4t|aᵢ| ≤ 4 t a0 ≤ 1`);
  `integral_pos_iff_support_of_nonneg` (support = univ, `measure_univ = 1 > 0`).
* `xq_coord_null`: `classical`; `p i := i ∈ xqBig a a0`. `xq_split_prob p` (the set is closed, hence measurable:
  `isClosed_le continuous_const (by fun_prop)`). For fixed `zb`, rewrite
  `∑ᵢ aᵢ (xqJoin p zb zs i)² = ∑_{i:big} aᵢ zbᵢ² + ∑_{i:¬big} aᵢ ((zsᵢ + 0)² - 1) + xqTrS a a0`
  (`Fintype.sum_subtype_add_sum_subtype p`, `Finset.sum_subtype` for `xqTrS` over `xqSmall = univ.filter (¬ big)`),
  so the inner set is `{zs | x(zb) ≤ ∑_{¬big} aᵢ((zsᵢ+0)² - 1)}` with `x(zb) = η - xqTrS - ∑_{big} aᵢ zbᵢ²`.
  `xq_chaos_tilt` with `m = 0` (`φ = 0`, `max 0 0 = 0`, `exp 0 = 1`) bounds it by `ofReal (xqG (Ms) t (x zb))`
  (the product over the subtype is `xqMs`: `Finset.prod_subtype`). Integrate: `lintegral_mono`,
  `← ofReal_integral_eq_lintegral_ofReal` (integrable, nonneg), and `xq_split_integral p` turns
  `∫ zb, xqG(..)(η - trS - ∑_{big} aᵢ zbᵢ²) dgNull_p` into `xqCProxy` (`xqYb a a0 z = ∑_{i : big} aᵢ (z i)²`
  by `Finset.sum_subtype`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ]

/-- `gNull κ` is a probability measure. -/
private instance xq_gNull_prob : IsProbabilityMeasure (gNull κ) := by
  unfold gNull; infer_instance

/-- The small-part constant `M_s` is nonnegative. -/
private lemma xq_ms_nonneg (a : κ → ℝ) (a0 t : ℝ) : 0 ≤ xqMs a a0 t :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- The semi-Chernoff function is nonnegative when `M_s ≥ 0`. -/
private lemma xq_G_nonneg {Ms : ℝ} (hMs : 0 ≤ Ms) (t x : ℝ) : 0 ≤ xqG Ms t x :=
  le_min zero_le_one (mul_nonneg (Real.exp_pos _).le hMs)

/-- The semi-Chernoff function is at most `1`. -/
private lemma xq_G_le_one (Ms t x : ℝ) : xqG Ms t x ≤ 1 := min_le_left _ _

/-- The proxy integrand is continuous in `z`. -/
private lemma xq_cproxy_cont (a : κ → ℝ) (a0 t η : ℝ) :
    Continuous fun z : κ → ℝ => xqG (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z) := by
  unfold xqG xqYb
  fun_prop

/-- The proxy integrand is integrable (bounded and continuous on a probability space). -/
private lemma xq_cproxy_integrable (a : κ → ℝ) (a0 t η : ℝ) :
    Integrable (fun z : κ → ℝ => xqG (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z)) (gNull κ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (xq_cproxy_cont a a0 t η).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (xq_G_nonneg (xq_ms_nonneg a a0 t) _ _)]
  exact xq_G_le_one _ _ _

theorem xq_cproxy_nonneg (a : κ → ℝ) (a0 t η : ℝ) : 0 ≤ xqCProxy a a0 t η := by
  exact integral_nonneg fun _ => xq_G_nonneg (xq_ms_nonneg a a0 t) _ _

theorem xq_cproxy_le_one (a : κ → ℝ) (a0 t η : ℝ) : xqCProxy a a0 t η ≤ 1 := by
  have h := integral_mono (xq_cproxy_integrable a a0 t η) (integrable_const (1 : ℝ))
    (fun z => xq_G_le_one (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z))
  simpa [xqCProxy] using h

/-- On small coordinates, `4 t |aᵢ| ≤ 1`. -/
private lemma xq_small_bound (a : κ → ℝ) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1)
    {i : κ} (hi : i ∈ xqSmall a a0) : 4 * t * |a i| ≤ 1 := by
  have hi' : ¬ a0 < |a i| := by simpa [xqSmall] using hi
  have : |a i| ≤ a0 := not_lt.mp hi'
  calc 4 * t * |a i| ≤ 4 * t * a0 := by gcongr
    _ ≤ 1 := hta

/-- `M_s > 0` when `4 t a0 ≤ 1`. -/
private lemma xq_ms_pos (a : κ → ℝ) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) :
    0 < xqMs a a0 t := by
  refine Finset.prod_pos fun i hi => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 ?_)
  have := xq_one_sub_ge ht (xq_small_bound a ht hta hi)
  linarith

theorem xq_cproxy_pos (a : κ → ℝ) {a0 t : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) (η : ℝ) :
    0 < xqCProxy a a0 t η := by
  have hMs := xq_ms_pos a ht hta
  refine (integral_pos_iff_support_of_nonneg (fun _ => xq_G_nonneg hMs.le _ _)
    (xq_cproxy_integrable a a0 t η)).2 ?_
  have : Function.support (fun z : κ → ℝ => xqG (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z))
      = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    exact (lt_min one_pos (mul_pos (Real.exp_pos _) hMs)).ne'
  rw [this]
  simp

/-- For fixed big coordinates, the null probability of the small coordinates is bounded by the
semi-Chernoff function (chaos tilt at `m = 0`). -/
private lemma xq_coord_null_inner (a : κ → ℝ) {a0 t η : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1)
    (p : κ → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ i ∈ xqBig a a0)
    (zb : {i // p i} → ℝ) :
    gNull {i // ¬ p i}
      {zs | xqJoin p zb zs ∈ {z : κ → ℝ | η ≤ ∑ i, a i * z i ^ 2}} ≤
      ENNReal.ofReal (xqG (xqMs a a0 t) t (η - xqTrS a a0 - ∑ i : {i // p i}, a i * zb i ^ 2)) := by
  have hsmall : ∀ i, ¬ p i ↔ i ∈ xqSmall a a0 := fun i => by
    simp [xqSmall, xqBig, hp]
  have hha : ∀ i : {i // ¬ p i}, 4 * t * |a i.1| ≤ 1 := fun i =>
    xq_small_bound a ht hta ((hsmall i.1).1 i.2)
  have key := xq_chaos_tilt (fun i : {i // ¬ p i} => a i.1) (fun _ => 0) ht hha
    (η - xqTrS a a0 - ∑ i : {i // p i}, a i * zb i ^ 2)
  have hsub : ∑ i : {i // ¬ p i}, a i.1 = xqTrS a a0 := by
    unfold xqTrS
    rw [Finset.sum_subtype (xqSmall a a0) (p := fun i => ¬ p i) (fun i => (hsmall i).symm)]
  have hprod : ∏ i : {i // ¬ p i}, Real.exp (-(t * a i.1)) / Real.sqrt (1 - 2 * t * a i.1)
      = xqMs a a0 t := by
    unfold xqMs
    rw [Finset.prod_subtype (xqSmall a a0) (p := fun i => ¬ p i) (fun i => (hsmall i).symm)
      (fun i => Real.exp (-(t * a i)) / Real.sqrt (1 - 2 * t * a i))]
  have hset : {zs : {i // ¬ p i} → ℝ | xqJoin p zb zs ∈ {z : κ → ℝ | η ≤ ∑ i, a i * z i ^ 2}} =
      {z | (η - xqTrS a a0 - ∑ i : {i // p i}, a i * zb i ^ 2) ≤
        ∑ i : {i // ¬ p i}, a i.1 * ((z i + (fun _ => (0:ℝ)) i) ^ 2 - 1)} := by
    ext zs
    simp only [Set.mem_ofPred_eq, add_zero]
    have h1 : ∑ i, a i * xqJoin p zb zs i ^ 2 =
        ∑ i : {i // p i}, a i * zb i ^ 2 + ∑ i : {i // ¬ p i}, a i * zs i ^ 2 := by
      rw [← Fintype.sum_subtype_add_sum_subtype p]
      congr 1
      · exact Fintype.sum_congr _ _ fun i => by simp [xqJoin, i.2]
      · exact Fintype.sum_congr _ _ fun i => by simp [xqJoin, i.2]
    have h2 : ∑ i : {i // ¬ p i}, a i.1 * (zs i ^ 2 - 1) =
        ∑ i : {i // ¬ p i}, a i * zs i ^ 2 - xqTrS a a0 := by
      rw [← hsub, ← Finset.sum_sub_distrib]
      exact Fintype.sum_congr _ _ fun i => by ring
    rw [h1, h2]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 1
  simp only [hprod, mul_zero, zero_div, Finset.sum_const_zero, max_self, Real.exp_zero,
    one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  unfold xqG
  rfl

/-- The null probability, for a generic predicate `p` describing the big coordinates. -/
private lemma xq_coord_null_aux (a : κ → ℝ) {a0 t η : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1)
    (p : κ → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ i ∈ xqBig a a0) :
    gNull κ {z | η ≤ ∑ i, a i * z i ^ 2} ≤ ENNReal.ofReal (xqCProxy a a0 t η) := by
  have hE : MeasurableSet {z : κ → ℝ | η ≤ ∑ i, a i * z i ^ 2} :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [xq_split_prob p _ hE]
  let f : ({i // p i} → ℝ) → ℝ := fun zb =>
    xqG (xqMs a a0 t) t (η - xqTrS a a0 - ∑ i : {i // p i}, a i * zb i ^ 2)
  have hfc : Continuous f := by
    simp only [f, xqG]; fun_prop
  have hfnn : ∀ zb, 0 ≤ f zb := fun zb => xq_G_nonneg (xq_ms_nonneg a a0 t) _ _
  have hfle : ∀ zb, f zb ≤ 1 := fun zb => xq_G_le_one _ _ _
  have hfint : Integrable f (gNull {i // p i}) := by
    have : IsProbabilityMeasure (gNull {i // p i}) := xq_gNull_prob
    refine Integrable.mono' (integrable_const (1 : ℝ)) hfc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn z)]
    exact hfle z
  have h1 : ∫⁻ zb, gNull {i // ¬ p i} {zs | xqJoin p zb zs ∈ {z : κ → ℝ | η ≤ ∑ i, a i * z i ^ 2}}
        ∂(gNull {i // p i}) ≤ ∫⁻ zb, ENNReal.ofReal (f zb) ∂(gNull {i // p i}) :=
    lintegral_mono fun zb => xq_coord_null_inner a ht hta p hp zb
  refine h1.trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hfnn),
    ← xq_split_integral p f hfc.measurable]
  have hpt : ∀ z : κ → ℝ, f (fun i => z i.1) =
      xqG (xqMs a a0 t) t (η - xqTrS a a0 - xqYb a a0 z) := by
    intro z
    have hsum : ∑ i : {i // p i}, a i * z i ^ 2 = xqYb a a0 z := by
      unfold xqYb
      exact (Finset.sum_subtype (xqBig a a0) (p := p) (fun i => (hp i).symm)
        (fun i => a i * z i ^ 2)).symm ▸ rfl
    simp only [f, hsum]
  exact congrArg ENNReal.ofReal (integral_congr_ae (Filter.Eventually.of_forall hpt))

theorem xq_coord_null (a : κ → ℝ) {a0 t η : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1) :
    gNull κ {z | η ≤ ∑ i, a i * z i ^ 2} ≤ ENNReal.ofReal (xqCProxy a a0 t η) := by
  classical
  exact xq_coord_null_aux a ht hta (fun i => i ∈ xqBig a a0) (fun _ => Iff.rfl)

end GwExponent.Algebra
