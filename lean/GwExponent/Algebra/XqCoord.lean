-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqCoordNull
import GwExponent.Algebra.XqBig

/-!
# Part Xq: Thm CC (i), general coordinate form (package `XqCoord`)

Source: `CROSSCORR.md` Thm CC (i), Steps 1-2 (before the footprint algebra of Step 3).
Independent `zᵢ ∼ N(0,1)`, eigenvalues `a`, signal coordinates `m`, split level `a0 ≥ 0`, `t ≥ 0`, `4 t a0 ≤ 1`,
any `λ > 1` with `λ mᵢ² < 1` for the big `i`:
  `P(η ≤ ∑ aᵢ (zᵢ + mᵢ)²) ≤ e^{max(φ, 0)} p̂^{1 - 1/λ} exp(∑_{big} λ mᵢ⁴ / (4 (1 - λ mᵢ²)))`.

Proof plan (`classical`, `p i := i ∈ xqBig a a0`, `β = {i // p i}`, `σ = {i // ¬ p i}`).
1. `xq_split_prob p` (closed set). For fixed `zb`:
   `∑ᵢ aᵢ (xqJoin p zb zs i + mᵢ)² = ∑_{β} aᵢ (zbᵢ + mᵢ)² + ∑_{σ} aᵢ ((zsᵢ + mᵢ)² - 1) + xqTrS a a0`
   (`Fintype.sum_subtype_add_sum_subtype`, `Finset.sum_subtype` with `xqSmall = univ.filter (¬ p)`).
2. `xq_chaos_tilt` on `σ` (coefficients `4 t |aᵢ| ≤ 4 t a0 ≤ 1` since `|aᵢ| ≤ a0` off `xqBig`) with shift `m|σ`:
   the inner measure is `≤ ofReal (e^{max φ 0} G(zb + m|β))`, where
   `G w := xqG (xqMs a a0 t) t (η - xqTrS a a0 - ∑_{i:β} aᵢ wᵢ²)` and `φ = xqPhi a a0 t m` (sum over `σ` =
   sum over `xqSmall` by `Finset.sum_subtype`; same for the product `xqMs`).
3. `lintegral_mono`, `lintegral_const_mul` (measurable): the probability is `≤ ofReal(e^{max φ 0}) * ∫⁻ ofReal (G (zb + m|β))`.
4. `xq_big_holder` on `β` with `G` (measurable: continuous; `0 ≤ G ≤ 1`; depends on `|wᵢ|` only since `wᵢ² = |wᵢ|²`)
   and the shift `m|β` (hypothesis `hm`).
5. `∫ G dgNull_β = xqCProxy a a0 t η` by `xq_split_integral p` (`xqYb a a0 z = ∑_{i:β} aᵢ zᵢ²`, `Finset.sum_subtype`);
   the exponent sum over `β` equals the sum over `xqBig a a0` (`Finset.sum_subtype`).
   Combine with `ENNReal.ofReal_mul` (all factors `≥ 0`) and `mul_assoc`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {κ : Type*} [Fintype κ]

section
open Classical

/-- The `Fintype` instance on the big indices, chosen to agree with the one used by `xq_split_*`. -/
private noncomputable instance (priority := high) fintypeBig (a : κ → ℝ) (a0 : ℝ) :
    Fintype {i // i ∈ xqBig a a0} := Subtype.fintype _

/-- Membership in `xqSmall` is the negation of membership in `xqBig`. -/
private lemma mem_small_iff (a : κ → ℝ) (a0 : ℝ) (i : κ) : i ∈ xqSmall a a0 ↔ ¬ i ∈ xqBig a a0 := by
  simp [xqSmall, xqBig]

/-- The sum over `xqBig` is the sum over the subtype of big indices. -/
private lemma sum_big_eq (a : κ → ℝ) (a0 : ℝ) (f : κ → ℝ) :
    ∑ i ∈ xqBig a a0, f i = ∑ i : {i // i ∈ xqBig a a0}, f i.1 :=
  Finset.sum_subtype (xqBig a a0) (fun _ => Iff.rfl) f

/-- The sum over `xqSmall` is the sum over the subtype of non-big indices. -/
private lemma sum_small_eq (a : κ → ℝ) (a0 : ℝ) (f : κ → ℝ) :
    ∑ i ∈ xqSmall a a0, f i = ∑ i : {i // ¬ i ∈ xqBig a a0}, f i.1 :=
  Finset.sum_subtype (xqSmall a a0) (fun i => mem_small_iff a a0 i) f

/-- The product over `xqSmall` is the product over the subtype of non-big indices. -/
private lemma prod_small_eq (a : κ → ℝ) (a0 : ℝ) (f : κ → ℝ) :
    ∏ i ∈ xqSmall a a0, f i = ∏ i : {i // ¬ i ∈ xqBig a a0}, f i.1 :=
  Finset.prod_subtype (xqSmall a a0) (fun i => mem_small_iff a a0 i) f

/-- Splitting the quadratic form of the shifted point along big / small coordinates. -/
private lemma form_split (a m : κ → ℝ) (a0 : ℝ) (zb : {i // i ∈ xqBig a a0} → ℝ)
    (zs : {i // ¬ i ∈ xqBig a a0} → ℝ) :
    ∑ i, a i * (xqJoin (fun i => i ∈ xqBig a a0) zb zs i + m i) ^ 2 =
      ∑ i : {i // i ∈ xqBig a a0}, a i.1 * (zb i + m i.1) ^ 2 +
        ∑ i : {i // ¬ i ∈ xqBig a a0}, a i.1 * ((zs i + m i.1) ^ 2 - 1) + xqTrS a a0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ xqBig a a0)]
  have h1 : ∀ i : {i // i ∈ xqBig a a0},
      a i.1 * (xqJoin (fun i => i ∈ xqBig a a0) zb zs i.1 + m i.1) ^ 2 = a i.1 * (zb i + m i.1) ^ 2 := by
    intro i; simp [xqJoin, i.2]
  have h2 : ∀ i : {i // ¬ i ∈ xqBig a a0},
      a i.1 * (xqJoin (fun i => i ∈ xqBig a a0) zb zs i.1 + m i.1) ^ 2 = a i.1 * (zs i + m i.1) ^ 2 := by
    intro i; simp [xqJoin, i.2]
  simp only [h1, h2, xqTrS, sum_small_eq, mul_sub, Finset.sum_sub_distrib, mul_one]
  ring

/-- Conditionally on the big coordinates, the small chaos is bounded by the tilted semi-Chernoff function. -/
private lemma inner_bound (a m : κ → ℝ) {a0 t η : ℝ} (ht : 0 ≤ t) (hta : 4 * t * a0 ≤ 1)
    (zb : {i // i ∈ xqBig a a0} → ℝ) :
    gNull {i // ¬ i ∈ xqBig a a0}
        {zs | xqJoin (fun i => i ∈ xqBig a a0) zb zs ∈ {z : κ → ℝ | η ≤ ∑ i, a i * (z i + m i) ^ 2}} ≤
      ENNReal.ofReal (Real.exp (max (xqPhi a a0 t m) 0) *
        xqG (xqMs a a0 t) t
          (η - xqTrS a a0 - ∑ i : {i // i ∈ xqBig a a0}, a i.1 * (zb i + m i.1) ^ 2)) := by
  have ha : ∀ i : {i // ¬ i ∈ xqBig a a0}, 4 * t * |a i.1| ≤ 1 := by
    intro i
    have : |a i.1| ≤ a0 := by simpa [xqBig] using i.2
    calc 4 * t * |a i.1| ≤ 4 * t * a0 := by gcongr
      _ ≤ 1 := hta
  have key := xq_chaos_tilt (fun i : {i // ¬ i ∈ xqBig a a0} => a i.1)
    (fun i : {i // ¬ i ∈ xqBig a a0} => m i.1) ht ha
    (η - xqTrS a a0 - ∑ i : {i // i ∈ xqBig a a0}, a i.1 * (zb i + m i.1) ^ 2)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg (gNull _) (Set.ext fun zs => ?_)
    simp only [Set.mem_ofPred_eq, form_split]
    constructor <;> intro h <;> linarith
  · simp only [xqPhi, xqG, xqMs, sum_small_eq, prod_small_eq]

theorem xq_coord_general (a m : κ → ℝ) {a0 t η lam : ℝ} (ha0 : 0 ≤ a0) (ht : 0 ≤ t)
    (hta : 4 * t * a0 ≤ 1) (hlam : 1 < lam) (hm : ∀ i ∈ xqBig a a0, lam * m i ^ 2 < 1) :
    gNull κ {z | η ≤ ∑ i, a i * (z i + m i) ^ 2} ≤
      ENNReal.ofReal (Real.exp (max (xqPhi a a0 t m) 0) * xqCProxy a a0 t η ^ (1 - 1 / lam) *
        Real.exp (∑ i ∈ xqBig a a0, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))) := by
  classical
  set E : Set (κ → ℝ) := {z | η ≤ ∑ i, a i * (z i + m i) ^ 2} with hE
  have hEm : MeasurableSet E := (isClosed_le continuous_const (by fun_prop)).measurableSet
  set c : ℝ := Real.exp (max (xqPhi a a0 t m) 0) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  -- the semi-Chernoff function of the big coordinates
  set G : ({i // i ∈ xqBig a a0} → ℝ) → ℝ := fun w =>
    xqG (xqMs a a0 t) t (η - xqTrS a a0 - ∑ i : {i // i ∈ xqBig a a0}, a i.1 * w i ^ 2) with hG
  have hGm : Measurable G := by
    simp only [hG, xqG]; fun_prop
  have hMs : 0 ≤ xqMs a a0 t := by
    unfold xqMs
    exact Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hG0 : ∀ w, 0 ≤ G w := fun w => le_min zero_le_one (mul_nonneg (Real.exp_pos _).le hMs)
  have hG1 : ∀ w, G w ≤ 1 := fun w => min_le_left _ _
  have hGe : ∀ z w : {i // i ∈ xqBig a a0} → ℝ, (∀ i, |z i| = |w i|) → G z = G w := by
    intro z w h
    have hs : ∑ i : {i // i ∈ xqBig a a0}, a i.1 * z i ^ 2 = ∑ i : {i // i ∈ xqBig a a0}, a i.1 * w i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← sq_abs (z i), h i, sq_abs]
    simp only [hG, hs]
  have hm' : ∀ i : {i // i ∈ xqBig a a0}, lam * m i.1 ^ 2 < 1 := fun i => hm i.1 i.2
  have hholder := xq_big_holder G hGm hG0 hG1 hGe (fun i : {i // i ∈ xqBig a a0} => m i.1) hlam hm'
  -- identify the integral of `G` with the proxy
  have hproxy : ∫ w, G w ∂(gNull {i // i ∈ xqBig a a0}) = xqCProxy a a0 t η := by
    have hsi : ∫ z, G (fun i => z i.1) ∂(gNull κ) = ∫ w, G w ∂(gNull {i // i ∈ xqBig a a0}) :=
      xq_split_integral (fun i => i ∈ xqBig a a0) G hGm
    rw [← hsi]
    unfold xqCProxy
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hG, xqYb, sum_big_eq]
  have hbig : ∑ i ∈ xqBig a a0, lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)) =
      ∑ i : {i // i ∈ xqBig a a0}, lam * m i.1 ^ 4 / (4 * (1 - lam * m i.1 ^ 2)) :=
    sum_big_eq a a0 (fun i => lam * m i ^ 4 / (4 * (1 - lam * m i ^ 2)))
  rw [hproxy] at hholder
  rw [hbig]
  calc gNull κ E = ∫⁻ zb, gNull {i // ¬ i ∈ xqBig a a0} {zs | xqJoin (fun i => i ∈ xqBig a a0) zb zs ∈ E} ∂(gNull {i // i ∈ xqBig a a0}) :=
        xq_split_prob (fun i => i ∈ xqBig a a0) E hEm
    _ ≤ ∫⁻ zb, ENNReal.ofReal c * ENNReal.ofReal
          (G (zb + fun i : {i // i ∈ xqBig a a0} => m i.1)) ∂(gNull {i // i ∈ xqBig a a0}) := by
        refine lintegral_mono fun zb => ?_
        rw [← ENNReal.ofReal_mul hc0]
        refine (inner_bound a m ht hta zb).trans (le_of_eq ?_)
        simp only [hG, hc, Pi.add_apply]
    _ = ENNReal.ofReal c * ∫⁻ zb, ENNReal.ofReal
          (G (zb + fun i : {i // i ∈ xqBig a a0} => m i.1)) ∂(gNull {i // i ∈ xqBig a a0}) := by
        rw [lintegral_const_mul]
        exact (hGm.comp (measurable_id.add_const _)).ennreal_ofReal
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (xqCProxy a a0 t η ^ (1 - 1 / lam) *
          Real.exp (∑ i : {i // i ∈ xqBig a a0}, lam * m i.1 ^ 4 / (4 * (1 - lam * m i.1 ^ 2)))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc0, mul_assoc]

end

end GwExponent.Algebra
