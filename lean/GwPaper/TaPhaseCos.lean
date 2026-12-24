-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ta: port of the cos² retained-power law (COS2)

Verbatim port of `PruneTree/PhaseCos.lean` (proved in Vernier's `PruneTree` library), with the
namespace changed to `GwPaper.Ct` and every name prefixed `ta_` (no clash with `PruneTree`). Status: proved (complete),
no package needed.


`PruneTree.phase_loss` bounds the TRUE retained power of a template by its metric mismatch,
`|Σ w e^{iX}|² ≥ 1 - V` with `V` the weighted variance of the phase error. This file proves the tighter law used by
certificates with `retained_power_law = cos2/1`:

* `ta_cos_tangent`: for `0 ≤ a ≤ π/2` there is a slope `k ≥ 0` with `cos a - k (x² - a²) ≤ cos x` for every real `x`
  (the tangent of the convex function `s ↦ cos √s` at `s = a²` lies below `cos √(x²)`; for `a > 0`, `k = sin a / (2a)`).
* `ta_phase_loss_cos`: weights `w ≥ 0`, `Σ w = 1`, phases `X`, any reference phase `c`; if `Σ w (X - c)² ≤ a²` and
  `0 ≤ a ≤ π/2`, then `cos² a ≤ |Σ w e^{iX}|²`. No bound on the individual `|X - c|` is needed.
* `ta_phase_loss_cos_groups`: the semicoherent form. Groups `g` with weights `v ≥ 0`, `Σ v = 1`, per-group sample weights
  `w g ≥ 0` summing to 1, per-group reference phases `c g`; if the AVERAGED mismatch
  `Σ_g v_g Σ_i w_{g,i} (X_{g,i} - c_g)² ≤ a²`, `0 ≤ a ≤ π/2`, then
  `cos² a ≤ Σ_g v_g |Σ_i w_{g,i} e^{i X_{g,i}}|²`. (Lemma SC-BCC with the cos² law: the semicoherent metric is the
  average of the group metrics, and Minkowski gives `(√(μ t) + σ_e)²` as the bound `a²` of the averaged mismatch.)
* `ta_phase_loss_cos_sqrt`: the same with `a = √m` for any `m ≤ (π/2)²`, the form evaluated by the certifier
  (`retained ≥ cos²(√m)` for `m ≤ π²/4`, and `retained ≥ 0` beyond, which needs no lemma).
-/

open Real Finset MeasureTheory intervalIntegral

namespace GwPaper.Ct

/-- Concavity of `sin` on `[0, π]` at the chord through `0` and `a`: `sin t ≥ (sin a / a) t` on `[0, a]`. -/
lemma ta_sin_chord_le {a t : ℝ} (ha : 0 < a) (haπ : a ≤ π) (ht0 : 0 ≤ t) (hta : t ≤ a) :
    sin a / a * t ≤ sin t := by
  have hcc := strictConcaveOn_sin_Icc.concaveOn
  have hx : a ∈ Set.Icc 0 π := ⟨ha.le, haπ⟩
  have hy : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hα : 0 ≤ t / a := div_nonneg ht0 ha.le
  have hβ : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact hta
  have h := hcc.2 hx hy hα hβ (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at h
  have e : t / a * a = t := by field_simp
  rw [e] at h
  calc sin a / a * t = t / a * sin a := by ring
    _ ≤ sin t := h

/-- For `t ≥ a` (and `0 < a ≤ π/2`): `sin t ≤ (sin a / a) t`. -/
lemma ta_sin_le_chord {a t : ℝ} (ha : 0 < a) (haπ : a ≤ π / 2) (hat : a ≤ t) :
    sin t ≤ sin a / a * t := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  by_cases htπ : t ≤ π
  · -- concavity with the chord through 0 and t, evaluated at a
    have hcc := strictConcaveOn_sin_Icc.concaveOn
    have hx : t ∈ Set.Icc 0 π := ⟨ht.le, htπ⟩
    have hy : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
    have hα : 0 ≤ a / t := div_nonneg ha.le ht.le
    have hβ : 0 ≤ 1 - a / t := by rw [sub_nonneg, div_le_one ht]; exact hat
    have h := hcc.2 hx hy hα hβ (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at h
    have e : a / t * t = a := by field_simp
    rw [e] at h
    -- h : a / t * sin t ≤ sin a
    have h2 : a * sin t ≤ t * sin a := by
      have := mul_le_mul_of_nonneg_left h ht.le
      calc a * sin t = t * (a / t * sin t) := by field_simp
        _ ≤ t * sin a := this
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  · -- t > π: sin t ≤ 1 < 2 ≤ (2/π) t ≤ (sin a / a) t (Jordan)
    have htπ : π < t := lt_of_not_ge htπ
    have hJ : 2 / π * a ≤ sin a := mul_le_sin ha.le haπ
    have hk : 2 / π ≤ sin a / a := by rw [le_div_iff₀ ha]; exact hJ
    have h2 : 2 / π * t ≤ sin a / a * t := mul_le_mul_of_nonneg_right hk ht.le
    have h3 : 2 < 2 / π * t := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]; linarith
    linarith [sin_le_one t]

/-- Tangent-line bound of `x ↦ cos x` against `x²` at `a`, for `0 < a ≤ π/2` and `x ≥ 0`. -/
lemma ta_cos_tangent_pos {a x : ℝ} (ha : 0 < a) (haπ : a ≤ π / 2) (hx : 0 ≤ x) :
    cos a - sin a / (2 * a) * (x ^ 2 - a ^ 2) ≤ cos x := by
  set κ := sin a / a with hκ
  have hκ2 : sin a / (2 * a) = κ / 2 := by rw [hκ]; field_simp
  rw [hκ2]
  have hπ : a ≤ π := by linarith [pi_pos]
  have hint1 : IntervalIntegrable (fun t => κ * t) volume a x :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => sin t) volume a x := continuous_sin.intervalIntegrable _ _
  rcases le_total a x with hax | hxa
  · -- ∫_a^x (κ t - sin t) ≥ 0
    have hI : (0 : ℝ) ≤ ∫ t in a..x, (κ * t - sin t) :=
      integral_nonneg hax (fun t ht => by
        have := ta_sin_le_chord ha haπ ht.1
        linarith)
    have hval : (∫ t in a..x, (κ * t - sin t)) = κ * ((x ^ 2 - a ^ 2) / 2) - (cos a - cos x) := by
      rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul, integral_id,
        integral_sin]
    rw [hval] at hI
    linarith
  · -- ∫_x^a (sin t - κ t) ≥ 0
    have hint1' : IntervalIntegrable (fun t => κ * t) volume x a :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hint2' : IntervalIntegrable (fun t => sin t) volume x a := continuous_sin.intervalIntegrable _ _
    have hI : (0 : ℝ) ≤ ∫ t in x..a, (sin t - κ * t) :=
      integral_nonneg hxa (fun t ht => by
        have := ta_sin_chord_le ha hπ (le_trans hx ht.1) ht.2
        linarith)
    have hval : (∫ t in x..a, (sin t - κ * t)) = (cos x - cos a) - κ * ((a ^ 2 - x ^ 2) / 2) := by
      rw [intervalIntegral.integral_sub hint2' hint1', intervalIntegral.integral_const_mul, integral_id,
        integral_sin]
    rw [hval] at hI
    linarith

/-- For `0 ≤ a ≤ π/2` there is `k ≥ 0` with `cos a - k (x² - a²) ≤ cos x` for every real `x`. -/
theorem ta_cos_tangent {a : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π / 2) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x : ℝ, cos a - k * (x ^ 2 - a ^ 2) ≤ cos x := by
  rcases eq_or_lt_of_le ha0 with h0 | hpos
  · refine ⟨1 / 2, by norm_num, fun x => ?_⟩
    rw [← h0]
    have := one_sub_sq_div_two_le_cos (x := x)
    simp only [cos_zero]
    nlinarith
  · refine ⟨sin a / (2 * a), ?_, fun x => ?_⟩
    · have : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos])
      positivity
    · have h := ta_cos_tangent_pos hpos haπ (abs_nonneg x)
      rwa [sq_abs, cos_abs] at h

lemma ta_cos_nonneg_of_le_pi_div_two {a : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π / 2) : 0 ≤ cos a :=
  cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) haπ

/-- Rotation: `(C cos c + S sin c) = Σ w cos (X - c)` and `(C cos c + S sin c)² ≤ C² + S²`. -/
lemma ta_rot_le {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, w i * cos (X i - c)) ^ 2
      ≤ (∑ i ∈ s, w i * cos (X i)) ^ 2 + (∑ i ∈ s, w i * sin (X i)) ^ 2 := by
  set Cc := ∑ i ∈ s, w i * cos (X i)
  set Ss := ∑ i ∈ s, w i * sin (X i)
  have hP : ∑ i ∈ s, w i * cos (X i - c) = Cc * cos c + Ss * sin c := by
    simp only [Cc, Ss, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [cos_sub]; ring
  rw [hP]
  nlinarith [sin_sq_add_cos_sq c, sq_nonneg (Cc * sin c - Ss * cos c)]

/-- Per-group lower bound of `Σ w cos (X - c)` by the tangent. -/
lemma ta_sum_cos_ge {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (c a k : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (hk : ∀ x : ℝ, cos a - k * (x ^ 2 - a ^ 2) ≤ cos x) :
    cos a - k * (∑ i ∈ s, w i * (X i - c) ^ 2 - a ^ 2) ≤ ∑ i ∈ s, w i * cos (X i - c) := by
  have e : cos a - k * (∑ i ∈ s, w i * (X i - c) ^ 2 - a ^ 2)
      = ∑ i ∈ s, w i * (cos a - k * ((X i - c) ^ 2 - a ^ 2)) := by
    have : ∑ i ∈ s, w i * (cos a - k * ((X i - c) ^ 2 - a ^ 2))
        = (∑ i ∈ s, w i) * (cos a + k * a ^ 2) - k * ∑ i ∈ s, w i * (X i - c) ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, h1]; ring
  rw [e]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hk _) (hw i hi))

/-- **cos² retained-power law** (one coherent segment): if the mismatch `Σ w (X - c)²` is at most `a²` with
`0 ≤ a ≤ π/2`, the retained power `|Σ w e^{iX}|²` is at least `cos² a`. -/
theorem ta_phase_loss_cos {ι : Type*} (s : Finset ι) (w X : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (c a : ℝ) (ha0 : 0 ≤ a) (haπ : a ≤ π / 2)
    (hV : ∑ i ∈ s, w i * (X i - c) ^ 2 ≤ a ^ 2) :
    cos a ^ 2 ≤ (∑ i ∈ s, w i * cos (X i)) ^ 2 + (∑ i ∈ s, w i * sin (X i)) ^ 2 := by
  obtain ⟨k, hk0, hk⟩ := ta_cos_tangent ha0 haπ
  have hP := ta_sum_cos_ge s w X c a k hw h1 hk
  have hca := ta_cos_nonneg_of_le_pi_div_two ha0 haπ
  have hge : cos a ≤ ∑ i ∈ s, w i * cos (X i - c) := by
    have : 0 ≤ k * (a ^ 2 - ∑ i ∈ s, w i * (X i - c) ^ 2) := mul_nonneg hk0 (by linarith)
    linarith
  have hsq : cos a ^ 2 ≤ (∑ i ∈ s, w i * cos (X i - c)) ^ 2 := pow_le_pow_left₀ hca hge 2
  exact le_trans hsq (ta_rot_le s w X c)

/-- **cos² retained-power law, semicoherent form** (Lemma SC-BCC with the cos² law): groups `g ∈ G` with weights
`v`, each a coherent sum with weights `w g` and reference phase `c g`. If the averaged mismatch is at most `a²`
(`0 ≤ a ≤ π/2`), the averaged retained power is at least `cos² a`. -/
theorem ta_phase_loss_cos_groups {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (X : γ → ι → ℝ) (c : γ → ℝ) (hv : ∀ g ∈ G, 0 ≤ v g) (hv1 : ∑ g ∈ G, v g = 1)
    (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i) (hw1 : ∀ g ∈ G, ∑ i ∈ s g, w g i = 1) (a : ℝ) (ha0 : 0 ≤ a)
    (haπ : a ≤ π / 2) (hV : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (X g i - c g) ^ 2 ≤ a ^ 2) :
    cos a ^ 2 ≤ ∑ g ∈ G, v g * ((∑ i ∈ s g, w g i * cos (X g i)) ^ 2
      + (∑ i ∈ s g, w g i * sin (X g i)) ^ 2) := by
  obtain ⟨k, hk0, hk⟩ := ta_cos_tangent ha0 haπ
  set P : γ → ℝ := fun g => ∑ i ∈ s g, w g i * cos (X g i - c g) with hPdef
  set V : γ → ℝ := fun g => ∑ i ∈ s g, w g i * (X g i - c g) ^ 2 with hVdef
  have hPg : ∀ g ∈ G, cos a - k * (V g - a ^ 2) ≤ P g := fun g hg =>
    ta_sum_cos_ge (s g) (w g) (X g) (c g) a k (hw g hg) (hw1 g hg) hk
  -- average over groups
  have hsum : cos a - k * (∑ g ∈ G, v g * V g - a ^ 2) ≤ ∑ g ∈ G, v g * P g := by
    have e : cos a - k * (∑ g ∈ G, v g * V g - a ^ 2) = ∑ g ∈ G, v g * (cos a - k * (V g - a ^ 2)) := by
      have : ∑ g ∈ G, v g * (cos a - k * (V g - a ^ 2))
          = (∑ g ∈ G, v g) * (cos a + k * a ^ 2) - k * ∑ g ∈ G, v g * V g := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro g _; ring
      rw [this, hv1]; ring
    rw [e]
    exact Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (hPg g hg) (hv g hg))
  have hca := ta_cos_nonneg_of_le_pi_div_two ha0 haπ
  have hge : cos a ≤ ∑ g ∈ G, v g * P g := by
    have : 0 ≤ k * (a ^ 2 - ∑ g ∈ G, v g * V g) := mul_nonneg hk0 (by simpa [hVdef] using hV)
    linarith
  have hsq : cos a ^ 2 ≤ (∑ g ∈ G, v g * P g) ^ 2 := pow_le_pow_left₀ hca hge 2
  -- Jensen for the square: (Σ v P)² ≤ Σ v P²
  have hJ : (∑ g ∈ G, v g * P g) ^ 2 ≤ ∑ g ∈ G, v g * P g ^ 2 := by
    have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := G) (w := v) (p := P) hv hv1
      (fun g _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  have hR : ∑ g ∈ G, v g * P g ^ 2 ≤ ∑ g ∈ G, v g * ((∑ i ∈ s g, w g i * cos (X g i)) ^ 2
      + (∑ i ∈ s g, w g i * sin (X g i)) ^ 2) :=
    Finset.sum_le_sum (fun g hg => mul_le_mul_of_nonneg_left (ta_rot_le (s g) (w g) (X g) (c g)) (hv g hg))
  linarith

/-- The certifier's form: for an averaged mismatch bound `m ≤ (π/2)²`, the averaged retained power is at least
`cos²(√m)`. -/
theorem ta_phase_loss_cos_sqrt {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (X : γ → ι → ℝ) (c : γ → ℝ) (hv : ∀ g ∈ G, 0 ≤ v g) (hv1 : ∑ g ∈ G, v g = 1)
    (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i) (hw1 : ∀ g ∈ G, ∑ i ∈ s g, w g i = 1) (m : ℝ)
    (hm : m ≤ (π / 2) ^ 2) (hV : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (X g i - c g) ^ 2 ≤ m) :
    cos (√m) ^ 2 ≤ ∑ g ∈ G, v g * ((∑ i ∈ s g, w g i * cos (X g i)) ^ 2
      + (∑ i ∈ s g, w g i * sin (X g i)) ^ 2) := by
  have hV0 : 0 ≤ ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (X g i - c g) ^ 2 :=
    Finset.sum_nonneg (fun g hg => mul_nonneg (hv g hg)
      (Finset.sum_nonneg (fun i hi => mul_nonneg (hw g hg i hi) (sq_nonneg _))))
  have hm0 : 0 ≤ m := le_trans hV0 hV
  have hsq : √m ≤ π / 2 := by
    rw [show π / 2 = √((π / 2) ^ 2) from (sqrt_sq (by linarith [pi_pos])).symm]
    exact sqrt_le_sqrt hm
  refine ta_phase_loss_cos_groups G s v w X c hv hv1 hw hw1 (√m) (sqrt_nonneg _) hsq ?_
  rw [sq_sqrt hm0]; exact hV

end GwPaper.Ct
