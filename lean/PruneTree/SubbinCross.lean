-- SPDX-License-Identifier: GPL-3.0-or-later
import PruneTree.SubbinShift

/-!
# Sub-bin law with the lattice-bin cross term (`subbin_avg/2`)

Segment `g` with sample weights `w_{g,i} ≥ 0`, lattice phase `A_{g,i}`, unit linear phase `l_{g,i}`
(`Σ_i w l² = 1`), sub-bin residual `ε_g`, column residual `R_{g,i}`; `X = A + a ε l + R`.

* `cross_expand`, `weighted_cs`, `abs_alpha_le`, `alpha_centred`: the per-segment algebra.
* `mismatch_cross`: `m ≤ (√(m₁ + Y) + r)²`, `Y = Σ_g v_g (2 a ε_g α_g + a² ε_g²)`, `α_g = Σ_i w (A - cA_g) l`.
* `cosh_le_exp_half_sq`, `mgf_cross_le`: `E exp(θ(a²ε² + 2aαε)) ≤ E exp(θa²ε²) · exp(θ²a²α²/2)` for `ε ~ U[-1/2,1/2)`.
* `chernoff_pi_dep`, `chernoff_cross_pi`, `chernoff_cross_uniform`: Chernoff for `Y` on `Measure.pi`; the uniform
  weight form is exactly the exponent evaluated by Python, `exp(M [log M̄ - θ y + θ² a² μt / 2])`.
* `layer_cake_values`: layer cake with arbitrary nondecreasing level values and a top value.
* `shift_averaged_miss_cross`, `shift_averaged_miss_cross_top`: the certificate statements.
-/

open Real Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PruneTree

/-! ## 1. Per-segment algebra -/

/-- Expansion of the mismatch of `A + a ε l` when `Σ w l² = 1`. -/
theorem cross_expand {ι : Type*} (s : Finset ι) (w A l : ι → ℝ) (a e : ℝ) (hl2 : ∑ i ∈ s, w i * l i ^ 2 = 1) :
    ∑ i ∈ s, w i * (A i + a * e * l i) ^ 2
      = ∑ i ∈ s, w i * A i ^ 2 + 2 * a * e * (∑ i ∈ s, w i * A i * l i) + a ^ 2 * e ^ 2 := by
  have h : ∀ i ∈ s, w i * (A i + a * e * l i) ^ 2
      = w i * A i ^ 2 + 2 * a * e * (w i * A i * l i) + a ^ 2 * e ^ 2 * (w i * l i ^ 2) :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hl2, mul_one]

/-- Weighted Cauchy–Schwarz. -/
theorem weighted_cs {ι : Type*} (s : Finset ι) (w f h : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i * h i) ^ 2 ≤ (∑ i ∈ s, w i * f i ^ 2) * (∑ i ∈ s, w i * h i ^ 2) := by
  set a := ∑ i ∈ s, w i * f i ^ 2
  set b := ∑ i ∈ s, w i * h i ^ 2
  set c := ∑ i ∈ s, w i * f i * h i
  have key : ∀ t : ℝ, ∑ i ∈ s, w i * (f i + t * h i) ^ 2 = b * (t * t) + 2 * c * t + a := by
    intro t
    simp only [a, b, c, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdisc := discrim_le_zero (a := b) (b := 2 * c) (c := a) fun t => by
    rw [← key t]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [discrim] at hdisc
  nlinarith

/-- `|α| ≤ √(Σ w A²)` for `α = Σ w A l`, `Σ w l² = 1`. -/
theorem abs_alpha_le {ι : Type*} (s : Finset ι) (w A l : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hl2 : ∑ i ∈ s, w i * l i ^ 2 = 1) :
    |∑ i ∈ s, w i * A i * l i| ≤ √(∑ i ∈ s, w i * A i ^ 2) := by
  have h := weighted_cs s w A l hw
  rw [hl2, mul_one] at h
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- With a centred linear phase (`Σ w l = 0`) the cross coefficient does not depend on the reference `cA`. -/
theorem alpha_centred {ι : Type*} (s : Finset ι) (w A l : ι → ℝ) (cA : ℝ) (hl1 : ∑ i ∈ s, w i * l i = 0) :
    ∑ i ∈ s, w i * (A i - cA) * l i = ∑ i ∈ s, w i * A i * l i := by
  have h : ∀ i ∈ s, w i * (A i - cA) * l i = w i * A i * l i - cA * (w i * l i) := fun i _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1, mul_zero, sub_zero]

/-- **Mismatch with the cross term.** `X = A + a ε_g l + R` about `c_g = cA_g + cR_g`; `α_g` is taken with the
centred lattice phase `A - cA_g` (equal to `Σ w A l` when `Σ w l = 0`, see `alpha_centred`). -/
theorem mismatch_cross {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hv : ∀ g ∈ G, 0 ≤ v g) (hv1 : ∑ g ∈ G, v g = 1) (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i)
    (l : γ → ι → ℝ) (hl2 : ∀ g ∈ G, ∑ i ∈ s g, w g i * l g i ^ 2 = 1) (A R : γ → ι → ℝ) (cA cR : γ → ℝ)
    (eps : γ → ℝ) (a m₁ r : ℝ) (hr : 0 ≤ r)
    (hA : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2 ≤ m₁)
    (hR : ∀ g ∈ G, ∑ i ∈ s g, w g i * (R g i - cR g) ^ 2 ≤ r ^ 2) :
    ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i + R g i - (cA g + cR g)) ^ 2
      ≤ (√(m₁ + ∑ g ∈ G, v g * (2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i)
            + a ^ 2 * eps g ^ 2)) + r) ^ 2 := by
  set Y := ∑ g ∈ G, v g * (2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i) + a ^ 2 * eps g ^ 2)
  have hA' : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i - cA g) ^ 2 ≤ m₁ + Y := by
    have e : ∀ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + a * eps g * l g i - cA g) ^ 2
        = v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2
          + v g * (2 * a * eps g * (∑ i ∈ s g, w g i * (A g i - cA g) * l g i) + a ^ 2 * eps g ^ 2) := by
      intro g hg
      have h1 : ∀ i, A g i + a * eps g * l g i - cA g = (A g i - cA g) + a * eps g * l g i := fun i => by ring
      simp only [h1]
      rw [cross_expand (s g) (w g) (fun i => A g i - cA g) (l g) a (eps g) (hl2 g hg)]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    linarith
  have h := mismatch_split G s v w hv hw (fun g i => A g i + a * eps g * l g i) R cA cR (m₁ + Y)
    (fun _ => r ^ 2) hA' hR
  have hr2 : ∑ g ∈ G, v g * r ^ 2 = r ^ 2 := by rw [← Finset.sum_mul, hv1, one_mul]
  rw [hr2, Real.sqrt_sq hr] at h
  exact h

/-! ## 2. MGF of the cross term -/

theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := Real.cosh_le_exp_half_sq x

/-- Integrals against `residLaw` are integrals over `[-1/2, 1/2]`. -/
lemma integral_residLaw (f : ℝ → ℝ) : ∫ x, f x ∂residLaw = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x := by
  have hvol : volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) = 1 := by
    rw [Real.volume_Ico]; norm_num
  have e : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  unfold residLaw GwReach.cellUnif
  rw [integral_smul_measure, hvol, inv_one, ENNReal.toReal_one, one_smul, e,
    intervalIntegral.integral_of_le (by norm_num), integral_Ico_eq_integral_Ioc]

/-- Continuous functions are `residLaw`-integrable. -/
lemma integrable_residLaw {f : ℝ → ℝ} (hf : Continuous f) : Integrable f residLaw := by
  unfold residLaw GwReach.cellUnif
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (GwReach.volume_Ico_ne_zero (by norm_num)))
  exact (hf.integrableOn_Icc).mono_set Ico_subset_Icc_self

/-- `E exp(k ε²) ≥ 1` for `k ≥ 0`. -/
lemma one_le_mgf_sq (k : ℝ) (hk : 0 ≤ k) : 1 ≤ ∫ x, Real.exp (k * x ^ 2) ∂residLaw := by
  rw [integral_residLaw]
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => (1 : ℝ))
    (g := fun x => Real.exp (k * x ^ 2)) (a := -(1 / 2)) (b := 1 / 2) (by norm_num)
    intervalIntegrable_const ((by fun_prop : Continuous fun x : ℝ => Real.exp (k * x ^ 2)).intervalIntegrable _ _)
    (fun x _ => Real.one_le_exp (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  norm_num at h
  exact h

/-- **MGF of the cross term.** For `ε ~ U[-1/2, 1/2)` and any `θ, a, α` (no sign condition is needed):
`E exp(θ(a²ε² + 2aαε)) ≤ E exp(θa²ε²) · exp(θ²a²α²/2)`. -/
theorem mgf_cross_le (θ a α : ℝ) :
    ∫ e, Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α * e)) ∂residLaw
      ≤ (∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw) * Real.exp (θ ^ 2 * a ^ 2 * α ^ 2 / 2) := by
  rw [integral_residLaw, integral_residLaw]
  set f : ℝ → ℝ := fun e => Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α * e)) with hf
  set C := Real.exp (θ ^ 2 * a ^ 2 * α ^ 2 / 2) with hC
  have hfc : Continuous f := by fun_prop
  have hfnc : Continuous fun x => f (-x) := hfc.comp continuous_neg
  have hsym : (∫ x in (-(1 / 2 : ℝ))..(1 / 2), f (-x)) = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hsum : (∫ x in (-(1 / 2 : ℝ))..(1 / 2), (f x + f (-x)))
      = 2 * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x := by
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hfnc.intervalIntegrable _ _), hsym]; ring
  have hgc : Continuous fun x : ℝ => 2 * (Real.exp (θ * a ^ 2 * x ^ 2) * C) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -(1 / 2)) (b := 1 / 2)
    (f := fun x => f x + f (-x)) (g := fun x => 2 * (Real.exp (θ * a ^ 2 * x ^ 2) * C)) (by norm_num)
    ((hfc.add hfnc).intervalIntegrable _ _) (hgc.intervalIntegrable _ _) (fun x hx => by
      have hx2 : x ^ 2 ≤ 1 / 4 := by
        have h1 := hx.1; have h2 := hx.2; nlinarith
      have hsplit : f x + f (-x) = Real.exp (θ * a ^ 2 * x ^ 2) * (2 * Real.cosh (2 * θ * a * α * x)) := by
        have e1 : f x = Real.exp (θ * a ^ 2 * x ^ 2) * Real.exp (2 * θ * a * α * x) := by
          simp only [hf]; rw [← Real.exp_add]; congr 1; ring
        have e2 : f (-x) = Real.exp (θ * a ^ 2 * x ^ 2) * Real.exp (-(2 * θ * a * α * x)) := by
          simp only [hf]; rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2, Real.cosh_eq]; ring
      have hcosh : Real.cosh (2 * θ * a * α * x) ≤ C := by
        refine le_trans (Real.cosh_le_exp_half_sq _) ?_
        rw [hC, Real.exp_le_exp]
        have : (2 * θ * a * α * x) ^ 2 / 2 = (θ ^ 2 * a ^ 2 * α ^ 2) * (2 * x ^ 2) := by ring
        rw [this]
        have h0 : 0 ≤ θ ^ 2 * a ^ 2 * α ^ 2 := by positivity
        nlinarith
      show f x + f (-x) ≤ 2 * (Real.exp (θ * a ^ 2 * x ^ 2) * C)
      rw [hsplit]
      have he : 0 ≤ Real.exp (θ * a ^ 2 * x ^ 2) := (Real.exp_pos _).le
      nlinarith)
  rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hmono
  linarith

/-! ## 3. Chernoff for the cross term on `Measure.pi` -/

/-- Chernoff bound for a sum of independent coordinates with coordinate-dependent functions. -/
theorem chernoff_pi_dep (M : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : Fin M → ℝ → ℝ)
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hint : ∀ s, Integrable (fun x => Real.exp (θ * h s x)) ν) (q : ℝ) :
    ((Measure.pi fun _ : Fin M => ν) {r | q ≤ ∑ s, h s (r s)}).toReal
      ≤ Real.exp (-θ * q) * ∏ s, ∫ x, Real.exp (θ * h s x) ∂ν := by
  set P := Measure.pi fun _ : Fin M => ν
  have e : (fun r : Fin M → ℝ => Real.exp (θ * ∑ s, h s (r s)))
      = fun r => ∏ s, Real.exp (θ * h s (r s)) := by
    funext r
    rw [← Real.exp_sum, Finset.mul_sum]
  have hint' : Integrable (fun r : Fin M → ℝ => Real.exp (θ * ∑ s, h s (r s))) P := by
    rw [e]; exact Integrable.fintype_prod (f := fun s x => Real.exp (θ * h s x)) hint
  have hch : P.real {r | q ≤ ∑ s, h s (r s)}
      ≤ Real.exp (-θ * q) * mgf (fun r => ∑ s, h s (r s)) P θ :=
    measure_ge_le_exp_mul_mgf q hθ hint'
  have hm : mgf (fun r => ∑ s, h s (r s)) P θ = ∏ s, ∫ x, Real.exp (θ * h s x) ∂ν := by
    unfold mgf
    rw [e]
    exact integral_fintype_prod_eq_prod (fun s x => Real.exp (θ * h s x))
  rw [hm, measureReal_def] at hch
  exact hch

/-- **Chernoff bound for `Y = Σ_s v_s (a² ε_s² + 2 a α_s ε_s)`**, `ε_s` i.i.d. `U[-1/2,1/2)`, `θ ≥ 0`, any weights `v`. -/
theorem chernoff_cross_pi (M : ℕ) (v α : Fin M → ℝ) (a θ : ℝ) (hθ : 0 ≤ θ) (y : ℝ) :
    ((Measure.pi fun _ : Fin M => residLaw) {r | y ≤ ∑ s, v s * (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}).toReal
      ≤ Real.exp (-θ * y) * ∏ s, ((∫ e, Real.exp (θ * v s * a ^ 2 * e ^ 2) ∂residLaw)
          * Real.exp ((θ * v s) ^ 2 * a ^ 2 * α s ^ 2 / 2)) := by
  have i1 := residLaw_isProb
  have hch := chernoff_pi_dep M residLaw (fun s e => v s * (a ^ 2 * e ^ 2 + 2 * a * α s * e))
    θ hθ (fun s => integrable_residLaw (by fun_prop)) y
  refine le_trans hch (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine Finset.prod_le_prod₀ (fun s _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun s _ => ?_
  have e : (fun x => Real.exp (θ * (v s * (a ^ 2 * x ^ 2 + 2 * a * α s * x))))
      = fun x => Real.exp ((θ * v s) * (a ^ 2 * x ^ 2 + 2 * a * α s * x)) := by
    funext x; ring_nf
  rw [e]
  exact mgf_cross_le (θ * v s) a (α s)

/-- **Uniform weights, the Python form.** `Y = (1/M) Σ_s (a² ε_s² + 2 a α_s ε_s)`, `Σ_s α_s² ≤ M μt`,
`θ ≥ 0` the Chernoff parameter of the SUM `M Y`, `M̄ ≥ E exp(θ a² ε²)`:
`P(Y ≥ y) ≤ exp(M (log M̄ - θ y + θ² a² μt / 2))`. -/
theorem chernoff_cross_uniform (M : ℕ) (hM : 0 < M) (α : Fin M → ℝ) (a θ : ℝ) (hθ : 0 ≤ θ) (Mbar μt y : ℝ)
    (hMbar : ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar) (hα : ∑ s, α s ^ 2 ≤ M * μt) :
    ((Measure.pi fun _ : Fin M => residLaw)
        {r | y ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}).toReal
      ≤ Real.exp (M * (Real.log Mbar - θ * y + θ ^ 2 * a ^ 2 * μt / 2)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hset : {r : Fin M → ℝ | y ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}
      = {r | y ≤ ∑ s, (fun _ => (1 : ℝ) / M) s * (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)} := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mul_sum]
  rw [hset]
  have hch := chernoff_cross_pi M (fun _ => (1 : ℝ) / M) α a (M * θ)
    (mul_nonneg hMr.le hθ) y
  have hv : (M : ℝ) * θ * (1 / M) = θ := by field_simp
  simp only [hv] at hch
  refine le_trans hch ?_
  have hI1 : 1 ≤ ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw := by
    have := one_le_mgf_sq (θ * a ^ 2) (by positivity)
    simpa only [mul_assoc] using this
  have hMb0 : 0 < Mbar := by linarith
  have hprod : ∏ s : Fin M, ((∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw) * Real.exp (θ ^ 2 * a ^ 2 * α s ^ 2 / 2))
      ≤ ∏ s : Fin M, (Mbar * Real.exp (θ ^ 2 * a ^ 2 * α s ^ 2 / 2)) :=
    Finset.prod_le_prod₀ (fun s _ => by positivity)
      fun s _ => mul_le_mul_of_nonneg_right hMbar (Real.exp_pos _).le
  have hprod2 : ∏ s : Fin M, (Mbar * Real.exp (θ ^ 2 * a ^ 2 * α s ^ 2 / 2))
      = Real.exp (M * Real.log Mbar) * Real.exp (θ ^ 2 * a ^ 2 * (∑ s, α s ^ 2) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
      Real.exp_natCast_mul, Real.exp_log hMb0, Finset.mul_sum, Finset.sum_div]
  have hexp : Real.exp (θ ^ 2 * a ^ 2 * (∑ s, α s ^ 2) / 2) ≤ Real.exp (θ ^ 2 * a ^ 2 * (M * μt) / 2) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ θ ^ 2 * a ^ 2 := by positivity
    nlinarith
  calc Real.exp (-(M * θ) * y) * ∏ s : Fin M, ((∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw)
          * Real.exp (θ ^ 2 * a ^ 2 * α s ^ 2 / 2))
      ≤ Real.exp (-(M * θ) * y) * (Real.exp (M * Real.log Mbar) * Real.exp (θ ^ 2 * a ^ 2 * (M * μt) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact hprod.trans (hprod2.le.trans (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le))
    _ = Real.exp (M * (Real.log Mbar - θ * y + θ ^ 2 * a ^ 2 * μt / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## 4. Layer cake with level values and a top value -/

lemma layer_cake_values_pointwise (q b : ℕ → ℝ) (hq : Monotone q) :
    ∀ (J : ℕ) (x y : ℝ), (∀ j < J, b j ≤ b (j + 1)) → (∀ j < J, x ≤ q j → y ≤ b j) → y ≤ b J →
      y ≤ b 0 + ∑ j ∈ Finset.range J, (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 x) := by
  intro J
  induction J with
  | zero => intro x y _ _ hy; simpa using hy
  | succ J ih =>
    intro x y hb hlvl htop
    rw [Finset.sum_range_succ]
    by_cases hxJ : x ≤ q J
    · have h1 := ih x y (fun j hj => hb j (Nat.lt_succ_of_lt hj)) (fun j hj => hlvl j (Nat.lt_succ_of_lt hj))
        (hlvl J (Nat.lt_succ_self J) hxJ)
      have h2 : 0 ≤ (b (J + 1) - b J) * ({z : ℝ | q J < z}.indicator 1 x) :=
        mul_nonneg (sub_nonneg.2 (hb J (Nat.lt_succ_self J))) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      linarith
    · push Not at hxJ
      have hall : ∀ j ∈ Finset.range (J + 1),
          (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 x) = b (j + 1) - b j := by
        intro j hj
        have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hmem : x ∈ {z : ℝ | q j < z} := lt_of_le_of_lt (hq hj') hxJ
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      have hs : ∑ j ∈ Finset.range J, (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 x)
          + (b (J + 1) - b J) * ({z : ℝ | q J < z}.indicator 1 x) = b (J + 1) - b 0 := by
        rw [← Finset.sum_range_succ, Finset.sum_congr rfl hall, Finset.sum_range_sub (fun j => b j)]
      rw [hs]
      linarith

/-- **Layer cake with level values.** `G ≤ b j` on `{Q ≤ q j}` (`j < J`), `G ≤ b J` everywhere, `b` nondecreasing on
`0..J`, `τ j ≥ P(Q > q j)`: `E G ≤ b 0 + Σ_{j<J} (b (j+1) - b j) τ j`
(= `Σ_j (τ_{j-1} - τ_j) b_j + τ_{J-1} b_J` with `τ_{-1} = 1`, the Python mixture). -/
theorem layer_cake_values {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Ω → ℝ) (hQ : Measurable Q) (G : Ω → ℝ) (hGi : Integrable G P) (q b : ℕ → ℝ) (hq : Monotone q)
    (J : ℕ) (hb : ∀ j < J, b j ≤ b (j + 1)) (hlvl : ∀ ω, ∀ j < J, Q ω ≤ q j → G ω ≤ b j)
    (htop : ∀ ω, G ω ≤ b J) (τ : ℕ → ℝ) (hτ : ∀ j < J, (P {ω | q j < Q ω}).toReal ≤ τ j) :
    ∫ ω, G ω ∂P ≤ b 0 + ∑ j ∈ Finset.range J, (b (j + 1) - b j) * τ j := by
  have hSm : ∀ j, MeasurableSet {ω | q j < Q ω} := fun j => measurableSet_lt measurable_const hQ
  have e : ∀ j, (fun ω => (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 (Q ω)))
      = fun ω => (b (j + 1) - b j) * ({ω | q j < Q ω}.indicator 1 ω) := fun j => by funext ω; rfl
  have hIi : ∀ j, Integrable (fun ω => (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 (Q ω))) P := by
    intro j; rw [e j]
    exact ((integrable_const (1 : ℝ)).indicator (hSm j)).const_mul _
  have hRi : Integrable (fun ω => b 0 + ∑ j ∈ Finset.range J,
      (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 (Q ω))) P :=
    Integrable.add (f := fun _ => b 0)
      (g := fun ω => ∑ j ∈ Finset.range J, (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 (Q ω)))
      (integrable_const _) (integrable_finsetSum (Finset.range J) fun j _ => hIi j)
  have hpt : ∀ ω, G ω ≤ b 0 + ∑ j ∈ Finset.range J,
      (b (j + 1) - b j) * ({z : ℝ | q j < z}.indicator 1 (Q ω)) := fun ω =>
    layer_cake_values_pointwise q b hq J (Q ω) (G ω) hb (hlvl ω) (htop ω)
  refine le_trans (integral_mono hGi hRi hpt) ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hIi j), integral_const,
    integral_finsetSum _ fun j _ => hIi j]
  simp only [probReal_univ, one_smul]
  gcongr with j hj
  rw [e j, integral_const_mul, integral_indicator_one (hSm j), measureReal_def]
  exact mul_le_mul_of_nonneg_left (hτ j (Finset.mem_range.1 hj))
    (sub_nonneg.2 (hb j (Finset.mem_range.1 hj)))

/-! ## 5. Certificate statements -/

/-- The cross-term variable of a stage, as a function of the residual vector. -/
noncomputable def crossY (M : ℕ) (a : ℝ) (α : Fin M → ℝ) (r : Fin M → ℝ) : ℝ :=
  (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)

lemma measurable_crossY (M : ℕ) (a : ℝ) (α : Fin M → ℝ) : Measurable (crossY M a α) := by
  unfold crossY
  fun_prop

lemma measurable_subbin_x (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) : Measurable (GwReach.subbin M X x) :=
  measurable_pi_iff.mpr fun s =>
    (GwReach.measurable_rep _ measurableSet_Ico).comp (measurable_const.sub (measurable_pi_apply s))

lemma abs_subbin_le (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) (u : Fin M → ℝ) (s : Fin M) :
    |GwReach.subbin M X x u s| ≤ 1 / 2 := by
  have hm := GwReach.cellRep_mem (GwReach.isFundCell_Ico one_pos (-(1 / 2 : ℝ))) (X x s - u s)
  unfold GwReach.subbin
  rw [abs_le]; constructor <;> linarith [hm.1, hm.2]

/-- Tail of the cross-term variable under the shift law, from `chernoff_cross_uniform` and `law_subbin`. -/
theorem tail_crossY (M : ℕ) (hM : 0 < M) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) (α : Fin M → ℝ) (a θ : ℝ)
    (hθ : 0 ≤ θ) (Mbar μt q yev : ℝ) (hMbar : ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar)
    (hα : ∑ s, α s ^ 2 ≤ M * μt) (hyev : yev ≤ q) :
    ((Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
        {u | q < crossY M a α (GwReach.subbin M X x u)}).toReal
      ≤ min 1 (Real.exp (M * (Real.log Mbar - θ * yev + θ ^ 2 * a ^ 2 * μt / 2))) := by
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  have i2 := residLaw_isProb
  have hset : {u | q < crossY M a α (GwReach.subbin M X x u)}
      = GwReach.subbin M X x ⁻¹' {r | q < crossY M a α r} := rfl
  rw [hset, ← Measure.map_apply (measurable_subbin_x M X x)
    (measurableSet_lt measurable_const (measurable_crossY M a α)), GwReach.law_subbin M X x]
  refine le_min ?_ ?_
  · rw [← measureReal_def]; exact measureReal_le_one
  · have hsub : {r | q < crossY M a α r}
        ⊆ {r : Fin M → ℝ | yev ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)} :=
      fun r hr => le_trans hyev (le_of_lt hr)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) ?_
    exact chernoff_cross_uniform M hM α a θ hθ Mbar μt yev hMbar hα

/-- **Shift-averaged miss with the cross term** (brief form; `g` monotone in `[0,1]`, `Q := Y`): per lattice offset
(the `α_s` are fixed), with `q J ≥ (1/M) Σ_s (a²/4 + |a| |α_s|)` (the pointwise maximum of `Y`), Chernoff data
`θ_j ≥ 0`, `M̄_j ≥ E exp(θ_j a² ε²)`, evaluation points `yev_j ≤ q_j`, and
`τ_j ≥ min 1 (exp(M (log M̄_j - θ_j yev_j + θ_j² a² μt / 2)))`. -/
theorem shift_averaged_miss_cross (M : ℕ) (hM : 0 < M) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) (α : Fin M → ℝ)
    (a μt : ℝ) (hα : ∑ s, α s ^ 2 ≤ M * μt) (g : ℝ → ℝ) (hg : Monotone g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1) (q : ℕ → ℝ) (hq : Monotone q) (J : ℕ)
    (hqJ : (1 / M) * ∑ s, (a ^ 2 / 4 + |a| * |α s|) ≤ q J) (θ Mbar yev τ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (hMbar : ∀ j < J, ∫ e, Real.exp (θ j * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar j) (hyev : ∀ j < J, yev j ≤ q j)
    (hτ : ∀ j < J, min 1 (Real.exp (M * (Real.log (Mbar j) - θ j * yev j + θ j ^ 2 * a ^ 2 * μt / 2))) ≤ τ j) :
    ∫ u, g (crossY M a α (GwReach.subbin M X x u))
        ∂(Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
      ≤ g (q 0) + ∑ j ∈ Finset.range J, (g (q (j + 1)) - g (q j)) * τ j := by
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  refine layer_cake_mixture _ _ ((measurable_crossY M a α).comp (measurable_subbin_x M X x)) g hg hg0 hg1 q hq J
    ?_ τ ?_
  · intro u
    refine le_trans ?_ hqJ
    unfold crossY
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
    have he := abs_subbin_le M X x u s
    set e := GwReach.subbin M X x u s
    have h1 : e ^ 2 ≤ 1 / 4 := by
      have : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
      rw [this]; nlinarith [abs_nonneg e]
    have h2 : 2 * a * α s * e ≤ |a| * |α s| := by
      have : |2 * a * α s * e| = 2 * (|a| * |α s|) * |e| := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
      have h3 : 2 * (|a| * |α s|) * |e| ≤ |a| * |α s| := by
        have := mul_nonneg (abs_nonneg a) (abs_nonneg (α s)); nlinarith
      linarith [le_abs_self (2 * a * α s * e)]
    have h4 : a ^ 2 * e ^ 2 ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg a]
    linarith
  · intro j hj
    exact le_trans (tail_crossY M hM X x α a (θ j) (hθ j) (Mbar j) μt (q j) (yev j) (hMbar j hj) hα
      (hyev j hj)) (hτ j hj)

/-- **Shift-averaged miss with the cross term, Python mixture form.** `miss u` is the stage miss for the shift `u`
(any integrable function); it is bounded by `g (Y u)` with `g` monotone and by the worst-case value `b J`;
`b j ≥ g (q j)` for `j < J` and `b` nondecreasing on `0..J`. Then
`E miss ≤ b 0 + Σ_{j<J} (b (j+1) - b j) τ j`. -/
theorem shift_averaged_miss_cross_top (M : ℕ) (hM : 0 < M) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ)
    (α : Fin M → ℝ) (a μt : ℝ) (hα : ∑ s, α s ^ 2 ≤ M * μt) (miss : (Fin M → ℝ) → ℝ)
    (hmi : Integrable miss (Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1)))
    (g : ℝ → ℝ) (hg : Monotone g) (hmiss : ∀ u, miss u ≤ g (crossY M a α (GwReach.subbin M X x u)))
    (q b : ℕ → ℝ) (hq : Monotone q) (J : ℕ) (hbq : ∀ j < J, g (q j) ≤ b j) (hb : ∀ j < J, b j ≤ b (j + 1))
    (htop : ∀ u, miss u ≤ b J) (θ Mbar yev τ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (hMbar : ∀ j < J, ∫ e, Real.exp (θ j * a ^ 2 * e ^ 2) ∂residLaw ≤ Mbar j) (hyev : ∀ j < J, yev j ≤ q j)
    (hτ : ∀ j < J, min 1 (Real.exp (M * (Real.log (Mbar j) - θ j * yev j + θ j ^ 2 * a ^ 2 * μt / 2))) ≤ τ j) :
    ∫ u, miss u ∂(Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
      ≤ b 0 + ∑ j ∈ Finset.range J, (b (j + 1) - b j) * τ j := by
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  refine layer_cake_values _ _ ((measurable_crossY M a α).comp (measurable_subbin_x M X x)) miss hmi q b hq J
    hb (fun u j hj hQ => le_trans (hmiss u) (le_trans (hg hQ) (hbq j hj))) htop τ ?_
  intro j hj
  exact le_trans (tail_crossY M hM X x α a (θ j) (hθ j) (Mbar j) μt (q j) (yev j) (hMbar j hj) hα
    (hyev j hj)) (hτ j hj)

end PruneTree
