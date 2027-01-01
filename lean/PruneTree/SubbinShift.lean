-- SPDX-License-Identifier: GPL-3.0-or-later
import PruneTree.PhaseCos
import GwReach.R8Shifts

/-!
# Shift-averaged sub-bin law

The executor reads each segment spectrum at the nearest bin of a grid shifted by an independent per-segment uniform
sub-bin shift `u_s ~ U[0,1)`. `GwReach.law_subbin` shows that the residuals `ε_s = cellRep (X_s - u_s)` are i.i.d.
`U[-1/2, 1/2)`. This file turns that law into the certificate bound on the shift-averaged stage miss probability.

* `mismatch_minkowski`: weighted Minkowski inequality for the semicoherent mismatch,
  `Σ_g v_g Σ_i w_{g,i} (A + B)² ≤ (√(Σ v w A²) + √(Σ v w B²))²` (weights `≥ 0`, no normalisation).
* `mismatch_split`: the averaged mismatch of `X = A + B` about `c = cA + cB` is at most `(√m₁ + √(Σ_g v_g Z_g))²`.
* `layer_cake_mixture`: for `g` monotone with values in `[0,1]`, `Q ≤ q_J` and tail bounds `τ_j ≥ P(Q > q_j)`,
  `E g(Q) ≤ g(q_0) + Σ_{j<J} (g(q_{j+1}) - g(q_j)) τ_j`.
* `chernoff_pi`: Chernoff bound for a weighted sum of a bounded function of i.i.d. coordinates under `Measure.pi`.
* `mgf_upper_riemann`: `∫ exp(φ|x|) dU[-1/2,1/2) ≤ (1/K) Σ_{i<K} exp(φ((i+1)/(2K)))` for `φ` nondecreasing on
  `[0, 1/2]`.
* `shift_averaged_miss`: the certificate statement, combining the above with `law_subbin`.
* `retained_shift_avg`: the retained power is at least `cos²(√(μt) + √Q)` pointwise in the shifts.
-/

open Real Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PruneTree

/-! ## 1. Minkowski split of the averaged mismatch -/

/-- **Weighted Minkowski inequality** for the semicoherent (grouped) mismatch. -/
theorem mismatch_minkowski {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hv : ∀ g ∈ G, 0 ≤ v g) (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i) (A B : γ → ι → ℝ) :
    ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + B g i) ^ 2
      ≤ (√(∑ g ∈ G, v g * ∑ i ∈ s g, w g i * A g i ^ 2)
          + √(∑ g ∈ G, v g * ∑ i ∈ s g, w g i * B g i ^ 2)) ^ 2 := by
  set a := ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * A g i ^ 2 with ha
  set b := ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * B g i ^ 2 with hb
  set c := ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i * B g i) with hc
  have key : ∀ t : ℝ, ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + t * B g i) ^ 2
      = b * (t * t) + 2 * c * t + a := by
    intro t
    simp only [ha, hb, hc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ F : γ → ι → ℝ, 0 ≤ ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * F g i ^ 2 := fun F =>
    Finset.sum_nonneg fun g hg => mul_nonneg (hv g hg)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw g hg i hi) (sq_nonneg _))
  have ha0 : 0 ≤ a := hnn A
  have hb0 : 0 ≤ b := hnn B
  have hdisc := discrim_le_zero (a := b) (b := 2 * c) (c := a) fun t => by
    rw [← key t]; exact hnn (fun g i => A g i + t * B g i)
  rw [discrim] at hdisc
  have hc2 : c ^ 2 ≤ a * b := by nlinarith
  have hcab : c ≤ √a * √b := by
    rw [← Real.sqrt_mul ha0]
    calc c ≤ |c| := le_abs_self c
      _ = √(c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ √(a * b) := Real.sqrt_le_sqrt hc2
  have hL : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + B g i) ^ 2 = a + 2 * c + b := by
    have := key 1
    simp only [one_mul, mul_one] at this
    rw [this]; ring
  rw [hL, add_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  nlinarith

/-- **Mismatch split.** If the template part `A` has averaged mismatch `≤ m₁` about `cA` and the residual part `B` has
per-group mismatch `≤ Z_g` about `cB g`, then `X = A + B` has averaged mismatch `≤ (√m₁ + √(Σ_g v_g Z_g))²` about
`cA + cB`. -/
theorem mismatch_split {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hv : ∀ g ∈ G, 0 ≤ v g) (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i) (A B : γ → ι → ℝ) (cA cB : γ → ℝ)
    (m₁ : ℝ) (Zg : γ → ℝ)
    (hA : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2 ≤ m₁)
    (hB : ∀ g ∈ G, ∑ i ∈ s g, w g i * (B g i - cB g) ^ 2 ≤ Zg g) :
    ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i + B g i - (cA g + cB g)) ^ 2
      ≤ (√m₁ + √(∑ g ∈ G, v g * Zg g)) ^ 2 := by
  have h := mismatch_minkowski G s v w hv hw (fun g i => A g i - cA g) (fun g i => B g i - cB g)
  have e : ∀ g i, A g i + B g i - (cA g + cB g) = (A g i - cA g) + (B g i - cB g) := fun g i => by ring
  simp only [e]
  refine le_trans h ?_
  have hB' : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (B g i - cB g) ^ 2 ≤ ∑ g ∈ G, v g * Zg g :=
    Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hB g hg) (hv g hg)
  have h1 := Real.sqrt_le_sqrt hA
  have h2 := Real.sqrt_le_sqrt hB'
  have h0 : 0 ≤ √(∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2)
      + √(∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (B g i - cB g) ^ 2) := by positivity
  exact pow_le_pow_left₀ h0 (add_le_add h1 h2) 2

/-! ## 2. Layer-cake mixture bound -/

/-- Pointwise layer-cake bound: for `x ≤ q J`,
`g x ≤ g (q 0) + Σ_{j<J} (g (q (j+1)) - g (q j)) 1{q j < x}`. -/
lemma layer_cake_pointwise (g : ℝ → ℝ) (hg : Monotone g) (q : ℕ → ℝ) (hq : Monotone q) :
    ∀ (J : ℕ) (x : ℝ), x ≤ q J →
      g x ≤ g (q 0) + ∑ j ∈ Finset.range J,
        (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 x) := by
  intro J
  induction J with
  | zero => intro x hx; simpa using hg hx
  | succ J ih =>
    intro x hx
    rw [Finset.sum_range_succ]
    by_cases hxJ : x ≤ q J
    · have h1 := ih x hxJ
      have h2 : 0 ≤ (g (q (J + 1)) - g (q J)) * ({y : ℝ | q J < y}.indicator 1 x) :=
        mul_nonneg (sub_nonneg.2 (hg (hq (Nat.le_succ J))))
          (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
      linarith
    · push Not at hxJ
      have hall : ∀ j ∈ Finset.range (J + 1),
          (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 x) = g (q (j + 1)) - g (q j) := by
        intro j hj
        have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hmem : x ∈ {y : ℝ | q j < y} := lt_of_le_of_lt (hq hj') hxJ
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      have htel := Finset.sum_range_sub (fun j => g (q j)) (J + 1)
      have hs : ∑ j ∈ Finset.range J,
            (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 x)
          + (g (q (J + 1)) - g (q J)) * ({y : ℝ | q J < y}.indicator 1 x)
          = g (q (J + 1)) - g (q 0) := by
        rw [← Finset.sum_range_succ, Finset.sum_congr rfl hall, htel]
      rw [hs]
      linarith [hg hx]

/-- **Layer-cake mixture bound.** `Q ≤ q J` everywhere, `g` nondecreasing with values in `[0,1]`, `q` nondecreasing,
`τ j ≥ P(Q > q j)` for `j < J`: `E g(Q) ≤ g (q 0) + Σ_{j<J} (g (q (j+1)) - g (q j)) τ j`. -/
theorem layer_cake_mixture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Ω → ℝ) (hQ : Measurable Q) (g : ℝ → ℝ) (hg : Monotone g) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (q : ℕ → ℝ) (hq : Monotone q) (J : ℕ) (hQJ : ∀ ω, Q ω ≤ q J) (τ : ℕ → ℝ)
    (hτ : ∀ j < J, (P {ω | q j < Q ω}).toReal ≤ τ j) :
    ∫ ω, g (Q ω) ∂P ≤ g (q 0) + ∑ j ∈ Finset.range J, (g (q (j + 1)) - g (q j)) * τ j := by
  have hgQm : Measurable fun ω => g (Q ω) := hg.measurable.comp hQ
  have hgQi : Integrable (fun ω => g (Q ω)) P := by
    refine Integrable.of_bound hgQm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hg0 (Q ω)], hg1 _⟩
  have hSm : ∀ j, MeasurableSet {ω | q j < Q ω} := fun j => measurableSet_lt measurable_const hQ
  have hIi : ∀ j, Integrable (fun ω => (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω))) P := by
    intro j
    have e : (fun ω => (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω)))
        = fun ω => (g (q (j + 1)) - g (q j)) * ({ω | q j < Q ω}.indicator 1 ω) := by
      funext ω; rfl
    rw [e]
    exact ((integrable_const (1 : ℝ)).indicator (hSm j)).const_mul _
  have hpt : ∀ ω, g (Q ω) ≤ g (q 0) + ∑ j ∈ Finset.range J,
      (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω)) := fun ω =>
    layer_cake_pointwise g hg q hq J (Q ω) (hQJ ω)
  have hRi : Integrable (fun ω => g (q 0) + ∑ j ∈ Finset.range J,
      (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω))) P :=
    Integrable.add (f := fun _ => g (q 0))
      (g := fun ω => ∑ j ∈ Finset.range J, (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω)))
      (integrable_const _) (integrable_finsetSum (Finset.range J) fun j _ => hIi j)
  refine le_trans (integral_mono hgQi hRi hpt) ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hIi j), integral_const,
    integral_finsetSum _ fun j _ => hIi j]
  simp only [probReal_univ, one_smul]
  gcongr with j hj
  have e : (fun ω => (g (q (j + 1)) - g (q j)) * ({y : ℝ | q j < y}.indicator 1 (Q ω)))
      = fun ω => (g (q (j + 1)) - g (q j)) * ({ω | q j < Q ω}.indicator 1 ω) := by
    funext ω; rfl
  rw [e, integral_const_mul, integral_indicator_one (hSm j), measureReal_def]
  exact mul_le_mul_of_nonneg_left (hτ j (Finset.mem_range.1 hj))
    (sub_nonneg.2 (hg (hq (Nat.le_succ j))))

/-! ## 3. Chernoff bound on `Measure.pi` -/

/-- **Chernoff bound on a product measure.** For i.i.d. coordinates `r s ~ ν`, a bounded measurable `h` and weights
`v`, the weighted sum `Q r = Σ_s v_s h(r_s)` satisfies `P(Q ≥ q) ≤ e^{-θq} Π_s E e^{θ v_s h}` for `θ ≥ 0`. -/
theorem chernoff_pi (M : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hh : Measurable h)
    (K : ℝ) (hK : ∀ x, |h x| ≤ K) (v : Fin M → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (q : ℝ) :
    ((Measure.pi fun _ : Fin M => ν) {r | q ≤ ∑ s, v s * h (r s)}).toReal
      ≤ Real.exp (-θ * q) * ∏ s, ∫ x, Real.exp (θ * v s * h x) ∂ν := by
  set P := Measure.pi fun _ : Fin M => ν
  have hQm : Measurable fun r : Fin M → ℝ => ∑ s, v s * h (r s) :=
    Finset.measurable_sum _ fun s _ => measurable_const.mul (hh.comp (measurable_pi_apply s))
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hint : Integrable (fun r : Fin M → ℝ => Real.exp (θ * ∑ s, v s * h (r s))) P := by
    refine Integrable.of_bound ((Real.measurable_exp.comp (measurable_const.mul hQm)).aestronglyMeasurable)
      (Real.exp (θ * ∑ s, |v s| * K)) (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hθ
    refine Finset.sum_le_sum fun s _ => ?_
    calc v s * h (r s) ≤ |v s * h (r s)| := le_abs_self _
      _ = |v s| * |h (r s)| := abs_mul _ _
      _ ≤ |v s| * K := mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  have hch : P.real {r | q ≤ ∑ s, v s * h (r s)}
      ≤ Real.exp (-θ * q) * mgf (fun r => ∑ s, v s * h (r s)) P θ :=
    measure_ge_le_exp_mul_mgf q hθ hint
  have e : (fun r : Fin M → ℝ => Real.exp (θ * ∑ s, v s * h (r s)))
      = fun r => ∏ s, Real.exp (θ * v s * h (r s)) := by
    funext r
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [mul_assoc]
  have hm : mgf (fun r => ∑ s, v s * h (r s)) P θ = ∏ s, ∫ x, Real.exp (θ * v s * h x) ∂ν := by
    unfold mgf
    rw [e]
    exact integral_fintype_prod_eq_prod (fun s x => Real.exp (θ * v s * h x))
  rw [hm, measureReal_def] at hch
  exact hch

/-- Strict version of `chernoff_pi`. -/
theorem chernoff_pi_lt (M : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hh : Measurable h)
    (K : ℝ) (hK : ∀ x, |h x| ≤ K) (v : Fin M → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (q : ℝ) :
    ((Measure.pi fun _ : Fin M => ν) {r | q < ∑ s, v s * h (r s)}).toReal
      ≤ Real.exp (-θ * q) * ∏ s, ∫ x, Real.exp (θ * v s * h x) ∂ν := by
  refine le_trans ?_ (chernoff_pi M ν h hh K hK v θ hθ q)
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun r (hr : q < _) => (le_of_lt hr : q ≤ _))

/-! ## 4. Upper Riemann sum for the moment generating function -/

/-- The uniform law of the sub-bin residual (as in `GwReach.law_subbin`). -/
noncomputable abbrev residLaw : Measure ℝ := GwReach.cellUnif volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1))

lemma residLaw_isProb : IsProbabilityMeasure residLaw := GwReach.cellUnif_Ico_isProb (by norm_num)

/-- **Upper Riemann sum for the MGF of a function of `|ε|`, `ε ~ U[-1/2, 1/2)`.** -/
theorem mgf_upper_riemann (φ : ℝ → ℝ) (hφ : MonotoneOn φ (Icc 0 (1 / 2))) (K : ℕ) (hK : 0 < K) :
    ∫ x, Real.exp (φ |x|) ∂residLaw
      ≤ (1 / K) * ∑ i ∈ Finset.range K, Real.exp (φ (((i : ℝ) + 1) / (2 * K))) := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set c : ℕ → ℝ := fun i => Real.exp (φ (((i : ℝ) + 1) / (2 * K))) with hc
  set B : ℕ → Set ℝ := fun i => (fun x : ℝ => |x|) ⁻¹' Icc ((i : ℝ) / (2 * K)) (((i : ℝ) + 1) / (2 * K)) with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => continuous_abs.measurable measurableSet_Icc
  have hRHS0 : 0 ≤ (1 / K) * ∑ i ∈ Finset.range K, c i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  have hprob := residLaw_isProb
  by_cases hfi : Integrable (fun x => Real.exp (φ |x|)) residLaw
  swap
  · rw [integral_undef hfi]; exact hRHS0
  set S : ℝ → ℝ := fun x => ∑ i ∈ Finset.range K, (B i).indicator (fun _ => c i) x with hS
  have hSi : Integrable S residLaw :=
    integrable_finsetSum _ fun i _ => (integrable_const (c i)).indicator (hBm i)
  -- pointwise bound on the cell
  have hpt : ∀ x ∈ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1), Real.exp (φ |x|) ≤ S x := by
    intro x hx
    have hax : |x| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    set i := min (⌊2 * K * |x|⌋₊) (K - 1) with hi
    have hiK : i < K := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK one_pos)
    have hiK' : ((i : ℝ) + 1) ≤ K := by exact_mod_cast hiK
    have h2K : (0 : ℝ) < 2 * K := by positivity
    have hlo : (i : ℝ) / (2 * K) ≤ |x| := by
      rw [div_le_iff₀ h2K]
      have h1n : i ≤ ⌊(2 * K * |x| : ℝ)⌋₊ := min_le_left _ _
      have h1 : (i : ℝ) ≤ ⌊(2 * K * |x| : ℝ)⌋₊ := by exact_mod_cast h1n
      have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * K * |x|)
      linarith
    have hhi : |x| ≤ ((i : ℝ) + 1) / (2 * K) := by
      rw [le_div_iff₀ h2K]
      rcases le_total (⌊2 * K * |x|⌋₊) (K - 1) with hle | hle
      · have : i = ⌊2 * K * |x|⌋₊ := min_eq_left hle
        rw [this]
        have := Nat.lt_floor_add_one (2 * K * |x|)
        linarith
      · have : i = K - 1 := min_eq_right hle
        have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = K := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hK.ne'), Nat.cast_one]; ring
        rw [this, hK1]
        nlinarith
    have hxB : x ∈ B i := ⟨hlo, hhi⟩
    have hmono : Real.exp (φ |x|) ≤ c i := by
      rw [hc, Real.exp_le_exp]
      refine hφ ⟨abs_nonneg x, hax⟩ ⟨by positivity, ?_⟩ hhi
      rw [div_le_iff₀ h2K]; linarith
    calc Real.exp (φ |x|) ≤ c i := hmono
      _ = (B i).indicator (fun _ => c i) x := (Set.indicator_of_mem hxB (fun _ => c i)).symm
      _ ≤ S x := Finset.single_le_sum (f := fun j => (B j).indicator (fun _ => c j) x)
          (fun j _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x) (Finset.mem_range.2 hiK)
  have hae : ∀ᵐ x ∂residLaw, Real.exp (φ |x|) ≤ S x := by
    unfold residLaw GwReach.cellUnif
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using hpt x hx
  refine le_trans (integral_mono_ae hfi hSi hae) ?_
  show ∫ x, ∑ i ∈ Finset.range K, (B i).indicator (fun _ => c i) x ∂residLaw ≤ _
  rw [integral_finsetSum _ fun i _ => (integrable_const (c i)).indicator (hBm i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_indicator_const _ (hBm i), smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ c i from (Real.exp_pos _).le)
  -- the measure of the `i`-th piece
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hvol : volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) = 1 := by
    rw [Real.volume_Ico]; norm_num
  have hsub : B i ⊆ Icc (-(((i : ℝ) + 1) / (2 * K))) (-((i : ℝ) / (2 * K)))
      ∪ Icc ((i : ℝ) / (2 * K)) (((i : ℝ) + 1) / (2 * K)) := by
    intro x hx
    rcases le_total 0 x with h0 | h0
    · right
      have := hx; simp only [hB, Set.mem_preimage, abs_of_nonneg h0] at this; exact this
    · left
      have := hx; simp only [hB, Set.mem_preimage, abs_of_nonpos h0] at this
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
  calc residLaw (B i) = volume (B i ∩ Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) := by
        unfold residLaw GwReach.cellUnif
        rw [smul_apply, Measure.restrict_apply (hBm i), hvol, inv_one, one_smul]
    _ ≤ volume (B i) := measure_mono Set.inter_subset_left
    _ ≤ volume (Icc (-(((i : ℝ) + 1) / (2 * K))) (-((i : ℝ) / (2 * K)))
          ∪ Icc ((i : ℝ) / (2 * K)) (((i : ℝ) + 1) / (2 * K))) := measure_mono hsub
    _ ≤ volume (Icc (-(((i : ℝ) + 1) / (2 * K))) (-((i : ℝ) / (2 * K))))
          + volume (Icc ((i : ℝ) / (2 * K)) (((i : ℝ) + 1) / (2 * K))) := measure_union_le _ _
    _ = ENNReal.ofReal (1 / (2 * K)) + ENNReal.ofReal (1 / (2 * K)) := by
        rw [Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> field_simp <;> ring
    _ = ENNReal.ofReal (1 / K) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp; ring

/-! ## 5. The certificate statement -/

/-- The per-segment residual phase bound `Z(ε) = (a|ε| + b)² + c²`. -/
def subbinZ (a b c e : ℝ) : ℝ := (a * |e| + b) ^ 2 + c ^ 2

/-- **Shift-averaged stage miss probability.** Per-segment sub-bin shifts `u ~ U[0,1)^M`, residuals
`ε_s(u) = subbin M X x u s` relative to any reference `X x`, `Q(u) = Σ_s v_s Z(ε_s(u))`. For `g` nondecreasing with
values in `[0,1]`, levels `q` nondecreasing with `q J ≥ Σ_s v_s Z(1/2)`, and certificate data `θ_j ≥ 0`, `K > 0`,
`τ_j ≥ min 1 (e^{-θ_j q_j} Π_s (1/K) Σ_{i<K} e^{θ_j v_s Z((i+1)/(2K))})`:
`E_u g(Q(u)) ≤ g(q_0) + Σ_{j<J} (g(q_{j+1}) - g(q_j)) τ_j`. -/
theorem shift_averaged_miss (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (v : Fin M → ℝ) (hv : ∀ s, 0 ≤ v s) (g : ℝ → ℝ) (hg : Monotone g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1) (q : ℕ → ℝ) (hq : Monotone q) (J : ℕ)
    (hqJ : ∑ s, v s * subbinZ a b c (1 / 2) ≤ q J) (θ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j) (K : ℕ) (hK : 0 < K)
    (τ : ℕ → ℝ)
    (hτ : ∀ j < J, min 1 (Real.exp (-θ j * q j) * ∏ s, ((1 / K) * ∑ i ∈ Finset.range K,
        Real.exp (θ j * v s * subbinZ a b c (((i : ℝ) + 1) / (2 * K))))) ≤ τ j) :
    ∫ u, g (∑ s, v s * subbinZ a b c (GwReach.subbin M X x u s))
        ∂(Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
      ≤ g (q 0) + ∑ j ∈ Finset.range J, (g (q (j + 1)) - g (q j)) * τ j := by
  set μu := Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1) with hμu
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  have i2 := residLaw_isProb
  -- the clamped residual bound (bounded, equals `Z` on the cell)
  set h : ℝ → ℝ := fun e => (a * min |e| (1 / 2) + b) ^ 2 + c ^ 2 with hh
  have hhm : Measurable h := by
    refine Continuous.measurable ?_
    exact ((continuous_const.mul (continuous_abs.min continuous_const)).add continuous_const).pow 2
      |>.add continuous_const
  have hhK : ∀ e, |h e| ≤ (a * (1 / 2) + b) ^ 2 + c ^ 2 := by
    intro e
    have hm0 : 0 ≤ min |e| (1 / 2) := le_min (abs_nonneg e) (by norm_num)
    have hm1 : min |e| (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have h0 : 0 ≤ h e := by positivity
    rw [abs_of_nonneg h0]
    have : a * min |e| (1 / 2) + b ≤ a * (1 / 2) + b := by nlinarith
    have : (a * min |e| (1 / 2) + b) ^ 2 ≤ (a * (1 / 2) + b) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    simp only [hh]; linarith
  -- residuals lie in the cell
  have hres : ∀ u s, |GwReach.subbin M X x u s| ≤ 1 / 2 := by
    intro u s
    have hm := GwReach.cellRep_mem (GwReach.isFundCell_Ico one_pos (-(1 / 2 : ℝ))) (X x s - u s)
    unfold GwReach.subbin
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  have hZh : ∀ u s, subbinZ a b c (GwReach.subbin M X x u s) = h (GwReach.subbin M X x u s) := by
    intro u s
    simp only [subbinZ, hh, min_eq_left (hres u s)]
  -- measurability of the residual map
  have hsm : Measurable (GwReach.subbin M X x) := by
    refine measurable_pi_iff.mpr fun s => ?_
    exact (GwReach.measurable_rep _ measurableSet_Ico).comp
      (measurable_const.sub (measurable_pi_apply s))
  set Qr : (Fin M → ℝ) → ℝ := fun r => ∑ s, v s * h (r s) with hQr
  have hQrm : Measurable Qr :=
    Finset.measurable_sum _ fun s _ => measurable_const.mul (hhm.comp (measurable_pi_apply s))
  have hQeq : (fun u => g (∑ s, v s * subbinZ a b c (GwReach.subbin M X x u s)))
      = fun u => g (Qr (GwReach.subbin M X x u)) := by
    funext u; simp only [hQr, hZh]
  rw [hQeq]
  refine layer_cake_mixture μu _ (hQrm.comp hsm) g hg hg0 hg1 q hq J ?_ τ ?_
  · -- `Q ≤ q J`
    intro u
    refine le_trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hv s)) hqJ
    rw [← hZh]
    simp only [subbinZ]
    have hr := hres u s
    have : a * |GwReach.subbin M X x u s| + b ≤ a * (1 / 2) + b := by nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    linarith
  · -- tail bounds
    intro j hj
    have hlaw := GwReach.law_subbin M X x
    show (μu {u | q j < Qr (GwReach.subbin M X x u)}).toReal ≤ τ j
    have hset : {u | q j < Qr (GwReach.subbin M X x u)} = GwReach.subbin M X x ⁻¹' {r | q j < Qr r} := rfl
    rw [hset, ← Measure.map_apply hsm (measurableSet_lt measurable_const hQrm), hlaw]
    have hP1 : ((Measure.pi fun _ : Fin M => residLaw) {r | q j < Qr r}).toReal ≤ 1 := by
      rw [← measureReal_def]; exact measureReal_le_one
    have hch := chernoff_pi_lt M residLaw h hhm _ hhK v (θ j) (hθ j) (q j)
    refine le_trans (le_min hP1 (le_trans hch ?_)) (hτ j hj)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine Finset.prod_le_prod₀ (fun s _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun s _ => ?_
    -- MGF bound via the Riemann sum
    have hφ : MonotoneOn (fun r => θ j * v s * ((a * min r (1 / 2) + b) ^ 2 + c ^ 2)) (Icc 0 (1 / 2)) := by
      intro r hr r' hr' hrr'
      simp only [min_eq_left hr.2, min_eq_left hr'.2]
      have h1 : a * r + b ≤ a * r' + b := by nlinarith
      have h2 := pow_le_pow_left₀ (by nlinarith [hr.1]) h1 2
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hθ j) (hv s))
    have hm := mgf_upper_riemann _ hφ K hK
    refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
    · rfl
    · refine congrArg (fun t => 1 / (K : ℝ) * t) (Finset.sum_congr rfl fun i hi => ?_)
      have hiK : ((i : ℝ) + 1) / (2 * K) ≤ 1 / 2 := by
        have : ((i : ℝ) + 1) ≤ K := by exact_mod_cast Finset.mem_range.1 hi
        rw [div_le_iff₀ (by positivity)]; linarith
      have hi0 : 0 ≤ ((i : ℝ) + 1) / (2 * K) := by positivity
      simp only [subbinZ, abs_of_nonneg hi0, min_eq_left hiK]

/-! ## 6. Retained power, pointwise in the shifts -/

/-- **Retained power after the sub-bin residuals.** If the template phase `A` has averaged mismatch `≤ μt` about
`cA`, the residual phase `B` has per-group mismatch `≤ Z_g` about `cB g`, `Σ_g v_g Z_g ≤ Q` and
`(√(μt) + √Q)² ≤ (π/2)²`, the retained power of `X = A + B` is at least `cos²(√(μt) + √Q)`. -/
theorem retained_shift_avg {γ ι : Type*} (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ)
    (hv : ∀ g ∈ G, 0 ≤ v g) (hv1 : ∑ g ∈ G, v g = 1) (hw : ∀ g ∈ G, ∀ i ∈ s g, 0 ≤ w g i)
    (hw1 : ∀ g ∈ G, ∑ i ∈ s g, w g i = 1) (A B : γ → ι → ℝ) (cA cB : γ → ℝ) (μt Q : ℝ) (Zg : γ → ℝ)
    (hA : ∑ g ∈ G, v g * ∑ i ∈ s g, w g i * (A g i - cA g) ^ 2 ≤ μt)
    (hB : ∀ g ∈ G, ∑ i ∈ s g, w g i * (B g i - cB g) ^ 2 ≤ Zg g) (hQ : ∑ g ∈ G, v g * Zg g ≤ Q)
    (hπ : (√μt + √Q) ^ 2 ≤ (π / 2) ^ 2) :
    cos (√μt + √Q) ^ 2 ≤ ∑ g ∈ G, v g * ((∑ i ∈ s g, w g i * cos (A g i + B g i)) ^ 2
      + (∑ i ∈ s g, w g i * sin (A g i + B g i)) ^ 2) := by
  have hs := mismatch_split G s v w hv hw A B cA cB μt Zg hA hB
  have hle : (√μt + √(∑ g ∈ G, v g * Zg g)) ^ 2 ≤ (√μt + √Q) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_le_add le_rfl (Real.sqrt_le_sqrt hQ)) 2
  have h := phase_loss_cos_sqrt G s v w (fun g i => A g i + B g i) (fun g => cA g + cB g) hv hv1 hw hw1
    ((√μt + √Q) ^ 2) hπ (le_trans hs hle)
  rwa [Real.sqrt_sq (by positivity)] at h

end PruneTree
