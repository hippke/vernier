-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs

/-!
# Lemma 1.3 (a), (b): sufficient conditions for the spread criterion (package `SpreadCriteria`)

(a) `0 ≤ f ≤ 1`, all `|μ_{θ,i}| ≤ 1`, `Δ ≥ c' > 0` ⇒ `(2c', 1/c'²)`-spread.
(b) `Δ ≥ c (σ + σ₁)` (`σ₁² = Var_{P₁} f`), `c > 0` ⇒ `(c, 1 + 1/c²)`-spread; and if moreover `Δ > 0`, the threshold
    `t = E₀ f + Δ/2` has `P₁(f ≥ t) - P₀(f ≥ t) ≥ 1 - 8/c²`.
(c) of LOWER.md is not formalised.

Extra hypotheses compared with LOWER.md: `|μ| ≤ 1` (so that `prodLaw (μ θ)` is a probability law), and
`Δ > 0` for the threshold statement (if `f` is constant, `Δ = σ = σ₁ = 0` satisfies the hypothesis of (b) for
every `c` but the threshold gap is `0`).

Source: LOWER.md sect. 1.3, Lemma 1.3.

Proof plan.
* `prodLaw_nonneg`, `prodLaw_sum_one` for `|y| ≤ 1`: `Finset.prod_nonneg`; sum of product = product of sums
  (`Finset.prod_univ_sum` on `ι → Bool`), each factor `((1+y)+(1-y))/2 = 1`.
* (a) `mlExt f y ∈ [0,1]` (convex combination), so `|ΔF| ≤ 1`, `E ΔF² ≤ 1 ≤ Δ²/c'²`;
  `σ² = E₀ f² - (E₀ f)² ≤ E₀ f - (E₀ f)² ≤ 1/4` (`f² ≤ f`), so `2c' σ ≤ c' ≤ Δ`.
* (b) `E_θ ΔF² = Var_θ F(μ_θ) + Δ²` (expand the square, `Finset.sum_add_distrib`, `Finset.mul_sum`);
  law of total variance: `Var_θ F(μ_θ) ≤ mixVar` because `E_θ[E_{μ_θ} f² - F(μ_θ)²] ≥ 0`
  (variance under each `prodLaw (μ θ)` is `≥ 0`: `∑ P (f - F)² ≥ 0` expanded with `∑ P = 1`).
  Then `σ₁ ≤ Δ/c`.
* Threshold: Chebyshev on both sides: `P₀(f ≥ t) ≤ P₀((f - E₀f)² ≥ Δ²/4) ≤ 4σ²/Δ² ≤ 4/c²`
  (indicator `≤ (f - E₀ f)²·4/Δ²` pointwise), and `P₁(f < t) ≤ 4σ₁²/Δ² ≤ 4/c²` (same with `E₁ f`,
  `E₁ f - t = Δ/2`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-! ### Helpers -/

/-- `∑ₓ ∏ᵢ (1 + yᵢ sgn xᵢ)/2 = 1` (product over `Bool`-valued coordinates). -/
private lemma prodLaw_sum_one_aux (y : ι → ℝ) : ∑ x, prodLaw y x = 1 := by
  have h1 : ∀ j : ι, ∑ b : Bool, (1 + y j * sgn b) / 2 = 1 := by
    intro j
    rw [Fintype.sum_bool]
    norm_num [sgn] <;> ring
  have h2 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => (1 + y j * sgn b) / 2)
  simp only [h1, Finset.prod_const_one, Fintype.piFinset_univ] at h2
  unfold prodLaw
  exact h2.symm

/-- Nonnegativity of `P(x) = ∏ᵢ (1 + yᵢ sgn xᵢ)/2` for `|yᵢ| ≤ 1`. -/
private lemma prodLaw_nonneg_aux (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (x : ι → Bool) : 0 ≤ prodLaw y x := by
  unfold prodLaw
  refine Finset.prod_nonneg (fun j _ => ?_)
  have h := abs_le.mp (hy j)
  unfold sgn
  split_ifs <;> linarith [h.1, h.2]

/-- The fair law is a law (nonnegative, of total mass one). -/
private lemma nullLaw_nonneg' (x : ι → Bool) : 0 ≤ nullLaw x :=
  prodLaw_nonneg_aux (fun _ => 0) (fun i => by simp) x

/-- `eθ` vanishes on an empty label type. -/
private lemma eθ_zero_card (h : Fintype.card Θ = 0) (φ : Θ → ℝ) : eθ φ = 0 := by
  unfold eθ; simp [h]

private lemma eθ_sub' (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ - ψ θ) = eθ φ - eθ ψ := by
  unfold eθ; rw [Finset.sum_sub_distrib, sub_div]

private lemma eθ_add' (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ; rw [Finset.sum_add_distrib, add_div]

private lemma eθ_mul' (k : ℝ) (φ : Θ → ℝ) : eθ (fun θ => k * φ θ) = k * eθ φ := by
  unfold eθ; rw [← Finset.mul_sum, mul_div_assoc]

private lemma eθ_const' (hN : Fintype.card Θ ≠ 0) (c : ℝ) : eθ (fun _ : Θ => c) = c := by
  have hN' : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private lemma eθ_mono' {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- Expectation is monotone for nonnegative laws. -/
private lemma expect_mono' {P g h : (ι → Bool) → ℝ} (hP : ∀ x, 0 ≤ P x) (hgh : ∀ x, g x ≤ h x) :
    expect P g ≤ expect P h := by
  unfold expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgh x) (hP x)

private lemma expect_mul_const' (P g : (ι → Bool) → ℝ) (k : ℝ) :
    expect P (fun x => k * g x) = k * expect P g := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma expect_affine' (P g : (ι → Bool) → ℝ) (hP1 : ∑ x, P x = 1) (α β : ℝ) :
    expect P (fun x => α + β * g x) = α + β * expect P g := by
  unfold expect
  have e : ∀ x, P x * (α + β * g x) = α * P x + β * (P x * g x) := fun x => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hP1, mul_one]

/-- Expansion of a second moment about a constant, for a probability law. -/
private lemma expect_sq_sub' (P g : (ι → Bool) → ℝ) (hP1 : ∑ x, P x = 1) (c : ℝ) :
    expect P (fun x => (g x - c) ^ 2) = expect P (fun x => g x ^ 2) - 2 * c * expect P g + c ^ 2 := by
  unfold expect
  have e : ∀ x, P x * (g x - c) ^ 2 = P x * g x ^ 2 - 2 * c * (P x * g x) + c ^ 2 * P x :=
    fun x => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, mul_one]

/-- Cauchy-Schwarz (variance is nonnegative) for a probability law. -/
private lemma sq_le_expect' (P g : (ι → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) :
    expect P g ^ 2 ≤ expect P (fun x => g x ^ 2) := by
  have h1 := expect_sq_sub' P g hP1 (expect P g)
  have h2 : 0 ≤ expect P (fun x => (g x - expect P g) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)
  nlinarith [h1, h2]

/-- Bounds `0 ≤ E_P g ≤ 1` for `0 ≤ g ≤ 1`. -/
private lemma expect_prob_bounds (P g : (ι → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : 0 ≤ expect P g ∧ expect P g ≤ 1 := by
  constructor
  · unfold expect
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hg x).1
  · have h := expect_mono' (g := g) (h := fun _ => 1) hP (fun x => (hg x).2)
    have h1 : expect P (fun _ => (1 : ℝ)) = 1 := by
      unfold expect; simpa using hP1
    linarith

/-- Mixture expectation is `eθ` of the per-label expectations. -/
private lemma mixExpect_eq' (μ : Θ → ι → ℝ) (g : (ι → Bool) → ℝ) :
    mixExpect μ g = eθ (fun θ => expect (prodLaw (μ θ)) g) := rfl

private lemma mixExpect_mono' (μ : Θ → ι → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) {g h : (ι → Bool) → ℝ}
    (hgh : ∀ x, g x ≤ h x) : mixExpect μ g ≤ mixExpect μ h := by
  simp only [mixExpect_eq']
  exact eθ_mono' fun θ => expect_mono' (fun x => prodLaw_nonneg_aux (μ θ) (hμ θ) x) hgh

/-- Affine maps commute with the mixture expectation. -/
private lemma mixExpect_affine' (hN : Fintype.card Θ ≠ 0) (μ : Θ → ι → ℝ) (g : (ι → Bool) → ℝ)
    (α β : ℝ) :
    mixExpect μ (fun x => α + β * g x) = α + β * mixExpect μ g := by
  have h : ∀ θ, expect (prodLaw (μ θ)) (fun x => α + β * g x)
      = α + β * expect (prodLaw (μ θ)) g :=
    fun θ => expect_affine' _ _ (prodLaw_sum_one_aux _) α β
  simp only [mixExpect_eq', h, eθ_add', eθ_mul', eθ_const' hN]

/-- Expansion of a mixture second moment about a constant. -/
private lemma mixExpect_sq_sub' (hN : Fintype.card Θ ≠ 0) (μ : Θ → ι → ℝ) (g : (ι → Bool) → ℝ) (c : ℝ) :
    mixExpect μ (fun x => (g x - c) ^ 2)
      = mixExpect μ (fun x => g x ^ 2) - 2 * c * mixExpect μ g + c ^ 2 := by
  have h : ∀ θ, expect (prodLaw (μ θ)) (fun x => (g x - c) ^ 2)
      = expect (prodLaw (μ θ)) (fun x => g x ^ 2) - 2 * c * expect (prodLaw (μ θ)) g + c ^ 2 :=
    fun θ => expect_sq_sub' _ _ (prodLaw_sum_one_aux _) c
  simp only [mixExpect_eq', h, eθ_add', eθ_sub', eθ_mul', eθ_const' hN]

/-- The shift is the difference of the two expectations. -/
private lemma gap_eq' (hN : Fintype.card Θ ≠ 0) (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) :
    gap μ f = mixExpect μ f - expect nullLaw f := by
  have hs : shift μ f = fun θ => expect (prodLaw (μ θ)) f - expect nullLaw f := by
    funext θ; rfl
  unfold gap
  rw [hs, eθ_sub', eθ_const' hN, mixExpect_eq']

/-- `x ≤ (√x)²` for every real `x`. -/
private lemma le_sqrt_sq' (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h]
    norm_num
    linarith

/-- From `c √x ≤ D` (with `c > 0`) follows `x ≤ D²/c²`. -/
private lemma sq_le_of_mul_sqrt_le (x : ℝ) {c D : ℝ} (hc : 0 < c) (h : c * Real.sqrt x ≤ D) :
    x ≤ D ^ 2 / c ^ 2 := by
  have hs := Real.sqrt_nonneg x
  have h1 : 0 ≤ c * Real.sqrt x := mul_nonneg hc.le hs
  have h2 : (c * Real.sqrt x) * (c * Real.sqrt x) ≤ D * D := mul_self_le_mul_self h1 h
  rw [le_div_iff₀ (by positivity)]
  have h3 := le_sqrt_sq' x
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg c), h2]

/-- Pointwise upper bound for the threshold indicator, null side. -/
private lemma thr_upper (f : (ι → Bool) → ℝ) (a Δ : ℝ) (hΔ : 0 < Δ) (x : ι → Bool) :
    thrFun f (a + Δ / 2) x ≤ 4 / Δ ^ 2 * (f x - a) ^ 2 := by
  unfold thrFun
  split_ifs with h
  · have hq : Δ ^ 2 ≤ 4 * (f x - a) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f x - a - Δ / 2)
        (by linarith : (0 : ℝ) ≤ f x - a + Δ / 2)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · positivity

/-- Pointwise lower bound for the threshold indicator, mixture side (`m = a + Δ` is the mixture mean). -/
private lemma thr_lower (f : (ι → Bool) → ℝ) (a Δ m : ℝ) (hΔ : 0 < Δ) (hm : m = a + Δ) (x : ι → Bool) :
    1 + (-(4 / Δ ^ 2)) * (f x - m) ^ 2 ≤ thrFun f (a + Δ / 2) x := by
  unfold thrFun
  split_ifs with h
  · have : 0 ≤ 4 / Δ ^ 2 * (f x - m) ^ 2 := by positivity
    nlinarith [this]
  · have h' := not_le.mp h
    have hq : Δ ^ 2 ≤ 4 * (f x - m) ^ 2 := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < m - f x - Δ / 2)
        (by linarith : (0 : ℝ) < m - f x + Δ / 2)]
    have h6 : 1 ≤ 4 / Δ ^ 2 * (f x - m) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith

/-! ### Frozen statements -/

theorem prodLaw_nonneg (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (x : ι → Bool) : 0 ≤ prodLaw y x := by
  exact prodLaw_nonneg_aux y hy x

theorem prodLaw_sum_one (y : ι → ℝ) : ∑ x, prodLaw y x = 1 := by
  exact prodLaw_sum_one_aux y

theorem spread_of_bounded (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {c' : ℝ} (hc' : 0 < c') (hgap : c' ≤ gap μ f) :
    IsSpread μ f (2 * c') (1 / c' ^ 2) := by
  have hN : Fintype.card Θ ≠ 0 := by
    intro h
    have h0 : gap μ f = 0 := eθ_zero_card h _
    linarith
  have ha := expect_prob_bounds nullLaw f nullLaw_nonneg' (prodLaw_sum_one_aux _) hf
  have hsq : expect nullLaw (fun x => f x ^ 2) ≤ expect nullLaw f :=
    expect_mono' (g := fun x => f x ^ 2) (h := f) nullLaw_nonneg' fun x => by nlinarith [hf x]
  have hvar : nullVar f ≤ 1 / 4 := by
    unfold nullVar
    nlinarith [sq_nonneg (expect nullLaw f - 1 / 2)]
  have hs : Real.sqrt (nullVar f) ≤ 1 / 2 := by
    calc Real.sqrt (nullVar f) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hvar
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 2 * c')
    linarith
  · have hshift : ∀ θ, shift μ f θ ^ 2 ≤ 1 := by
      intro θ
      have hb := expect_prob_bounds (prodLaw (μ θ)) f
        (fun x => prodLaw_nonneg_aux (μ θ) (hμ θ) x) (prodLaw_sum_one_aux _) hf
      have hs' : shift μ f θ = expect (prodLaw (μ θ)) f - expect nullLaw f := rfl
      rw [hs']
      nlinarith [hb.1, hb.2, ha.1, ha.2]
    have h1 : eθ (fun θ => shift μ f θ ^ 2) ≤ 1 := by
      have := eθ_mono' (ψ := fun _ => (1 : ℝ)) hshift
      rwa [eθ_const' hN] at this
    have hc2 : 0 < c' ^ 2 := by positivity
    have h2 : 1 ≤ 1 / c' ^ 2 * gap μ f ^ 2 := by
      have : c' ^ 2 ≤ gap μ f ^ 2 := by nlinarith
      have e : 1 / c' ^ 2 * gap μ f ^ 2 = gap μ f ^ 2 / c' ^ 2 := by ring
      rw [e, le_div_iff₀ hc2]
      linarith
    linarith

theorem eθ_shift_sq_le (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1) :
    eθ (fun θ => shift μ f θ ^ 2) ≤ mixVar μ f + gap μ f ^ 2 := by
  by_cases hN : Fintype.card Θ = 0
  · have hm : ∀ g, mixExpect μ g = 0 := fun g => by
      unfold mixExpect; simp [hN]
    have hg : gap μ f = 0 := eθ_zero_card hN _
    have hv : mixVar μ f = 0 := by
      unfold mixVar; rw [hm, hm]; ring
    rw [hg, hv, eθ_zero_card hN]
    norm_num
  · have hshift : ∀ θ, shift μ f θ = expect (prodLaw (μ θ)) f - expect nullLaw f := fun θ => rfl
    have hm2 : ∀ θ, expect (prodLaw (μ θ)) f ^ 2 ≤ expect (prodLaw (μ θ)) (fun x => f x ^ 2) :=
      fun θ => sq_le_expect' _ f (fun x => prodLaw_nonneg_aux (μ θ) (hμ θ) x) (prodLaw_sum_one _)
    have hle : eθ (fun θ => expect (prodLaw (μ θ)) f ^ 2)
        ≤ eθ (fun θ => expect (prodLaw (μ θ)) (fun x => f x ^ 2)) := eθ_mono' hm2
    have hsq : eθ (fun θ => (expect (prodLaw (μ θ)) f - expect nullLaw f) ^ 2)
        = eθ (fun θ => expect (prodLaw (μ θ)) f ^ 2)
          - 2 * expect nullLaw f * eθ (fun θ => expect (prodLaw (μ θ)) f)
          + expect nullLaw f ^ 2 := by
      have e : (fun θ => (expect (prodLaw (μ θ)) f - expect nullLaw f) ^ 2)
          = fun θ => (expect (prodLaw (μ θ)) f ^ 2 - (2 * expect nullLaw f) * expect (prodLaw (μ θ)) f)
            + expect nullLaw f ^ 2 := by
        funext θ; ring
      rw [e, eθ_add', eθ_sub', eθ_mul', eθ_const' hN]
    have hmix : mixVar μ f = eθ (fun θ => expect (prodLaw (μ θ)) (fun x => f x ^ 2))
        - (eθ (fun θ => expect (prodLaw (μ θ)) f)) ^ 2 := rfl
    have hmean : mixExpect μ f = eθ (fun θ => expect (prodLaw (μ θ)) f) := rfl
    have hgap := gap_eq' hN μ f
    have e2 : eθ (fun θ => shift μ f θ ^ 2)
        = eθ (fun θ => (expect (prodLaw (μ θ)) f - expect nullLaw f) ^ 2) := by
      simp only [hshift]
    rw [e2, hsq, hgap, hmix, hmean]
    nlinarith [hle]

theorem spread_of_chebyshev (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hgap : c * (Real.sqrt (nullVar f) + Real.sqrt (mixVar μ f)) ≤ gap μ f) :
    IsSpread μ f c (1 + 1 / c ^ 2) := by
  have hσ0 := Real.sqrt_nonneg (nullVar f)
  have hσ1 := Real.sqrt_nonneg (mixVar μ f)
  have hcσ : c * Real.sqrt (mixVar μ f) ≤ gap μ f := by
    nlinarith [mul_nonneg hc.le hσ0]
  have hmv := sq_le_of_mul_sqrt_le (mixVar μ f) hc hcσ
  have hsh := eθ_shift_sq_le μ f hμ
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg hc.le hσ1]
  · have e : gap μ f ^ 2 / c ^ 2 + gap μ f ^ 2 = (1 + 1 / c ^ 2) * gap μ f ^ 2 := by ring
    linarith

theorem threshold_of_chebyshev (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) (hμ : ∀ θ i, |μ θ i| ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hgap : c * (Real.sqrt (nullVar f) + Real.sqrt (mixVar μ f)) ≤ gap μ f) (hpos : 0 < gap μ f) :
    1 - 8 / c ^ 2 ≤
      mixExpect μ (thrFun f (expect nullLaw f + gap μ f / 2)) -
        expect nullLaw (thrFun f (expect nullLaw f + gap μ f / 2)) := by
  have hN : Fintype.card Θ ≠ 0 := by
    intro h
    have h0 : gap μ f = 0 := eθ_zero_card h _
    linarith
  have hgapEq := gap_eq' hN μ f
  have hσ0 := Real.sqrt_nonneg (nullVar f)
  have hσ1 := Real.sqrt_nonneg (mixVar μ f)
  -- Both variances are at most (gap / c)².
  have hnv : nullVar f ≤ gap μ f ^ 2 / c ^ 2 :=
    sq_le_of_mul_sqrt_le _ hc (by nlinarith [mul_nonneg hc.le hσ1])
  have hmv : mixVar μ f ≤ gap μ f ^ 2 / c ^ 2 :=
    sq_le_of_mul_sqrt_le _ hc (by nlinarith [mul_nonneg hc.le hσ0])
  have key1 : 4 / gap μ f ^ 2 * nullVar f ≤ 4 / c ^ 2 := by
    calc 4 / gap μ f ^ 2 * nullVar f ≤ 4 / gap μ f ^ 2 * (gap μ f ^ 2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left hnv (by positivity)
      _ = 4 / c ^ 2 := by field_simp
  have key2 : 4 / gap μ f ^ 2 * mixVar μ f ≤ 4 / c ^ 2 := by
    calc 4 / gap μ f ^ 2 * mixVar μ f ≤ 4 / gap μ f ^ 2 * (gap μ f ^ 2 / c ^ 2) :=
          mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = 4 / c ^ 2 := by field_simp
  -- Null tail: P₀(f ≥ t) ≤ 4 σ² / Δ² ≤ 4 / c².
  have hu := expect_mono' (g := thrFun f (expect nullLaw f + gap μ f / 2))
    (h := fun x => 4 / gap μ f ^ 2 * (f x - expect nullLaw f) ^ 2)
    nullLaw_nonneg' (fun x => thr_upper f _ _ hpos x)
  rw [expect_mul_const'] at hu
  have hv : expect nullLaw (fun x => (f x - expect nullLaw f) ^ 2) = nullVar f := by
    rw [expect_sq_sub' nullLaw f (prodLaw_sum_one_aux _)]
    unfold nullVar
    ring
  rw [hv] at hu
  -- Mixture tail: P₁(f < t) ≤ 4 σ₁² / Δ² ≤ 4 / c².
  have hm : mixExpect μ f = expect nullLaw f + gap μ f := by linarith
  have hl := mixExpect_mono' μ hμ (g := fun x => 1 + (-(4 / gap μ f ^ 2)) * (f x - mixExpect μ f) ^ 2)
    (h := thrFun f (expect nullLaw f + gap μ f / 2))
    (fun x => thr_lower f _ _ _ hpos hm x)
  rw [mixExpect_affine' hN μ] at hl
  have hv2 : mixExpect μ (fun x => (f x - mixExpect μ f) ^ 2) = mixVar μ f := by
    rw [mixExpect_sq_sub' hN μ f]
    unfold mixVar
    ring
  rw [hv2] at hl
  have e8 : 8 / c ^ 2 = 4 / c ^ 2 + 4 / c ^ 2 := by ring
  have e4 : -(4 / gap μ f ^ 2) * mixVar μ f = -(4 / gap μ f ^ 2 * mixVar μ f) := by ring
  rw [e4] at hl
  linarith [hl, hu, key1, key2]

end GwExponent.Algebra
