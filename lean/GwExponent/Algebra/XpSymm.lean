-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDensPi

/-!
# Part Xp: averaging the likelihood ratio over coordinate sign changes (package `XpSymm`)

Source: `CROSSCORR.md` sect. 2 Step 2: the conditional likelihood ratio given the squares `yₖ²` is
`∏ₖ e^{-mₖ²/2} cosh(mₖ yₖ)`. Here this is done without conditional expectations: the sign flips
`σ_b y = (if b k then -yₖ else yₖ)ₖ` (`b : K → Bool`) preserve `N(0, I)` and a function of the squares, so
`∫ G · xpLR m = ∫ G · (xpLR m ∘ σ_b)` for every `b`; averaging over the `2^|K|` sign patterns turns `xpLR m` into
`∏ₖ e^{-mₖ²/2} cosh(mₖ yₖ)`.

* `xp_flip_measurePreserving`: `σ_b` preserves `xpStdPi K`.
  Plan: `measurePreserving_pi` (Constructions/Pi.lean) with, for each `k`, either `MeasurePreserving id` or
  negation: `gaussianReal_map_neg` gives `(gaussianReal 0 1).map (-·) = gaussianReal (-0) 1`, `neg_zero`.
* `xp_integral_LR_symm`: the averaged identity.
  Plan: (1) for each `b`, `MeasurePreserving.integral_comp'` (σ_b is an involutive `MeasurableEquiv`; or
  `MeasurePreserving.integral_comp` with `MeasurableEmbedding`) gives `∫ G·L = ∫ (G∘σ_b)(L∘σ_b) = ∫ G·(L∘σ_b)`
  (`hsq`: `(σ_b y)ₖ² = yₖ²`). (2) Sum over `b : K → Bool`: `Fintype.card (K → Bool) = 2^|K|`, so
  `2^|K| ∫ G L = ∫ G ∑_b L∘σ_b` (`integral_finsetSum`, integrability: `G` bounded times `xpLR` integrable —
  `xp_integrable_LR` composed with `σ_b`, via `MeasurePreserving.integrable_comp`). (3) Pointwise
  `∑_b ∏ₖ exp(mₖ (σ_b y)ₖ - mₖ²/2) = ∏ₖ (exp(mₖyₖ - mₖ²/2) + exp(-mₖyₖ - mₖ²/2)) = ∏ₖ 2 e^{-mₖ²/2} cosh(mₖyₖ)`
  by `Fintype.prod_sum` (with `κ = fun _ => Bool`, `Fintype.sum_bool`) and `Real.cosh_eq`, `Real.exp_add`;
  `∏ₖ 2 = 2^|K|` (`Finset.prod_const`, `Finset.card_univ`). Divide by `2^|K| > 0`.
-/

open MeasureTheory ProbabilityTheory

namespace GwExponent.Algebra

/-- The sign flip is an involution. -/
private lemma xpFlip_involutive {K : Type*} (b : K → Bool) : Function.Involutive (xpFlip b) := by
  intro y
  funext k
  by_cases h : b k <;> simp [xpFlip, h]

/-- The sign flip is measurable. -/
private lemma xpFlip_measurable {K : Type*} (b : K → Bool) : Measurable (xpFlip b) := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : b k <;> simp only [xpFlip, h] <;> simp <;> fun_prop

/-- The sign flip as a measurable equivalence. -/
private def xpFlipEquiv {K : Type*} (b : K → Bool) : (K → ℝ) ≃ᵐ (K → ℝ) where
  toEquiv := (xpFlip_involutive b).toPerm
  measurable_toFun := xpFlip_measurable b
  measurable_invFun := xpFlip_measurable b

/-- Flipping signs does not change a function of the squares. -/
private lemma xpFlip_sq {K : Type*} (b : K → Bool) (y : K → ℝ) (k : K) :
    xpFlip b y k ^ 2 = y k ^ 2 := by
  by_cases h : b k <;> simp [xpFlip, h]

theorem xp_flip_measurePreserving {K : Type*} [Fintype K] (b : K → Bool) :
    MeasurePreserving (xpFlip b) (xpStdPi K) (xpStdPi K) := by
  have h : ∀ k : K, MeasurePreserving (fun x : ℝ => if b k then -x else x)
      (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro k
    by_cases hk : b k
    · simp only [hk, ite_true]
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_neg, neg_zero]
    · simp only [hk]
      exact MeasurePreserving.id _
  exact measurePreserving_pi (fun _ : K => gaussianReal 0 1) (fun _ : K => gaussianReal 0 1) h

open scoped Classical in
/-- Averaging identity for one fixed sign pattern. -/
private lemma xp_integral_LR_flip {K : Type*} [Fintype K] (m : K → ℝ) (G : (K → ℝ) → ℝ)
    (hsq : XpSqInv G) (b : K → Bool) :
    ∫ y, G y * xpLR m y ∂(xpStdPi K) = ∫ y, G y * xpLR m (xpFlip b y) ∂(xpStdPi K) := by
  have hmp : MeasurePreserving (xpFlipEquiv b) (xpStdPi K) (xpStdPi K) :=
    xp_flip_measurePreserving b
  have := hmp.integral_comp' (fun y => G y * xpLR m y)
  have hG : ∀ y, G (xpFlipEquiv b y) = G y := fun y =>
    hsq _ _ fun k => xpFlip_sq b y k
  simp only [hG] at this
  rw [← this]
  rfl

open scoped Classical in
/-- Pointwise: the sum of the likelihood ratio over all sign patterns. -/
private lemma xpLR_sum_flip {K : Type*} [Fintype K] (m y : K → ℝ) :
    ∑ b : K → Bool, xpLR m (xpFlip b y) =
      (2 : ℝ) ^ Fintype.card K * ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) := by
  classical
  have h1 : ∀ b : K → Bool, xpLR m (xpFlip b y) =
      ∏ k, (if b k then Real.exp (-(m k * y k) - m k ^ 2 / 2)
        else Real.exp (m k * y k - m k ^ 2 / 2)) := by
    intro b
    unfold xpLR
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : b k <;> simp [xpFlip, h]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : K => (Finset.univ : Finset Bool))
    (fun k (c : Bool) => if c then Real.exp (-(m k * y k) - m k ^ 2 / 2)
        else Real.exp (m k * y k - m k ^ 2 / 2))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ k, (∑ c : Bool, if c then Real.exp (-(m k * y k) - m k ^ 2 / 2)
        else Real.exp (m k * y k - m k ^ 2 / 2)) =
      2 * (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) := by
    intro k
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    have : -(m k ^ 2 / 2) = -(m k ^ 2) / 2 := by ring
    rw [this]
    ring_nf
  simp_rw [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem xp_integral_LR_symm {K : Type*} [Fintype K] (m : K → ℝ) (G : (K → ℝ) → ℝ)
    (hG : Measurable G) (hGb : ∀ y, |G y| ≤ 1) (hsq : XpSqInv G) :
    ∫ y, G y * xpLR m y ∂(xpStdPi K) =
      ∫ y, G y * ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k)) ∂(xpStdPi K) := by
  classical
  have hint : ∀ b : K → Bool, Integrable (fun y => G y * xpLR m (xpFlip b y)) (xpStdPi K) := by
    intro b
    have h1 : Integrable (fun y => xpLR m (xpFlip b y)) (xpStdPi K) :=
      (xp_flip_measurePreserving b).integrable_comp_of_integrable (xp_integrable_LR m)
    refine h1.bdd_mul (c := 1) hG.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by simpa using hGb y
  have hsum : (Fintype.card (K → Bool) : ℝ) * ∫ y, G y * xpLR m y ∂(xpStdPi K) =
      ∫ y, G y * ((2 : ℝ) ^ Fintype.card K *
        ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k))) ∂(xpStdPi K) := by
    have : ∀ y, G y * ((2 : ℝ) ^ Fintype.card K *
        ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k))) =
        ∑ b : K → Bool, G y * xpLR m (xpFlip b y) := by
      intro y
      rw [← Finset.mul_sum, xpLR_sum_flip]
    simp_rw [this]
    rw [integral_finsetSum _ fun b _ => hint b]
    rw [Finset.sum_congr rfl fun b _ => (xp_integral_LR_flip m G hsq b).symm]
    simp
  have hcard : (Fintype.card (K → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card K := by
    simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card K := by positivity
  rw [hcard] at hsum
  have : ∀ y, G y * ((2 : ℝ) ^ Fintype.card K *
        ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k))) =
      (2 : ℝ) ^ Fintype.card K *
        (G y * ∏ k, (Real.exp (-(m k ^ 2) / 2) * Real.cosh (m k * y k))) := fun y => by ring
  simp_rw [this] at hsum
  rw [integral_const_mul] at hsum
  exact mul_left_cancel₀ hpos.ne' hsum

end GwExponent.Algebra
