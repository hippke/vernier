-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqDefs

/-!
# Part Xq: symmetrising the likelihood ratio for functions of the squares (package `XqSymm`)

Source: `CROSSCORR.md` Thm CC Step 2 (`L = E₀[dP_θ/dP₀ | (yᵢ²)] = ∏ e^{-Eᵢ/2} cosh(mᵢ yᵢ)`).
If `f` depends only on `(|wᵢ|)ᵢ`, the likelihood ratio `∏ e^{mᵢwᵢ - mᵢ²/2}` may be replaced by its average over
all sign flips, `∏ cosh(mᵢwᵢ) e^{-mᵢ²/2}`.

Proof plan.
* Sign flips: for `ε : β → Bool` let `R ε w = fun i => if ε i then -w i else w i`. `R ε` preserves `gNull β`
  (`Measure.pi_map_pi` with `gaussianReal_map_neg` (mean `-0 = 0`) on the flipped coordinates and `Measure.map_id`
  on the others; or `MeasurePreserving.pi`), is an involution, and `f (R ε w) = f w` (`hfe`, `abs_neg`).
* Hence for every `ε`: `∫⁻ f w * ρ w = ∫⁻ f w * ρ (R ε w)` where `ρ w = ofReal (∏ exp (mᵢwᵢ - mᵢ²/2))`
  (`MeasurePreserving.lintegral_comp_emb` with the measurable equivalence `R ε`).
* Average over the `2^|β|` sign vectors (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fun`/`Fintype.card_bool`):
  `∑_ε ∏ᵢ exp(±mᵢwᵢ - mᵢ²/2) = ∏ᵢ (exp(mᵢwᵢ) + exp(-mᵢwᵢ)) e^{-mᵢ²/2} = 2^|β| ∏ᵢ cosh(mᵢwᵢ) e^{-mᵢ²/2}`
  (`Finset.prod_univ_sum` / `Fintype.prod_sum` for `∑_{ε : β → Bool} ∏ᵢ g i (ε i) = ∏ᵢ ∑_b g i b`, `Real.cosh_eq`);
  move `ofReal` through sums/products (`ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_prod_of_nonneg`),
  `lintegral_finset_sum` (measurability of each term), divide by `2^|β|` in `ℝ≥0∞`
  (`ENNReal.mul_div_cancel_left`-style, `2^|β| ≠ 0, ≠ ⊤`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The sign flip `w ↦ (if ε i then -wᵢ else wᵢ)ᵢ`. -/
private def flipR {β : Type*} (ε : β → Bool) (w : β → ℝ) : β → ℝ :=
  fun i => if ε i then -w i else w i

/-- A sign flip preserves the Gaussian null law. -/
private lemma flipR_mp {β : Type*} [Fintype β] (ε : β → Bool) :
    MeasurePreserving (flipR ε) (gNull β) (gNull β) := by
  unfold gNull flipR
  refine measurePreserving_pi (fun _ : β => gaussianReal 0 1) (fun _ : β => gaussianReal 0 1)
    (f := fun i (x : ℝ) => if ε i then -x else x) (fun i => ?_)
  by_cases h : ε i
  · simp only [h, ite_true]
    refine ⟨by fun_prop, ?_⟩
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  · simp only [h]
    exact MeasurePreserving.id _

/-- Sum over sign vectors of the exponential density: `2^|β| ∏ cosh · e^{-m²/2}`. -/
private lemma flip_sum {β : Type*} [Fintype β] [DecidableEq β] (m w : β → ℝ) :
    ∑ ε : β → Bool, ∏ i, Real.exp (m i * flipR ε w i - m i ^ 2 / 2) =
      2 ^ Fintype.card β * ∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2)) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : β => (Finset.univ : Finset Bool))
    (fun i b => Real.exp (m i * (if b then -w i else w i) - m i ^ 2 / 2))
  rw [Fintype.piFinset_univ] at h
  have h2 : ∑ ε : β → Bool, ∏ i, Real.exp (m i * flipR ε w i - m i ^ 2 / 2) =
      ∏ i, ∑ b : Bool, Real.exp (m i * (if b then -w i else w i) - m i ^ 2 / 2) := h.symm
  rw [h2, Finset.prod_congr rfl (g := fun i => 2 * (Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))))]
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · intro i _
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Real.cosh_eq]
    have e1 : Real.exp (m i * -w i - m i ^ 2 / 2) = Real.exp (-(m i * w i)) * Real.exp (-(m i ^ 2 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (m i * w i - m i ^ 2 / 2) = Real.exp (m i * w i) * Real.exp (-(m i ^ 2 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]; ring

theorem xq_symm_cosh {β : Type*} [Fintype β] (f : (β → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hfe : ∀ z w : β → ℝ, (∀ i, |z i| = |w i|) → f z = f w) (m : β → ℝ) :
    ∫⁻ w, f w * ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2)) ∂(gNull β) =
      ∫⁻ w, f w * ENNReal.ofReal (∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))) ∂(gNull β) := by
  classical
  set ρ : (β → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal (∏ i, Real.exp (m i * w i - m i ^ 2 / 2)) with hρ
  have hρm : Measurable ρ := by fun_prop
  have hflip : ∀ ε : β → Bool, ∀ w, f (flipR ε w) = f w := by
    intro ε w
    refine hfe _ _ (fun i => ?_)
    unfold flipR
    split_ifs <;> simp
  -- each sign flip gives the same integral
  have hε : ∀ ε : β → Bool, ∫⁻ w, f w * ρ w ∂(gNull β) =
      ∫⁻ w, f w * ENNReal.ofReal (∏ i, Real.exp (m i * flipR ε w i - m i ^ 2 / 2)) ∂(gNull β) := by
    intro ε
    have hmp := flipR_mp (β := β) ε
    have hmeas : Measurable (fun w => f w * ρ w) := hf.mul hρm
    rw [← hmp.lintegral_comp hmeas]
    refine lintegral_congr (fun w => ?_)
    simp only [hflip, hρ]
  have hsum : ∑ ε : β → Bool, ∫⁻ w, f w * ENNReal.ofReal
        (∏ i, Real.exp (m i * flipR ε w i - m i ^ 2 / 2)) ∂(gNull β) =
      ∫⁻ w, f w * (2 ^ Fintype.card β *
        ENNReal.ofReal (∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2)))) ∂(gNull β) := by
    have hmeasε : ∀ ε : β → Bool, Measurable (fun w : β → ℝ => f w * ENNReal.ofReal
        (∏ i, Real.exp (m i * flipR ε w i - m i ^ 2 / 2))) := by
      intro ε
      refine hf.mul ?_
      unfold flipR
      fun_prop
    rw [← lintegral_finsetSum _ (fun ε _ => hmeasε ε)]
    refine lintegral_congr (fun w => ?_)
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun ε _ => by positivity), flip_sum,
      ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [ENNReal.ofReal_pow (by norm_num)]
    simp
  have hc : (2 : ℝ≥0∞) ^ Fintype.card β ≠ 0 ∧ (2 : ℝ≥0∞) ^ Fintype.card β ≠ ⊤ :=
    ⟨by positivity, ENNReal.pow_ne_top (by simp)⟩
  have h1 : ∑ ε : β → Bool, ∫⁻ w, f w * ρ w ∂(gNull β) = 2 ^ Fintype.card β * ∫⁻ w, f w * ρ w ∂(gNull β) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    simp
  have h2 : 2 ^ Fintype.card β * ∫⁻ w, f w * ρ w ∂(gNull β) =
      2 ^ Fintype.card β * ∫⁻ w, f w * ENNReal.ofReal
        (∏ i, Real.cosh (m i * w i) * Real.exp (-(m i ^ 2 / 2))) ∂(gNull β) := by
    rw [← h1, Finset.sum_congr rfl (fun ε _ => hε ε), hsum, ← lintegral_const_mul' _ _ hc.2]
    refine lintegral_congr (fun w => ?_)
    ring
  exact (ENNReal.mul_right_inj hc.1 hc.2).1 h2

end GwExponent.Algebra
