-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmVar
import GwPaper.TmTailStep

/-!
# Tm: total variation of the free information of a step (truncated second moment)

  tvM (nullF Na ν) (rhoF lr anc) ≤ sigTail ν lr l + ½ √(fibreMax anc · l / Nb)   for every l ≥ 0.

This is the "TV ≤ P1(LR ≥ l) + ½√(l/N)" bound used heuristically in the surrogate study (`hfun`), here proved for the
independent-cell model with an arbitrary ancestor map (for balanced maps `fibreMax/Nb ≤ 2/Na`).

Proof plan (about 150 lines).
1. Mixture density: `Nb⁻¹ ∑_u lr (f (anc u)) = ∑_a w a · lr (f a)` with `w a = card {u | anc u = a} / Nb`
   (`Finset.sum_fiberwise` / `Finset.sum_comp`); `w a ≥ 0`, `∑ w a = 1` (`Finset.card_eq_sum_card_fiberwise`),
   `w a ≤ fibreMax anc / Nb` (`Finset.le_sup`).
2. Split `lr = A + B`, `A x = lr x · 1{lr x < l}`, `B x = lr x · 1{l ≤ lr x}`; `∫ B dν = sigTail ν lr l`,
   `∫ A dν = 1 − sigTail` (from `h1`), `0 ≤ A ≤ l`.
3. Pointwise: `|∑ w (A + B) − 1| ≤ ∑ w B(f a) + |∑ w (A(f a) − ∫A)| + |∫ A − 1|`, and `|∫A − 1| = sigTail`.
4. Integrate: `∫ ∑ w B(f a) = sigTail` (`integral_nullF_eval`, `∑ w = 1`); the middle term is
   `≤ √(wm · 1 · l · ∫A) ≤ √(wm · l)` by `integral_abs_wsum_le` (`∫ A ≤ 1`).
5. `tvM = ½ ∫ |…| ≤ ½ (sigTail + √(wm l) + sigTail)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Tm

variable {X : Type*} [MeasurableSpace X]

private lemma tmtv_mix {Na Nb : ℕ} (g : X → ℝ) (anc : Fin Nb → Fin Na) (f : Fin Na → X) :
    ∑ u, g (f (anc u)) = ∑ a, ((univ.filter fun u => anc u = a).card : ℝ) * g (f a) := by
  classical
  rw [← Finset.sum_fiberwise (s := (univ : Finset (Fin Nb))) (g := anc) (f := fun u => g (f (anc u)))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => g (f a)) (fun u hu => by rw [(Finset.mem_filter.mp hu).2])]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma tmtv_integrable {Na : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (g : X → ℝ) (hg : Measurable g)
    (hgl : ∀ x, |g x| ≤ (lr x : ℝ)) (a : Fin Na) :
    Integrable (fun f : Fin Na → X => g (f a)) (nullF Na ν) := by
  refine integrable_nullF_eval Na ν a g hg ?_
  refine Integrable.mono' hint hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs]; exact hgl x

theorem tvM_rhoF_le {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (lr : X → ℝ≥0) (hlr : Measurable lr)
    (hint : Integrable (fun x => (lr x : ℝ)) ν) (h1 : ∫ x, (lr x : ℝ) ∂ν = 1) (anc : Fin Nb → Fin Na)
    (hNb : 0 < Nb) (l : ℝ) (hl : 0 ≤ l) :
    Hitting.tvM (nullF Na ν) (rhoF lr anc) ≤
      sigTail ν lr l + (1 / 2) * Real.sqrt ((fibreMax anc : ℝ) * l / Nb) := by
  classical
  have hNbR : (0 : ℝ) < Nb := by exact_mod_cast hNb
  set L : X → ℝ := fun x => (lr x : ℝ) with hL
  have hLm : Measurable L := hlr.coe_nnreal_real
  have hL0 : ∀ x, 0 ≤ L x := fun x => (lr x).2
  set A : X → ℝ := fun x => L x * (if L x < l then 1 else 0) with hA
  set B : X → ℝ := fun x => L x * (if l ≤ L x then 1 else 0) with hB
  have hAm : Measurable A := hLm.mul (Measurable.ite (measurableSet_lt hLm measurable_const)
    measurable_const measurable_const)
  have hBm : Measurable B := hLm.mul (Measurable.ite (measurableSet_le measurable_const hLm)
    measurable_const measurable_const)
  have hAB : ∀ x, L x = A x + B x := by
    intro x
    by_cases h : L x < l
    · simp [hA, hB, h, not_le.mpr h]
    · simp [hA, hB, h, not_lt.mp h]
  have hA0 : ∀ x, 0 ≤ A x := fun x => by
    simp only [hA]; split_ifs <;> simp [hL0 x]
  have hB0 : ∀ x, 0 ≤ B x := fun x => by
    simp only [hB]; split_ifs <;> simp [hL0 x]
  have hAl : ∀ x, A x ≤ l := fun x => by
    simp only [hA]
    split_ifs with h
    · simpa using h.le
    · simpa using hl
  have hAL : ∀ x, |A x| ≤ L x := fun x => by
    rw [abs_of_nonneg (hA0 x)]; linarith [hAB x, hB0 x]
  have hBL : ∀ x, |B x| ≤ L x := fun x => by
    rw [abs_of_nonneg (hB0 x)]; linarith [hAB x, hA0 x]
  have hAi : Integrable A ν := Integrable.mono' hint hAm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hAL x))
  have hBi : Integrable B ν := Integrable.mono' hint hBm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hBL x))
  have hs : sigTail ν lr l = ∫ x, B x ∂ν := rfl
  set s : ℝ := ∫ x, B x ∂ν with hsdef
  set m : ℝ := ∫ x, A x ∂ν with hmdef
  have hs0 : 0 ≤ s := integral_nonneg hB0
  have hm0 : 0 ≤ m := integral_nonneg hA0
  have hms : m + s = 1 := by
    rw [← h1, ← integral_add hAi hBi]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (hAB x).symm))
  -- weights
  set w : Fin Na → ℝ := fun a => ((univ.filter fun u => anc u = a).card : ℝ) / Nb with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a => div_nonneg (Nat.cast_nonneg _) hNbR.le
  set wm : ℝ := (fibreMax anc : ℝ) / Nb with hwmdef
  have hwm : ∀ a, w a ≤ wm := fun a => by
    simp only [hw, hwmdef]
    apply div_le_div_of_nonneg_right _ hNbR.le
    exact_mod_cast Finset.le_sup (f := fun a => (univ.filter fun u => anc u = a).card) (Finset.mem_univ a)
  have hwsum : ∑ a, w a = 1 := by
    simp only [hw]
    rw [← Finset.sum_div, div_eq_one_iff_eq hNbR.ne']
    have := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin Nb))) (t := (univ : Finset (Fin Na)))
      (f := anc) (fun _ _ => Finset.mem_univ _))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this.symm
  -- mixture
  have hmix : ∀ f : Fin Na → X, (Nb : ℝ)⁻¹ * ∑ u, (rhoF lr anc u f : ℝ) = ∑ a, w a * L (f a) := by
    intro f
    have := tmtv_mix (Na := Na) (Nb := Nb) L anc f
    simp only [rhoF] at *
    rw [show (∑ u, ((lr (f (anc u)) : ℝ≥0) : ℝ)) = ∑ u, L (f (anc u)) from rfl, this, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hw]; ring
  -- integrability
  have hLi : ∀ a : Fin Na, Integrable (fun f : Fin Na → X => L (f a)) (nullF Na ν) :=
    fun a => integrable_nullF_eval Na ν a L hLm hint
  have hBi' : ∀ a : Fin Na, Integrable (fun f : Fin Na → X => B (f a)) (nullF Na ν) :=
    fun a => tmtv_integrable ν lr hint B hBm hBL a
  have hAi' : ∀ a : Fin Na, Integrable (fun f : Fin Na → X => A (f a)) (nullF Na ν) :=
    fun a => tmtv_integrable ν lr hint A hAm hAL a
  set Tf : (Fin Na → X) → ℝ := fun f => ∑ a, w a * L (f a) with hTf
  have hTi : Integrable Tf (nullF Na ν) :=
    integrable_finsetSum _ (fun a _ => (hLi a).const_mul _)
  set SB : (Fin Na → X) → ℝ := fun f => ∑ a, w a * B (f a) with hSB
  have hSBi : Integrable SB (nullF Na ν) :=
    integrable_finsetSum _ (fun a _ => (hBi' a).const_mul _)
  set Z : (Fin Na → X) → ℝ := fun f => ∑ a, w a * (A (f a) - m) with hZ
  have hZi : Integrable Z (nullF Na ν) :=
    integrable_finsetSum _ (fun a _ => ((hAi' a).sub (integrable_const m)).const_mul _)
  have hSB0 : ∀ f, 0 ≤ SB f := fun f => Finset.sum_nonneg (fun a _ => mul_nonneg (hw0 a) (hB0 _))
  -- pointwise
  have hpt : ∀ f, |(Nb : ℝ)⁻¹ * ∑ u, (rhoF lr anc u f : ℝ) - 1| ≤ SB f + |Z f| + s := by
    intro f
    rw [hmix]
    have e : ∑ a, w a * L (f a) - 1 = SB f + Z f - s := by
      have e1 : ∑ a, w a * L (f a) = SB f + ∑ a, w a * A (f a) := by
        simp only [hSB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hAB (f a)]; ring
      have e2 : Z f = ∑ a, w a * A (f a) - m := by
        simp only [hZ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwsum]; ring
      rw [e1, e2]; linarith
    rw [e]
    have := abs_le.mp (le_refl |Z f|)
    have h3 := hSB0 f
    rw [abs_le]; constructor <;> cases abs_cases (Z f) <;> linarith
  have hint1 : ∫ f, SB f ∂(nullF Na ν) = s := by
    simp only [hSB]
    rw [integral_finsetSum _ (fun a _ => (hBi' a).const_mul _)]
    have : ∀ a ∈ (univ : Finset (Fin Na)), ∫ f, w a * B (f a) ∂(nullF Na ν) = w a * s := by
      intro a _
      rw [integral_const_mul, integral_nullF_eval Na ν a B hBm]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hwsum, one_mul]
  have hZb := integral_abs_wsum_le Na ν A hAm l hA0 hAl w wm hw0 hwm
  rw [hwsum] at hZb
  have hmid : ∫ f, |Z f| ∂(nullF Na ν) ≤ Real.sqrt ((fibreMax anc : ℝ) * l / Nb) := by
    refine hZb.trans (Real.sqrt_le_sqrt ?_)
    have hwm0 : 0 ≤ wm := by simp only [hwmdef]; positivity
    have : wm * 1 * l * m ≤ wm * 1 * l * 1 := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc wm * 1 * l * m ≤ wm * 1 * l * 1 := this
      _ = (fibreMax anc : ℝ) * l / Nb := by simp only [hwmdef]; ring
  have hTVint : ∫ f, |(Nb : ℝ)⁻¹ * ∑ u, (rhoF lr anc u f : ℝ) - 1| ∂(nullF Na ν) ≤
      s + ∫ f, |Z f| ∂(nullF Na ν) + s := by
    have hI : Integrable (fun f => |(Nb : ℝ)⁻¹ * ∑ u, (rhoF lr anc u f : ℝ) - 1|) (nullF Na ν) := by
      refine ((hTi.sub (integrable_const 1)).abs).congr (Filter.Eventually.of_forall (fun f => ?_))
      simp only [Pi.sub_apply, hTf]; rw [hmix]
    calc _ ≤ ∫ f, (SB f + |Z f| + s) ∂(nullF Na ν) :=
          integral_mono hI ((hSBi.add hZi.abs).add (integrable_const s)) hpt
      _ = s + ∫ f, |Z f| ∂(nullF Na ν) + s := by
          rw [integral_add (f := fun f => SB f + |Z f|) (g := fun _ => s) (hSBi.add hZi.abs) (integrable_const s),
            integral_add (f := SB) (g := fun f => |Z f|) hSBi hZi.abs, hint1]
          simp
  unfold Hitting.tvM
  rw [hs]
  linarith

/-- With no evidence (`lr ≡ 1`) the free information is uninformative. -/
theorem tvM_rhoF_one {Na Nb : ℕ} (ν : Measure X) [IsProbabilityMeasure ν] (anc : Fin Nb → Fin Na)
    (hNb : 0 < Nb) :
    Hitting.tvM (nullF Na ν) (rhoF (fun _ => (1 : ℝ≥0)) anc) = 0 := by
  unfold Hitting.tvM rhoF
  have hNbR : (Nb : ℝ) ≠ 0 := by exact_mod_cast hNb.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hNbR]

end GwPaper.Tm
