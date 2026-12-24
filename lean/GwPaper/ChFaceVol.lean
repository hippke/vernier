-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: exact parametric volumes of the 27 faces (audit m1)

## Proof plan
* Reindex: for each `J`, `FreeIdx J ≃ Fin k` (`Fintype.equivFin`, or explicit for the four shapes), and
  `MeasureTheory.volume_measurePreserving_piCongrLeft` transports `volume` on `FreeIdx J → ℝ` to `Fin k → ℝ`.
* Unfold `faceEmb`, `faceRelint`, `loC`, `hiC` (`simp` with the values of `J`); the fixed coordinates satisfy their
  equalities automatically, the free ones give open constraints. The sets are:
  - interior: `{20 < f < 1500, -f/τ < fd < 0, 0 < fdd < 5f/τ²}`: volume `∫_{20}^{1500} (f/τ)(5f/τ²) df`
    (`MeasureTheory.volume_regionBetween_eq_integral` twice, or `lintegral_prod` + `Real.volume_Ioo`; `integral_pow`);
  - facets with `f` free: one linear-width region (`∫ 5f/τ² df` or `∫ f/τ df`); with `f` fixed: a rectangle
    `(f/τ) × (5f/τ²)` (`Real.volume_pi_Ioo`-type product formula);
  - edges: an interval of length `5f/τ²`, `f/τ` or `1480`; vertices: `volume` on the empty index type is the Dirac
    mass (`Measure.pi` over `IsEmpty`: `MeasureTheory.Measure.pi_of_empty`), and the vertex lies in `faceRelint`, so `1`.
* `fin_cases`-style enumeration of `J : Fin 3 → Fin 3` (27 cases; group by the pattern of `J` with `decide` on the
  conditions `J i = 1`), `chFaceVolR` by `simp`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr


/-- center coordinate -/
def chfvC (J : Face) (x : ℝ) : ℝ := if J 0 = 1 then x else if J 0 = 0 then fLo else fHi

private lemma chfv_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega

private lemma chfv_mem (J : Face) (θ : Fin 3 → ℝ) :
    faceEmb J (fun i => θ i.1) ∈ faceRelint J ↔
      (J 0 = 1 → fLo < θ 0 ∧ θ 0 < fHi) ∧
      (J 1 = 1 → -(chfvC J (θ 0) / tauSD) < θ 1 ∧ θ 1 < 0) ∧
      (J 2 = 1 → 0 < θ 2 ∧ θ 2 < 5 * chfvC J (θ 0) / tauSD ^ 2) := by
  rcases chfv_cases (J 0) with h0 | h0 | h0 <;> rcases chfv_cases (J 1) with h1 | h1 | h1 <;>
    rcases chfv_cases (J 2) with h2 | h2 | h2 <;>
    simp [faceRelint, faceEmb, loC, hiC, Fin.forall_fin_succ, chfvC, h0, h1, h2]


private lemma chfv_transport (J : Face) :
    faceVol J = volume {θ : Fin 3 → ℝ | faceEmb J (fun i => θ i.1) ∈ faceRelint J ∧
      ∀ i : {i : Fin 3 // ¬ J i = 1}, θ i.1 ∈ Ioo (0:ℝ) 1} := by
  have hmp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin 3 => ℝ) (fun i => J i = 1)
  have hB : volume (Set.pi univ fun _ : {i : Fin 3 // ¬ J i = 1} => Ioo (0:ℝ) 1) = 1 := by
    rw [Real.volume_pi_Ioo]; simp
  have := hmp.measure_preimage_equiv
    ({v : FreeIdx J → ℝ | faceEmb J v ∈ faceRelint J} ×ˢ
      (Set.pi univ fun _ : {i : Fin 3 // ¬ J i = 1} => Ioo (0:ℝ) 1))
  rw [Measure.volume_eq_prod, Measure.prod_prod, hB, mul_one] at this
  rw [faceVol, ← this]
  congr 1
  ext θ
  simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]


private lemma chfv_vol3 (a b : ℝ) (l1 h1 l2 h2 : ℝ → ℝ) (hl1 : Measurable l1) (hh1 : Measurable h1)
    (hl2 : Measurable l2) (hh2 : Measurable h2) :
    volume {θ : Fin 3 → ℝ | θ 0 ∈ Ioo a b ∧ θ 1 ∈ Ioo (l1 (θ 0)) (h1 (θ 0)) ∧
      θ 2 ∈ Ioo (l2 (θ 0)) (h2 (θ 0))} =
    ∫⁻ x in Ioo a b, ENNReal.ofReal (h1 x - l1 x) * ENNReal.ofReal (h2 x - l2 x) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  set T : Set (ℝ × (Fin 2 → ℝ)) := {p | p.1 ∈ Ioo a b ∧ p.2 0 ∈ Ioo (l1 p.1) (h1 p.1) ∧
      p.2 1 ∈ Ioo (l2 p.1) (h2 p.1)} with hT
  have hTm : MeasurableSet T := by
    have h0 : Measurable (fun p : ℝ × (Fin 2 → ℝ) => p.1) := measurable_fst
    have h1' : Measurable (fun p : ℝ × (Fin 2 → ℝ) => p.2 0) := (measurable_pi_apply 0).comp measurable_snd
    have h2' : Measurable (fun p : ℝ × (Fin 2 → ℝ) => p.2 1) := (measurable_pi_apply 1).comp measurable_snd
    simp only [hT, Set.mem_Ioo, Set.ofPred_and]
    refine (measurableSet_lt measurable_const h0 |>.inter (measurableSet_lt h0 measurable_const)).inter ?_ 
    refine ((measurableSet_lt (hl1.comp h0) h1').inter (measurableSet_lt h1' (hh1.comp h0))).inter
      ((measurableSet_lt (hl2.comp h0) h2').inter (measurableSet_lt h2' (hh2.comp h0)))
  have hpre : {θ : Fin 3 → ℝ | θ 0 ∈ Ioo a b ∧ θ 1 ∈ Ioo (l1 (θ 0)) (h1 (θ 0)) ∧
      θ 2 ∈ Ioo (l2 (θ 0)) (h2 (θ 0))} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ⁻¹' T := by
    ext θ
    simp [hT, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
  rw [hpre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply hTm]
  have hfib : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) = (Ioo a b).indicator
      (fun x => ENNReal.ofReal (h1 x - l1 x) * ENNReal.ofReal (h2 x - l2 x)) x := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' T = Set.pi univ (fun i : Fin 2 => Ioo (![l1 x, l2 x] i) (![h1 x, h2 x] i)) := by
        ext y
        have hx1 := hx.1
        have hx2 := hx.2
        simp [hT, hx1, hx2, Fin.forall_fin_two]
      rw [this, Real.volume_pi_Ioo, Fin.prod_univ_two]
      simp
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with h | h
        · simp [hT, not_lt.mpr h]
        · simp [hT, not_lt.mpr h]
      rw [this]; simp
  simp_rw [hfib]
  rw [lintegral_indicator measurableSet_Ioo]


private lemma chfv_set (J : Face) :
    {θ : Fin 3 → ℝ | faceEmb J (fun i => θ i.1) ∈ faceRelint J ∧
      ∀ i : {i : Fin 3 // ¬ J i = 1}, θ i.1 ∈ Ioo (0:ℝ) 1} =
    {θ : Fin 3 → ℝ | θ 0 ∈ Ioo (if J 0 = 1 then fLo else 0) (if J 0 = 1 then fHi else 1) ∧
      θ 1 ∈ Ioo (if J 1 = 1 then -(chfvC J (θ 0) / tauSD) else 0) (if J 1 = 1 then 0 else 1) ∧
      θ 2 ∈ Ioo 0 (if J 2 = 1 then 5 * chfvC J (θ 0) / tauSD ^ 2 else 1)} := by
  ext θ
  show (faceEmb J (fun i => θ i.1) ∈ faceRelint J ∧ _) ↔ _
  rw [chfv_mem]
  rcases chfv_cases (J 0) with h0 | h0 | h0 <;> rcases chfv_cases (J 1) with h1 | h1 | h1 <;>
    rcases chfv_cases (J 2) with h2 | h2 | h2 <;>
    simp [Subtype.forall, Fin.forall_fin_succ, h0, h1, h2, and_assoc] <;> tauto


private lemma chfv_lint (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (c * x ^ n) =
      ENNReal.ofReal (c * (b ^ (n + 1) - a ^ (n + 1)) / (n + 1)) := by
  have hint : IntegrableOn (fun x : ℝ => c * x ^ n) (Ioo a b) :=
    (continuous_const.mul (continuous_pow n)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] fun x : ℝ => c * x ^ n :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
      mul_nonneg hc (pow_nonneg (ha.trans hx.1.le) n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  ring

private lemma chfv_tau : 0 < tauSD := by unfold tauSD; norm_num
private lemma chfv_fLo : 0 < fLo := by unfold fLo; norm_num
private lemma chfv_fle : fLo ≤ fHi := by unfold fLo fHi; norm_num

theorem ch_faceVol (J : Face) : faceVol J = ENNReal.ofReal (chFaceVolR J) := by
  have hC : Measurable (chfvC J) := by
    unfold chfvC; split_ifs <;> fun_prop
  have hm1 : Measurable fun x : ℝ => if J 1 = 1 then -(chfvC J x / tauSD) else 0 := by
    split_ifs <;> fun_prop
  have hm2 : Measurable fun x : ℝ => if J 1 = 1 then (0:ℝ) else 1 := by
    split_ifs <;> fun_prop
  have hm3 : Measurable fun x : ℝ => (0:ℝ) := measurable_const
  have hm4 : Measurable fun x : ℝ => if J 2 = 1 then 5 * chfvC J x / tauSD ^ 2 else 1 := by
    split_ifs <;> fun_prop
  rw [chfv_transport, chfv_set, chfv_vol3 _ _ _ _ _ _ hm1 hm2 hm3 hm4]
  have hτ := chfv_tau
  have hf := chfv_fLo
  have hfl := chfv_fle
  have hw1 : ∀ x : ℝ, ENNReal.ofReal ((if J 1 = 1 then (0:ℝ) else 1) -
      (if J 1 = 1 then -(chfvC J x / tauSD) else 0)) =
      ENNReal.ofReal (if J 1 = 1 then chfvC J x / tauSD else 1) := by
    intro x; congr 1; split_ifs <;> ring
  have hw2 : ∀ x : ℝ, ENNReal.ofReal ((if J 2 = 1 then 5 * chfvC J x / tauSD ^ 2 else 1) - 0) =
      ENNReal.ofReal (if J 2 = 1 then 5 * chfvC J x / tauSD ^ 2 else 1) := by
    intro x; simp
  simp_rw [hw1, hw2]
  by_cases h0 : J 0 = 1
  · have hc : ∀ x, chfvC J x = x := fun x => by simp [chfvC, h0]
    simp only [hc, h0, ite_true]
    have hfH : (0:ℝ) < fHi := by unfold fHi; norm_num
    by_cases h1 : J 1 = 1 <;> by_cases h2 : J 2 = 1 <;> simp only [h1, h2, ite_true, ite_false]
    · have : ∀ x ∈ Ioo fLo fHi, ENNReal.ofReal (x / tauSD) * ENNReal.ofReal (5 * x / tauSD ^ 2) =
          ENNReal.ofReal (5 / tauSD ^ 3 * x ^ 2) := by
        intro x hx
        have hx0 : 0 ≤ x := (hf.le.trans hx.1.le)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      rw [setLIntegral_congr_fun measurableSet_Ioo this, chfv_lint _ (by positivity) 2 _ _ hf.le hfl]
      simp only [chFaceVolR, h0, h1, h2, ite_true]
      congr 1; push_cast; field_simp; ring
    · have : ∀ x ∈ Ioo fLo fHi, ENNReal.ofReal (x / tauSD) * ENNReal.ofReal 1 =
          ENNReal.ofReal (1 / tauSD * x ^ 1) := by
        intro x hx
        have hx0 : 0 ≤ x := (hf.le.trans hx.1.le)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      rw [setLIntegral_congr_fun measurableSet_Ioo this, chfv_lint _ (by positivity) 1 _ _ hf.le hfl]
      simp only [chFaceVolR, h0, h1, h2, ite_true, ite_false]
      congr 1; push_cast; field_simp; ring
    · have : ∀ x ∈ Ioo fLo fHi, ENNReal.ofReal 1 * ENNReal.ofReal (5 * x / tauSD ^ 2) =
          ENNReal.ofReal (5 / tauSD ^ 2 * x ^ 1) := by
        intro x hx
        have hx0 : 0 ≤ x := (hf.le.trans hx.1.le)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
      rw [setLIntegral_congr_fun measurableSet_Ioo this, chfv_lint _ (by positivity) 1 _ _ hf.le hfl]
      simp only [chFaceVolR, h0, h1, h2, ite_true, ite_false]
      congr 1; push_cast; field_simp; ring
    · have : ∀ x ∈ Ioo fLo fHi, ENNReal.ofReal 1 * ENNReal.ofReal 1 =
          ENNReal.ofReal (1 * x ^ 0) := by
        intro x hx
        simp
      rw [setLIntegral_congr_fun measurableSet_Ioo this, chfv_lint _ (by positivity) 0 _ _ hf.le hfl]
      simp only [chFaceVolR, h0, h1, h2, ite_true, ite_false]
      congr 1; push_cast; ring
  · have hc : ∀ x, chfvC J x = if J 0 = 0 then fLo else fHi := fun x => by simp [chfvC, h0]
    have hfH : (0:ℝ) < fHi := hf.trans_le hfl
    simp only [hc, h0, ite_false]
    rw [setLIntegral_const, Real.volume_Ioo]
    simp only [chFaceVolR, h0, ite_false]
    rw [← ENNReal.ofReal_mul (by split_ifs <;> positivity)]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]

end GwPaper.Cr
