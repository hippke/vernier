-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkModelAlg
import GwPaper.CkRotFubini
import GwPaper.CkStdLin
import GwPaper.CkBessel

/-!
# CkModelStep: the model probability of "step `s` selected and `2F ≥ c₀²` at the step"

For a fixed step `s`, a measurable selection set `S` of `(d₀, g)` and `c₀ ≥ 0`:
`∫∫ 1_S(x + A, g) · P(N(ckMean, ckSig2) ≥ c₀) dg dx ≤ P_model(selected ∧ 2F_step ≥ c₀²)`, `x ~ N(0, I₄)`, `g ~ N(0, I₃)`.
Source: U6 Lemma R'1 (iii)-(vi): given `(r, g)`, `Y = ε·ξ(s)` is Gaussian with mean `r Re γ̃ + Re β·g` and variance
`v + |Im β|²`; `2F ≥ Y²` when `Y ≥ 0`.

## Plan
1. Event inclusion: `{(d₀, g) ∈ S ∧ c₀ ≤ ε·Z} ⊆ event` by `ck_twoF_ge_proj` (`c₀ ≥ 0`) — restrict to `x + A ≠ 0`
   (a single point, `chStd (Fin 4)` has no atoms: `Measure.pi` of non-atomic measures, `measure_singleton`).
2. `ck_rot_fubini A` with `F = indicator of the smaller event` (measurable: everything continuous except `unitDir` and
   the set `S`; `unitDir` is measurable).
3. For fixed `x` (with `d₀ ≠ 0`), rewrite with `ck_g_rot`, `ck_Y_formula`; the event is
   `{η | (d₀, g(η)) ∈ S ∧ c₀ ≤ ckMean s d₀ g(η) + Σ_a (-Im β_a) η(1,a) + √v η(0,3)}` with `g(η) = η(0, ·)`.
4. Split `chStd (Fin 4 × Fin 4)` into the coordinates `η(0, a)` (a < 3), the four coordinates `η(1,a)` (a < 3), `η(0,3)`,
   and the rest (measure-preserving reindexing as in `ch_indep_split`); Fubini; for fixed `g` the inner probability is
   `P(N(0, Σ Im β² + v) ≥ c₀ - ckMean)` = `gaussianReal (ckMean) (ckSig2 s) (Ici c₀)` (`ck_std_lin`,
   `gaussianReal_map_add_const`/`Measure.map_map`, `ck_sig2_nonneg`). The remaining integral over `g` is against
   `chStd (Fin 3)`.
Expected 200-300 lines (split the reindexing into a helper lemma in this file if needed).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- The coordinates `(0, 0), (0, 1), (0, 2)` of `Fin 4 × Fin 4` (the gradient projections `g`). -/
private def ckmsP (m : Fin 4 × Fin 4) : Prop := m.1 = 0 ∧ m.2 ≠ 3

private instance : DecidablePred ckmsP := fun m => by unfold ckmsP; infer_instance

private lemma ckms_lt {j : Fin 4} (h : j ≠ 3) : j.val < 3 := by
  have := j.isLt
  have h' : j.val ≠ 3 := fun e => h (Fin.ext (by simpa using e))
  omega

private def ckmsEqv : Fin 3 ≃ {m : Fin 4 × Fin 4 // ckmsP m} where
  toFun a := ⟨(0, a.castSucc), rfl, by
    intro h; have := congrArg Fin.val h; simp at this; omega⟩
  invFun m := ⟨m.1.2.val, ckms_lt m.2.2⟩
  left_inv a := by ext; simp
  right_inv m := by
    obtain ⟨⟨i, j⟩, h1, h2⟩ := m
    apply Subtype.ext
    simp only at h1 ⊢
    subst h1
    ext <;> simp

private lemma ckms_prob (ι : Type) [Fintype ι] : IsProbabilityMeasure (chStd ι) := by
  unfold chStd; infer_instance

/-- Fubini over the coordinates `η(0, a)` (`a < 3`) and the rest; the rest enters through one linear functional. -/
private lemma ckms_split (h : (Fin 3 → ℝ) → ℝ≥0∞) (hh : Measurable h) (M : (Fin 3 → ℝ) → ℝ)
    (hM : Measurable M) (u : Fin 3 → ℝ) (r c0 : ℝ) :
    ∫⁻ η, h (fun a => η (0, a.castSucc)) * (Ici c0).indicator 1
        (M (fun a => η (0, a.castSucc)) + (∑ a : Fin 3, u a * η (1, a.castSucc) + r * η (0, 3)))
        ∂(chStd (Fin 4 × Fin 4)) =
      ∫⁻ g, h g * gaussianReal (M g) (∑ a, u a ^ 2 + r ^ 2).toNNReal (Ici c0) ∂(chStd (Fin 3)) := by
  classical
  set w : Fin 4 × Fin 4 → ℝ := fun m =>
    (![![0, 0, 0, r], ![u 0, u 1, u 2, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) m.1 m.2 with hwdef
  have hw : ∀ η : Fin 4 × Fin 4 → ℝ,
      (∑ a : Fin 3, u a * η (1, a.castSucc) + r * η (0, 3)) = ∑ m, w m * η m := by
    intro η
    simp [hwdef, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have hw0 : ∀ m, ckmsP m → w m = 0 := by
    rintro ⟨i, j⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    fin_cases j <;> simp_all
  have hw2 : ∑ m, w m ^ 2 = ∑ a, u a ^ 2 + r ^ 2 := by
    simp [hwdef, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  simp_rw [hw]
  set G : (Fin 4 × Fin 4 → ℝ) → (Fin 3 → ℝ) := fun η a => η (0, a.castSucc) with hG
  have hGm : Measurable G := measurable_pi_iff.2 fun a => measurable_pi_apply _
  set Φ : (Fin 4 × Fin 4 → ℝ) → ℝ≥0∞ := fun η =>
    h (G η) * (Ici c0).indicator 1 (M (G η) + ∑ m, w m * η m) with hΦdef
  have hΦ : Measurable Φ := by
    refine (hh.comp hGm).mul ?_
    refine (measurable_one.indicator measurableSet_Ici).comp ?_
    exact (hM.comp hGm).add (Finset.measurable_sum _ fun m _ => measurable_const.mul (measurable_pi_apply m))
  change ∫⁻ η, Φ η ∂(chStd (Fin 4 × Fin 4)) = _
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 × Fin 4 => ℝ) ckmsP with he
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 4 × Fin 4 => gaussianReal 0 1) ckmsP
  have step1 := (hmp.symm e).lintegral_comp hΦ
  unfold chStd
  rw [← step1, lintegral_prod (fun p => Φ (e.symm p)) (hΦ.comp e.symm.measurable).aemeasurable]
  set ga : ({m : Fin 4 × Fin 4 // ckmsP m} → ℝ) → (Fin 3 → ℝ) := fun a i => a (ckmsEqv i) with hga
  set σ2 : ℝ≥0 := (∑ a, u a ^ 2 + r ^ 2).toNNReal with hσ2
  have hsym : ∀ (a : {m : Fin 4 × Fin 4 // ckmsP m} → ℝ) (b : {m : Fin 4 × Fin 4 // ¬ ckmsP m} → ℝ) m,
      e.symm (a, b) m = if hm : ckmsP m then a ⟨m, hm⟩ else b ⟨m, hm⟩ := by
    intro a b m; rfl
  have inner : ∀ a : {m : Fin 4 × Fin 4 // ckmsP m} → ℝ,
      ∫⁻ b, Φ (e.symm (a, b)) ∂(Measure.pi fun _ : {m : Fin 4 × Fin 4 // ¬ ckmsP m} => gaussianReal 0 1) =
        h (ga a) * gaussianReal (M (ga a)) σ2 (Ici c0) := by
    intro a
    have hGa : ∀ b, G (e.symm (a, b)) = ga a := by
      intro b; funext i
      simp only [hG, hga, hsym]
      have hp : ckmsP (0, i.castSucc) := ⟨rfl, by
        intro hh; have := congrArg Fin.val hh; simp at this; omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hp)]
      rfl
    have hL : ∀ b, ∑ m, w m * e.symm (a, b) m = ∑ j : {m : Fin 4 × Fin 4 // ¬ ckmsP m}, w j * b j := by
      intro b
      rw [← Fintype.sum_subtype_add_sum_subtype ckmsP]
      have h1 : ∑ j : {m : Fin 4 × Fin 4 // ckmsP m}, w j * e.symm (a, b) j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hw0 j j.2, zero_mul]
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym, dite_eq_right_of_eq_false (eq_false j.2)]
    have hw2' : ∑ j : {m : Fin 4 × Fin 4 // ¬ ckmsP m}, w j ^ 2 = ∑ a, u a ^ 2 + r ^ 2 := by
      rw [← hw2, ← Fintype.sum_subtype_add_sum_subtype ckmsP (fun m => w m ^ 2)]
      have h1 : ∑ j : {m : Fin 4 × Fin 4 // ckmsP m}, w j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hw0 j j.2]; ring
      rw [h1, zero_add]
    have hfun : ∀ b, Φ (e.symm (a, b)) = h (ga a) * (Ici c0).indicator 1
        (M (ga a) + ∑ j : {m : Fin 4 × Fin 4 // ¬ ckmsP m}, w j * b j) := by
      intro b; simp only [hΦdef, hGa, hL]
    simp_rw [hfun]
    set L : ({m : Fin 4 × Fin 4 // ¬ ckmsP m} → ℝ) → ℝ := fun b => ∑ j : {m : Fin 4 × Fin 4 // ¬ ckmsP m}, w j * b j with hLdef
    have hLm : Measurable L := Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
    have hmeas : Measurable fun b : {m : Fin 4 × Fin 4 // ¬ ckmsP m} → ℝ =>
        (Ici c0).indicator (1 : ℝ → ℝ≥0∞) (M (ga a) + ∑ j : {m : Fin 4 × Fin 4 // ¬ ckmsP m}, w j * b j) :=
      (measurable_one.indicator measurableSet_Ici).comp (measurable_const.add hLm)
    rw [lintegral_const_mul _ hmeas]
    congr 1
    have hstd := ck_std_lin (ι := {m : Fin 4 × Fin 4 // ¬ ckmsP m}) (fun j => w j)
    rw [hw2'] at hstd
    have hmap : (Measure.pi fun _ : {m : Fin 4 × Fin 4 // ¬ ckmsP m} => gaussianReal 0 1).map
        (fun b => M (ga a) + L b) = gaussianReal (M (ga a)) σ2 := by
      have e1 : (fun b => M (ga a) + L b) = (fun y => M (ga a) + y) ∘ L := rfl
      have hc : Measurable fun y : ℝ => M (ga a) + y := measurable_const.add measurable_id
      rw [e1, ← Measure.map_map hc hLm]
      change ((chStd _).map L).map _ = _
      rw [hstd, gaussianReal_map_const_add, zero_add]
    have hc : Measurable fun b => M (ga a) + L b := measurable_const.add hLm
    rw [← hmap, ← lintegral_indicator_one measurableSet_Ici,
      lintegral_map (measurable_one.indicator measurableSet_Ici) hc]
  rw [lintegral_congr inner]
  have hmp2 := measurePreserving_piCongrLeft (fun _ : {m : Fin 4 × Fin 4 // ckmsP m} => gaussianReal 0 1) ckmsEqv
  have := hmp2.lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : {m : Fin 4 × Fin 4 // ckmsP m} => ℝ) ckmsEqv).measurableEmbedding
    (fun a => h (ga a) * gaussianReal (M (ga a)) σ2 (Ici c0))
  rw [← this]
  congr 1

theorem ck_model_step (s : Fin 3 → ℝ) (A : V4) {S : Set (V4 × (Fin 3 → ℝ))} (hS : MeasurableSet S)
    {c0 : ℝ} (hc0 : 0 ≤ c0) :
    ∫⁻ x, ∫⁻ g, S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
          gaussianReal (ckMean s (x + A) g) (ckSig2 s).toNNReal (Ici c0) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) ≤
      chStd ckNoise {ξ | (ckBlk ξ 0 + A, ckG (ckBlk ξ 0 + A) (ckJblk ξ)) ∈ S ∧
        c0 ^ 2 ≤ twoF (ckBlk (ckModel s ξ) 4 + (Rcov (ckGm s)).mulVec A)} := by
  classical
  set μ := chStd ckNoise with hμ
  set E := {ξ : ckNoise → ℝ | (ckBlk ξ 0 + A, ckG (ckBlk ξ 0 + A) (ckJblk ξ)) ∈ S ∧
        c0 ^ 2 ≤ twoF (ckBlk (ckModel s ξ) 4 + (Rcov (ckGm s)).mulVec A)} with hE
  set T := toMeasurable μ E with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  -- the inner integral for each `x` (Fubini over the split coordinates)
  have hkey : ∀ x : V4, ∫⁻ g, S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
        gaussianReal (ckMean s (x + A) g) (ckSig2 s).toNNReal (Ici c0) ∂(chStd (Fin 3)) =
      ∫⁻ η, S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, fun a => η (0, a.castSucc)) * (Ici c0).indicator 1
        (ckMean s (x + A) (fun a => η (0, a.castSucc)) +
          (∑ a : Fin 3, -(ckBeta s a).im * η (1, a.castSucc) + Real.sqrt (ckResVar s) * η (0, 3)))
        ∂(chStd (Fin 4 × Fin 4)) := by
    intro x
    have hh : Measurable fun g : Fin 3 → ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) :=
      (measurable_const.indicator hS).comp (measurable_const.prodMk measurable_id)
    have hM : Measurable (ckMean s (x + A)) := by
      have e : ckMean s (x + A) =
          fun g => Real.sqrt (twoF (x + A)) * (ckGm s).re + ∑ a : Fin 3, (ckBeta s a).re * g a := rfl
      rw [e]; fun_prop
    rw [ckms_split _ hh _ hM (fun a => -(ckBeta s a).im) (Real.sqrt (ckResVar s)) c0]
    have hsig : ∑ a : Fin 3, (-(ckBeta s a).im) ^ 2 + Real.sqrt (ckResVar s) ^ 2 = ckSig2 s := by
      rw [Real.sq_sqrt (ck_resVar_nonneg s)]
      simp only [neg_sq, ckSig2]
      ring
    rw [hsig]
  -- pointwise comparison for `x + A ≠ 0`
  have hpt : ∀ x : V4, x + A ≠ 0 → ∀ η : Fin 4 × Fin 4 → ℝ,
      S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, fun a => η (0, a.castSucc)) * (Ici c0).indicator 1
        (ckMean s (x + A) (fun a => η (0, a.castSucc)) +
          (∑ a : Fin 3, -(ckBeta s a).im * η (1, a.castSucc) + Real.sqrt (ckResVar s) * η (0, 3))) ≤
      T.indicator 1 (ckGlue x (chBlockAct (chU2 (x + A)) η)) := by
    intro x hd η
    by_cases h1 : (x + A, fun a : Fin 3 => η (0, a.castSucc)) ∈ S
    · by_cases h2 : c0 ≤ ckMean s (x + A) (fun a => η (0, a.castSucc)) +
          (∑ a : Fin 3, -(ckBeta s a).im * η (1, a.castSucc) + Real.sqrt (ckResVar s) * η (0, 3))
      · have hmem : ckGlue x (chBlockAct (chU2 (x + A)) η) ∈ T := by
          apply subset_toMeasurable
          have h0 : ckBlk (ckGlue x (chBlockAct (chU2 (x + A)) η)) 0 = x := by
            funext c; simp [ckBlk, ckGlue]
          refine ⟨?_, ?_⟩
          · rw [h0, ck_g_rot A x hd η]; exact h1
          · have hY := ck_Y_formula s A x hd η
            have hC := ck_twoF_ge_proj (x + A)
              (ckBlk (ckModel s (ckGlue x (chBlockAct (chU2 (x + A)) η))) 4 + (Rcov (ckGm s)).mulVec A) hd
            rw [hY] at hC
            exact le_trans (pow_le_pow_left₀ hc0 h2 2) hC
        rw [Set.indicator_of_mem hmem]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show _ ∈ Ici c0 from h2)]
        simp
      · rw [Set.indicator_of_notMem (show _ ∉ Ici c0 from h2)]
        simp
    · rw [Set.indicator_of_notMem h1]
      simp
  -- the exceptional point `x = -A` is null
  have hnull : ∀ᵐ x ∂(chStd (Fin 4)), x + A ≠ 0 := by
    have : chStd (Fin 4) {-A} = 0 := by
      unfold chStd
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton _
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) this
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hx
    simp only [Set.mem_singleton_iff]
    exact eq_neg_of_add_eq_zero_left hx
  calc _ = ∫⁻ x, ∫⁻ η, S.indicator (fun _ => (1 : ℝ≥0∞)) (x + A, fun a => η (0, a.castSucc)) *
          (Ici c0).indicator 1 (ckMean s (x + A) (fun a => η (0, a.castSucc)) +
            (∑ a : Fin 3, -(ckBeta s a).im * η (1, a.castSucc) + Real.sqrt (ckResVar s) * η (0, 3)))
          ∂(chStd (Fin 4 × Fin 4)) ∂(chStd (Fin 4)) := lintegral_congr fun x => hkey x
    _ ≤ ∫⁻ x, ∫⁻ η, T.indicator 1 (ckGlue x (chBlockAct (chU2 (x + A)) η))
          ∂(chStd (Fin 4 × Fin 4)) ∂(chStd (Fin 4)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hnull] with x hx
        exact lintegral_mono fun η => hpt x hx η
    _ = ∫⁻ ξ, T.indicator 1 ξ ∂μ := (ck_rot_fubini A _ (measurable_one.indicator hTm)).symm
    _ = μ T := lintegral_indicator_one hTm
    _ = μ E := measure_toMeasurable E

end GwPaper.Cr
