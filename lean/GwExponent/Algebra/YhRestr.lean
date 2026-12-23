-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhSupBound
import GwExponent.Algebra.YhLevelDual
import GwExponent.Algebra.YhLevelBound
import GwExponent.Algebra.YhLevels

/-!
# Yh package: the weighted restriction estimate `∫ W u_φ ≤ (1 + 15 N) ‖W‖_{L²[-M,M]} ‖φ‖_{3/2}²`

This is the dual form of EXTENSION.md sect. C, `‖ℰ g‖₃ ≲ ‖g‖_{L^{4/3}_s L²} ≤ ‖√W‖_{L⁴_s} ‖g/√W‖₂`, proved by level sets
(log loss: `N` levels, `16 L' M ≤ 4^N`). Here `‖φ‖_{3/2}² = (∫ |φ|^{3/2})^{4/3}`, and `φ` is bounded and vanishes off
`yeBox L'`.

Plan (about 200 lines). Write `Pw = ∫⁻ ‖φ‖ₑ^{3/2}` (finite: bounded on a box, `lintegral_mono` + `setLIntegral_const`,
`volume (yeBox L') = ofReal ((2L')³)` via `Measure.volume_eq_prod`, `Measure.prod_prod`, `Real.volume_Icc`), `P2 = Pw^{4/3}`,
`c = ofReal ((4π²)^{1/3})`, `u = yhProf φ` (measurable: `yh_prof_measurable`; `φ` integrable by `yh_bdd_integrable`).
1. Case `Pw = 0`: `φ = 0` a.e. (`lintegral_eq_zero_iff`, `ENNReal.rpow_eq_zero_iff`, `enorm_eq_zero`), so `kerFT φ = 0`
   (`integral_congr_ae`, `integral_zero`), `u = 0`, left side `0`.
2. Otherwise `a := ofReal ((2M)^{-1/2}) * P2`, `0 < a < ⊤`.
   `hsup`: `yh_sup_bound` and `yh_six_fifths volume (yeBox L')`: `u s ≤ c · (2L') · P2`
   (`(ofReal ((2L')³))^{1/3} = ofReal (2L')`, `ENNReal.ofReal_rpow_of_nonneg`, `Real.rpow_natCast`, `← Real.rpow_mul`); and
   `(4π²)^{1/3} · 2L' · (2M)^{1/2} < 4 · 2 L' · M ≤ 4^N` (`(4π²)^{1/3} < 4`: `Real.rpow_lt_rpow_left_iff` or
   `Real.rpow_natCast` with `(4π²) < 4³ = 64` from `Real.pi_lt_d2` (`π < 3.15`); `(2M)^{1/2} ≤ M` from `2M ≤ M²`;
   `Real.sqrt_le_sqrt` / `Real.sqrt_eq_rpow`), hence `u s < a 4^N`.
3. `hlev`: for `j < N`, `E_j = yhLevel u M a j ⊆ [-M, M]` is measurable (`yh_level_measurable`) of finite measure;
   `yh_level_dual φ _ _ E_j _ _ (a * 4^(j+1))` (`u ≤ a 4^{j+1}` on `E_j`), rewritten with `a 4^{j+1} = 4 (a 4^j)`, then
   `yh_level_bound u _ E_j _ _ (a * 4^j) _ _ _ _ c (Pw^{8/3})`: `∫_{E_j} u² ≤ B := 64 c Pw^{8/3}`.
4. `yh_levels u yeW _ yd_W_measurable M a N hsup B hlev`.
5. `a ∫_{Icc} W ≤ P2 (∫_{Icc} W²)^{1/2}`: `yh_cs` with `u = 1` on `volume.restrict (Icc (-M) M)` (volume `2M`:
   `Real.volume_Icc`), `ofReal ((2M)^{-1/2}) · ofReal ((2M)^{1/2}) = 1`.
6. `B^{1/2} = 8 c^{1/2} P2 ≤ 15 P2`: `(4π²)^{1/6} ≤ 15/8` (from `4π² ≤ (15/8)^6 ≈ 43.3`, `Real.pi_lt_d2`).
7. Collect: `P2 ‖W‖ + N ‖W‖ 15 P2 = (1 + 15 N) ‖W‖ P2` (`ENNReal.ofReal_add`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`,
   `ring`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Volume of the box `yeBox L'`. -/
private lemma yhR_vol_box (L' : ℝ) (hL' : 1 ≤ L') :
    volume (yeBox L') = ENNReal.ofReal ((2 * L') ^ 3) := by
  unfold yeBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- The constant `(4π²)^{1/3}` is below `7/2`. -/
private lemma yhR_kappa_lt : (4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) < 7 / 2 := by
  have h3 : ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 = 4 * Real.pi ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpi := Real.pi_lt_d2
  have hpos : 0 < (4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) := by positivity
  by_contra h
  have h' := not_lt.mp h
  have := pow_le_pow_left₀ (by norm_num) h' 3
  rw [h3] at this
  nlinarith [Real.pi_pos]

/-- `P2 ^ 2 = Pw ^ (8/3)` for `P2 = Pw ^ (4/3)`. -/
private lemma yhR_sq (Pw : ℝ≥0∞) : (Pw ^ ((4 : ℝ) / 3)) ^ 2 = Pw ^ ((8 : ℝ) / 3) := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Cover of `[-M, M]` by `{u < a}` and the `N` levels. -/
private lemma yhR_levels_cover (u : ℝ → ℝ≥0∞) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) :
    Set.Icc (-M) M ⊆ (Set.Icc (-M) M ∩ {s | u s < a}) ∪ ⋃ j : Fin N, yhLevel u M a j := by
  intro s hs
  by_cases hlt : u s < a
  · exact Or.inl ⟨hs, hlt⟩
  right
  rw [not_lt] at hlt
  have hN := hsup s hs
  have hex : ∃ k, u s < a * 4 ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hN
      exact absurd hN (not_lt.mpr hlt)
    · exact ⟨N - 1, by rwa [Nat.sub_add_cancel h0]⟩
  classical
  set j := Nat.find hex with hj
  have hjP : u s < a * 4 ^ (j + 1) := Nat.find_spec hex
  have hjN : j < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at hN
      exact absurd hN (not_lt.mpr hlt)
    · have : j ≤ N - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel h0])
      omega
  have hlow : a * 4 ^ j ≤ u s := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simpa using hlt
    · obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have : ¬ u s < a * 4 ^ (k + 1) := Nat.find_min hex (by omega)
      rw [hk]; exact not_lt.mp this
  exact Set.mem_iUnion.mpr ⟨⟨j, hjN⟩, hs, hlow, hjP⟩

/-- Level-set summation with the integral parenthesised (copy of `yh_levels_fixed` of `YhLevels.lean`: the frozen
`yh_levels` parses `a * ∫⁻ ..., w s + ...` with the whole sum inside the integral and is false). -/
private lemma yhR_levels (u w : ℝ → ℝ≥0∞) (hu : Measurable u) (hw : Measurable w) (M : ℝ) (a : ℝ≥0∞) (N : ℕ)
    (hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N) (B : ℝ≥0∞)
    (hlev : ∀ j < N, ∫⁻ s in yhLevel u M a j, u s ^ 2 ≤ B) :
    (∫⁻ s in Set.Icc (-M) M, w s * u s) ≤
      a * (∫⁻ s in Set.Icc (-M) M, w s) +
        (N : ℝ≥0∞) * ((∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2)) := by
  have hcov := yhR_levels_cover u M a N hsup
  -- step 2
  have h2 : (∫⁻ s in Set.Icc (-M) M, w s * u s) ≤
      (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) +
        ∑ j : Fin N, ∫⁻ s in yhLevel u M a j, w s * u s := by
    calc ∫⁻ s in Set.Icc (-M) M, w s * u s
        ≤ ∫⁻ s in (Set.Icc (-M) M ∩ {s | u s < a}) ∪ ⋃ j : Fin N, yhLevel u M a j, w s * u s :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) +
            ∫⁻ s in ⋃ j : Fin N, yhLevel u M a j, w s * u s :=
          lintegral_union_le (μ := volume) (fun s => w s * u s) _ _
      _ ≤ _ := by
          refine add_le_add le_rfl ((lintegral_iUnion_le _ _).trans ?_)
          rw [tsum_fintype]
  have hmeasA : MeasurableSet (Set.Icc (-M) M ∩ {s | u s < a}) :=
    measurableSet_Icc.inter (measurableSet_lt hu measurable_const)
  have h3 : (∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s) ≤ a * (∫⁻ s in Set.Icc (-M) M, w s) := by
    calc ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s * u s
        ≤ ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, a * w s := by
          refine setLIntegral_mono' hmeasA fun s hs => ?_
          rw [mul_comm (w s)]
          exact mul_le_mul' (le_of_lt (show u s < a from hs.2)) le_rfl
      _ = a * ∫⁻ s in Set.Icc (-M) M ∩ {s | u s < a}, w s := lintegral_const_mul _ hw
      _ ≤ _ := by
          exact mul_le_mul_right (lintegral_mono_set Set.inter_subset_left) _
  have h4 : ∀ j : Fin N, ∫⁻ s in yhLevel u M a j, w s * u s ≤
      (∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by
    intro j
    have hsub : yhLevel u M a j ⊆ Set.Icc (-M) M := fun s hs => hs.1
    calc ∫⁻ s in yhLevel u M a j, w s * u s
        ≤ (∫⁻ s in yhLevel u M a j, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
            (∫⁻ s in yhLevel u M a j, u s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          yh_cs _ w u hw.aemeasurable hu.aemeasurable
      _ ≤ _ := by
          refine mul_le_mul (ENNReal.rpow_le_rpow (lintegral_mono_set hsub) (by norm_num))
            (ENNReal.rpow_le_rpow ?_ (by norm_num)) (zero_le) (zero_le)
          simpa [ENNReal.rpow_two] using hlev j j.2
  calc (∫⁻ s in Set.Icc (-M) M, w s * u s)
      ≤ _ := h2
    _ ≤ a * (∫⁻ s in Set.Icc (-M) M, w s) +
        ∑ _j : Fin N, (∫⁻ s in Set.Icc (-M) M, w s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) * B ^ ((1 : ℝ) / 2) := by
          refine add_le_add h3 (Finset.sum_le_sum fun j _ => h4 j)
    _ = _ := by simp

/-- The `L^{3/2}` integral of a bounded function supported in a box is finite. -/
private lemma yhR_Pw_ne_top (φ : ℝ × ℝ × ℝ → ℂ) (K : ℝ) (hK : ∀ y, ‖φ y‖ ≤ K) (L' : ℝ) (hL' : 1 ≤ L')
    (hφB : ∀ y, y ∉ yeBox L' → φ y = 0) :
    (∫⁻ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2)) ≠ ⊤ := by
  have hmeas : MeasurableSet (yeBox L') :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hle : ∀ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2) ≤
      (yeBox L').indicator (fun _ => ENNReal.ofReal K ^ ((3 : ℝ) / 2)) y := by
    intro y
    by_cases hy : y ∈ yeBox L'
    · rw [Set.indicator_of_mem hy]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hK y)
    · rw [Set.indicator_of_notMem hy, hφB y hy]; simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_indicator_const hmeas, yhR_vol_box L' hL']
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top


theorem yh_restr (φ : ℝ × ℝ × ℝ → ℂ) (hφm : Measurable φ) (K : ℝ) (hK : ∀ y, ‖φ y‖ ≤ K) (L' : ℝ)
    (hL' : 1 ≤ L') (hφB : ∀ y, y ∉ yeBox L' → φ y = 0) (M : ℝ) (hM : 2 ≤ M) (N : ℕ)
    (hN : 16 * L' * M ≤ 4 ^ N) :
    ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s ≤
      ENNReal.ofReal (1 + 15 * (N : ℝ)) * (∫⁻ s in Set.Icc (-M) M, yeW s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) *
        (∫⁻ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2)) ^ ((4 : ℝ) / 3) := by
  have hmeas : MeasurableSet (yeBox L') :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hvolf : volume (yeBox L') ≠ ⊤ := by rw [yhR_vol_box L' hL']; exact ENNReal.ofReal_ne_top
  have hφ1 : Integrable φ :=
    (yh_bdd_integrable volume (yeBox L') hmeas hvolf φ hφm.aestronglyMeasurable K hK hφB).1
  set Pw := ∫⁻ y, ‖φ y‖ₑ ^ ((3 : ℝ) / 2) with hPw
  have hPwtop : Pw ≠ ⊤ := yhR_Pw_ne_top φ K hK L' hL' hφB
  set P2 := Pw ^ ((4 : ℝ) / 3) with hP2
  have hP2top : P2 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hPwtop
  set u := yhProf φ with hu
  have hum : Measurable u := yh_prof_measurable φ hφ1
  set c : ℝ≥0∞ := ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3)) with hc
  set W := ∫⁻ s in Set.Icc (-M) M, yeW s ^ (2 : ℝ) with hW
  by_cases hPw0 : Pw = 0
  · -- `φ = 0` almost everywhere
    have hzero : φ =ᵐ[volume] 0 := by
      have h1 : (fun y => ‖φ y‖ₑ ^ ((3 : ℝ) / 2)) =ᵐ[volume] 0 :=
        (lintegral_eq_zero_iff (hφm.eNorm.pow_const _)).mp hPw0
      filter_upwards [h1] with y hy
      have : ‖φ y‖ₑ = 0 := by
        rcases (ENNReal.rpow_eq_zero_iff.mp hy) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (by norm_num)
      simpa using this
    have hker : OneSided.kerFT φ = 0 := by
      funext y
      unfold OneSided.kerFT
      rw [show (0 : (ℝ × ℝ × ℝ) → ℂ) y = 0 from rfl]
      have : (fun l => Complex.exp (-(2 * Real.pi * Complex.I * (dot3 l y : ℂ))) * φ l) =ᵐ[volume] 0 := by
        filter_upwards [hzero] with l hl
        simp [hl]
      simpa using integral_congr_ae this
    have hu0 : ∀ s, u s = 0 := by
      intro s; simp [hu, yhProf, hker]
    simp [hu0]
  · have hPwpos : 0 < Pw := pos_iff_ne_zero.mpr hPw0
    have hP2pos : 0 < P2 := ENNReal.rpow_pos hPwpos hPwtop
    set sq : ℝ := Real.sqrt (2 * M) with hsq
    have hsqpos : 0 < sq := Real.sqrt_pos.mpr (by linarith)
    have hsqM : sq ≤ M := by
      rw [hsq]; apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
    set a : ℝ≥0∞ := ENNReal.ofReal (1 / sq) * P2 with ha
    have ha0 : a ≠ 0 := by
      rw [ha]; exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hP2pos.ne').ne'
    have hatop : a ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP2top
    -- a priori bound
    have hsup : ∀ s ∈ Set.Icc (-M) M, u s < a * 4 ^ N := by
      intro s _
      have h1 : u s ≤ c * (∫⁻ y, ‖φ y‖ₑ ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 3) :=
        yh_sup_bound φ hφm hφ1 s
      have h2 := yh_six_fifths volume (yeBox L') hmeas φ hφm.aemeasurable hφB
      have hvol3 : volume (yeBox L') ^ ((1 : ℝ) / 3) = ENNReal.ofReal (2 * L') := by
        rw [yhR_vol_box L' hL', ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      rw [hvol3] at h2
      have h3 : u s ≤ c * (ENNReal.ofReal (2 * L') * P2) :=
        h1.trans (by gcongr)
      refine h3.trans_lt ?_
      have hκ := yhR_kappa_lt
      have hκpos : 0 < (4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) := by positivity
      have hreal : (4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (2 * L') < 1 / sq * 4 ^ N := by
        have h4 : (16 * L' * M : ℝ) ≤ 4 ^ N := hN
        have h5 : 1 / sq * (16 * L' * M) ≤ 1 / sq * 4 ^ N :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        refine lt_of_lt_of_le ?_ h5
        have h6 : 1 / sq * (16 * L' * M) = 16 * L' * (M / sq) := by field_simp
        rw [h6]
        have h7 : 1 ≤ M / sq := by rw [le_div_iff₀ hsqpos]; linarith
        nlinarith
      have hlt : ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (2 * L')) <
          ENNReal.ofReal (1 / sq * 4 ^ N) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; exact hreal
      have e1 : c * (ENNReal.ofReal (2 * L') * P2) =
          ENNReal.ofReal ((4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (2 * L')) * P2 := by
        rw [hc, ENNReal.ofReal_mul hκpos.le]; ring
      have e2 : a * 4 ^ N = ENNReal.ofReal (1 / sq * 4 ^ N) * P2 := by
        rw [ha, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num; ring
      rw [e1, e2]
      exact ENNReal.mul_lt_mul_left hP2pos.ne' hP2top hlt
    -- the bound `B` on each level
    set B : ℝ≥0∞ := ENNReal.ofReal 225 * P2 ^ 2 with hB
    have hcB : 64 * c * Pw ^ ((8 : ℝ) / 3) ≤ B := by
      rw [hB, ← yhR_sq Pw]
      have hκ := yhR_kappa_lt
      have hκpos : 0 < (4 * Real.pi ^ 2) ^ ((1 : ℝ) / 3) := by positivity
      have : (64 : ℝ≥0∞) * c ≤ ENNReal.ofReal 225 := by
        have : (64 : ℝ≥0∞) = ENNReal.ofReal 64 := by norm_num
        rw [this, hc, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      gcongr
    have hlev : ∀ j < N, ∫⁻ s in yhLevel u M a j, u s ^ 2 ≤ B := by
      intro j _
      have hE : MeasurableSet (yhLevel u M a j) := yh_level_measurable u hum M a j
      have hEsub : yhLevel u M a j ⊆ Set.Icc (-M) M := fun s hs => hs.1
      have hEf : volume (yhLevel u M a j) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hEsub)
      have haj : a * 4 ^ j ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ (by norm_num))
      have hajtop : a * 4 ^ j ≠ ⊤ :=
        ENNReal.mul_ne_top hatop (ENNReal.pow_ne_top (by norm_num))
      have h4top : 4 * (a * 4 ^ j) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hajtop
      have hup : ∀ s ∈ yhLevel u M a j, u s ≤ 4 * (a * 4 ^ j) := by
        intro s hs
        calc u s ≤ a * 4 ^ (j + 1) := hs.2.2.le
          _ = 4 * (a * 4 ^ j) := by ring
      have hdual := yh_level_dual φ hφm hφ1 (yhLevel u M a j) hE hEf (4 * (a * 4 ^ j)) h4top hup
      have := yh_level_bound u hum (yhLevel u M a j) hE hEf (a * 4 ^ j) haj hajtop
        (fun s hs => hs.2.1) hup c (Pw ^ ((8 : ℝ) / 3)) hdual
      exact this.trans hcB
    have hlevels := yhR_levels u yeW hum yd_W_measurable M a N hsup B hlev
    -- the low part
    have hlow : a * ∫⁻ s in Set.Icc (-M) M, yeW s ≤ P2 * W ^ ((1 : ℝ) / 2) := by
      have hcs := yh_cs (volume.restrict (Set.Icc (-M) M)) yeW (fun _ => 1)
        yd_W_measurable.aemeasurable measurable_const.aemeasurable
      simp only [mul_one, ENNReal.one_rpow] at hcs
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
        one_mul] at hcs
      have hsqv : ENNReal.ofReal (M - -M) ^ ((1 : ℝ) / 2) = ENNReal.ofReal sq := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num), hsq, Real.sqrt_eq_rpow]
        congr 1; ring_nf
      rw [hsqv] at hcs
      calc a * ∫⁻ s in Set.Icc (-M) M, yeW s
          ≤ a * (W ^ ((1 : ℝ) / 2) * ENNReal.ofReal sq) := by gcongr
        _ = (ENNReal.ofReal (1 / sq) * ENNReal.ofReal sq) * (P2 * W ^ ((1 : ℝ) / 2)) := by
          rw [ha]; ring
        _ = P2 * W ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hsqpos.ne']
          simp
    have h15 : B ^ ((1 : ℝ) / 2) = ENNReal.ofReal 15 * P2 := by
      rw [hB, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      have : (225 : ℝ) ^ ((1 : ℝ) / 2) = 15 := by
        rw [show (225 : ℝ) = 15 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]; norm_num
    calc ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s
        ≤ _ := hlevels
      _ ≤ P2 * W ^ ((1 : ℝ) / 2) + (N : ℝ≥0∞) * (W ^ ((1 : ℝ) / 2) * (ENNReal.ofReal 15 * P2)) := by
          rw [h15]; exact add_le_add hlow le_rfl
      _ = ENNReal.ofReal (1 + 15 * (N : ℝ)) * W ^ ((1 : ℝ) / 2) * P2 := by
          rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          norm_num; ring

end GwExponent.Algebra
