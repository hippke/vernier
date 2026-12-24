-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkCellBound
import GwPaper.CkChi3Law
import GwPaper.CkNumChi3
import GwPaper.CkRadLaw
import GwPaper.CkCellIdx
import GwPaper.CkLevSpec
import GwPaper.IdQtailMono

/-!
# CkModelGain: the gain integral is at least `Σ_a w_a (Q(t_a) - Q(t_{a+1}))`

## Plan
* Pointwise (for `x + A, g` in the region): `ck_cell_bound` gives integrand `≥ ofReal (ckLev a b)` with `(a, b)` the cell;
  so the integrand is `≥ Σ_{a ≤ 120} Σ_{b < 120} 1{t_a ≤ |x+A|² < t_{a+1}} 1{ρ_b ≤ |g| < ρ_{b+1}} ofReal (ckLev a b)`
  (exactly one non-zero term on the region, by `ck_cellA_eq`, `ck_cellB_eq`; zero off the region; `t_0 = 8.43²`).
* Integrate: `lintegral_finsetSum`, `lintegral_const_mul`, `lintegral_indicator` (Fubini is trivial: product of a function
  of `x` and a function of `g`), `ck_rad_cell`, `ck_chi3_cell`, `ck_num_chi3`, `ck_lev_nonneg`, `ck_Pq_nonneg`;
  `ckW a = Σ_b ckPq b ckLev a b`; `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_mul`; `Q(t_a) - Q(t_{a+1}) ≥ 0` from
  `ck_rad_cell` (a measure) or `id_Qtail_antitoneOn`.
Expected 120-220 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr


/-! ## Cells -/

/-- r-cell `a` as a set of `x`. -/
private def ckmg_X (A : V4) (a : ℕ) : Set V4 :=
  {x | ((ckT a : ℚ) : ℝ) ≤ twoF (x + A) ∧ twoF (x + A) < ((ckT (a + 1) : ℚ) : ℝ)}

/-- ρ-cell `b` as a set of `g`. -/
private def ckmg_G (b : ℕ) : Set (Fin 3 → ℝ) :=
  {g | ((ckRho b : ℚ) : ℝ) ≤ ckNorm3 g ∧ ckNorm3 g < ((ckRho (b + 1) : ℚ) : ℝ)}

private lemma ckmg_twoF_meas (A : V4) : Measurable (fun x : V4 => twoF (x + A)) := by
  unfold twoF; fun_prop

private lemma ckmg_norm_meas : Measurable (fun g : Fin 3 → ℝ => ckNorm3 g) := by
  unfold ckNorm3; fun_prop

private lemma ckmg_X_meas (A : V4) (a : ℕ) : MeasurableSet (ckmg_X A a) := by
  unfold ckmg_X
  exact (measurableSet_le measurable_const (ckmg_twoF_meas A)).inter
    (measurableSet_lt (ckmg_twoF_meas A) measurable_const)

private lemma ckmg_G_meas (b : ℕ) : MeasurableSet (ckmg_G b) := by
  unfold ckmg_G
  exact (measurableSet_le measurable_const ckmg_norm_meas).inter
    (measurableSet_lt ckmg_norm_meas measurable_const)

private lemma ckmg_T_cast (a : ℕ) (ha : a ≤ 120) :
    ((ckT a : ℚ) : ℝ) = (843 / 100 + (a : ℝ) / 40) ^ 2 := by
  unfold ckT
  rw [if_pos ha]
  unfold ckR
  push_cast
  ring

/-- Membership in a cell implies the region. -/
private lemma ckmg_region {y : V4} {g : Fin 3 → ℝ} {a b : ℕ} (ha : a ≤ 120) (hb : b < 120)
    (hy : ((ckT a : ℚ) : ℝ) ≤ twoF y ∧ twoF y < ((ckT (a + 1) : ℚ) : ℝ))
    (hg : ((ckRho b : ℚ) : ℝ) ≤ ckNorm3 g ∧ ckNorm3 g < ((ckRho (b + 1) : ℚ) : ℝ)) :
    843 / 100 ≤ Real.sqrt (twoF y) ∧ twoF y < xThr ∧ ckNorm3 g < 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ckmg_T_cast a ha] at hy
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    apply Real.le_sqrt_of_sq_le
    have : (843 / 100 : ℝ) ^ 2 ≤ (843 / 100 + (a : ℝ) / 40) ^ 2 := by nlinarith
    linarith [hy.1]
  · have h1 : ((ckT (a + 1) : ℚ) : ℝ) ≤ 13073 / 100 := by
      by_cases h : a + 1 ≤ 120
      · rw [ckmg_T_cast (a + 1) h]
        have : ((a : ℝ) + 1) ≤ 120 := by exact_mod_cast h
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
      · unfold ckT
        rw [if_neg h]
        norm_num
    unfold xThr
    linarith [hy.2]
  · have := hg.2
    unfold ckRho at this
    push_cast at this
    have hb' : (b : ℝ) + 1 ≤ 120 := by exact_mod_cast hb
    linarith

/-! ## Pointwise lower bound -/

private lemma ckmg_point (A : V4) (x : V4) (g : Fin 3 → ℝ) :
    ∑ a ∈ Finset.range 121, ∑ b ∈ Finset.range 120,
        (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (ckmg_G b).indicator (fun _ => ENNReal.ofReal ((ckLev a b : ℚ) : ℝ)) g ≤
      ({p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧ ckNorm3 p.2 < 6}).indicator
          (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
        gaussianReal (ckMean (ckStepRule (x + A) g) (x + A) g) (ckSig2 (ckStepRule (x + A) g)).toNNReal
          (Ici (Real.sqrt xThr)) := by
  by_cases hR : 843 / 100 ≤ Real.sqrt (twoF (x + A)) ∧ twoF (x + A) < xThr ∧ ckNorm3 g < 6
  · -- in the region
    set y : V4 := x + A with hy
    have hmem : (y, g) ∈ {p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧ ckNorm3 p.2 < 6} := hR
    rw [Set.indicator_of_mem hmem, one_mul]
    obtain ⟨h1, h2, h3⟩ := hR
    have hcb := ck_cell_bound h1 h2 h3
    have hr0 : 0 ≤ Real.sqrt (twoF y) := Real.sqrt_nonneg _
    have hF0 : 0 ≤ twoF y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    have hr2 : Real.sqrt (twoF y) ^ 2 < xThr := by rw [Real.sq_sqrt hF0]; exact h2
    obtain ⟨hA120, -, hTa1, hTa2⟩ := ck_cellA_spec h1 hr2
    obtain ⟨hB120, hρ1, hρ2⟩ := ck_cellB_spec (Real.sqrt_nonneg _) h3
    rw [Real.sq_sqrt hF0] at hTa1 hTa2
    rw [Finset.sum_eq_single (ckCellA (Real.sqrt (twoF y)))]
    · rw [Finset.sum_eq_single (ckCellB (ckNorm3 g))]
      · have hxm : x ∈ ckmg_X A (ckCellA (Real.sqrt (twoF y))) := ⟨hTa1, hTa2⟩
        have hgm : g ∈ ckmg_G (ckCellB (ckNorm3 g)) := ⟨hρ1, hρ2⟩
        rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hgm, one_mul]
        exact hcb
      · intro b _ hb
        have : g ∉ ckmg_G b := by
          intro hgb
          exact hb (ck_cellB_eq hgb.1 hgb.2).symm
        rw [Set.indicator_of_notMem this, mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hB120) h
    · intro a ha hne
      have : x ∉ ckmg_X A a := by
        intro hxa
        exact hne (ck_cellA_eq hr0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (by rw [Real.sq_sqrt hF0]; exact hxa.1)
          (by rw [Real.sq_sqrt hF0]; exact hxa.2)).symm
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- outside the region all terms vanish
    refine le_trans (le_of_eq ?_) _root_.zero_le
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' : a ≤ 120 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : b < 120 := Finset.mem_range.1 hb
    by_cases hx : x ∈ ckmg_X A a
    · by_cases hg : g ∈ ckmg_G b
      · exact absurd (ckmg_region ha' hb' hx hg) hR
      · rw [Set.indicator_of_notMem hg, mul_zero]
    · rw [Set.indicator_of_notMem hx, zero_mul]

/-! ## Integration of the lower bound -/

private lemma ckmg_int (A : V4) :
    ∫⁻ x, ∫⁻ g, ∑ a ∈ Finset.range 121, ∑ b ∈ Finset.range 120,
        (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (ckmg_G b).indicator (fun _ => ENNReal.ofReal ((ckLev a b : ℚ) : ℝ)) g ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) =
      ∑ a ∈ Finset.range 121, ∑ b ∈ Finset.range 120,
        chStd (Fin 4) (ckmg_X A a) * (ENNReal.ofReal ((ckLev a b : ℚ) : ℝ) * chStd (Fin 3) (ckmg_G b)) := by
  have : IsProbabilityMeasure (chStd (Fin 3)) := by unfold chStd; infer_instance
  have : IsProbabilityMeasure (chStd (Fin 4)) := by unfold chStd; infer_instance
  have hinner : ∀ x : V4, ∫⁻ g, ∑ a ∈ Finset.range 121, ∑ b ∈ Finset.range 120,
        (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (ckmg_G b).indicator (fun _ => ENNReal.ofReal ((ckLev a b : ℚ) : ℝ)) g ∂(chStd (Fin 3)) =
      ∑ a ∈ Finset.range 121, (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
        ∑ b ∈ Finset.range 120, ENNReal.ofReal ((ckLev a b : ℚ) : ℝ) * chStd (Fin 3) (ckmg_G b) := by
    intro x
    have hm1 : ∀ a ∈ Finset.range 121, Measurable (fun g : Fin 3 → ℝ => ∑ b ∈ Finset.range 120,
        (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (ckmg_G b).indicator (fun _ => ENNReal.ofReal ((ckLev a b : ℚ) : ℝ)) g) :=
      fun a _ => Finset.measurable_sum _ (fun b _ => measurable_const.mul (measurable_const.indicator (ckmg_G_meas b)))
    rw [lintegral_finsetSum _ hm1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hm2 : ∀ b ∈ Finset.range 120, Measurable (fun g : Fin 3 → ℝ =>
        (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (ckmg_G b).indicator (fun _ => ENNReal.ofReal ((ckLev a b : ℚ) : ℝ)) g) :=
      fun b _ => measurable_const.mul (measurable_const.indicator (ckmg_G_meas b))
    rw [lintegral_finsetSum _ hm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [lintegral_const_mul _ (measurable_const.indicator (ckmg_G_meas b)), lintegral_indicator_const (ckmg_G_meas b)]
  simp_rw [hinner]
  have hm : ∀ a ∈ Finset.range 121, Measurable (fun x : V4 => (ckmg_X A a).indicator (fun _ => (1 : ℝ≥0∞)) x *
      ∑ b ∈ Finset.range 120, ENNReal.ofReal ((ckLev a b : ℚ) : ℝ) * chStd (Fin 3) (ckmg_G b)) :=
    fun a _ => (measurable_const.indicator (ckmg_X_meas A a)).mul measurable_const
  rw [lintegral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_mul_const _ (measurable_const.indicator (ckmg_X_meas A a)), lintegral_indicator_const (ckmg_X_meas A a),
    one_mul, Finset.mul_sum]

/-! ## Cell probabilities -/

private lemma ckmg_d_nonneg (A : V4) {a : ℕ} (ha : a ≤ 120) :
    0 ≤ GwQ1.Qtail ((ckT a : ℚ) : ℝ) (twoF A) - GwQ1.Qtail ((ckT (a + 1) : ℚ) : ℝ) (twoF A) := by
  have hA : 0 ≤ twoF A := Finset.sum_nonneg fun i _ => sq_nonneg (A i)
  have h0 : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ) := by exact_mod_cast ck_T_nonneg a
  have hle : ((ckT a : ℚ) : ℝ) ≤ ((ckT (a + 1) : ℚ) : ℝ) := by exact_mod_cast ck_T_mono ha
  have := GwPaper.Ik.id_Qtail_antitoneOn hA (show ((ckT a : ℚ) : ℝ) ∈ Set.Ici 0 from h0)
    (show ((ckT (a + 1) : ℚ) : ℝ) ∈ Set.Ici 0 from le_trans h0 hle) hle
  simp only at this
  linarith

private lemma ckmg_X_prob (A : V4) {a : ℕ} (ha : a ≤ 120) :
    chStd (Fin 4) (ckmg_X A a) = ENNReal.ofReal
      (GwQ1.Qtail ((ckT a : ℚ) : ℝ) (twoF A) - GwQ1.Qtail ((ckT (a + 1) : ℚ) : ℝ) (twoF A)) := by
  have h0 : (0 : ℝ) ≤ ((ckT a : ℚ) : ℝ) := by exact_mod_cast ck_T_nonneg a
  have hle : ((ckT a : ℚ) : ℝ) ≤ ((ckT (a + 1) : ℚ) : ℝ) := by exact_mod_cast ck_T_mono ha
  exact ck_rad_cell A h0 hle

private lemma ckmg_G_prob_ge {b : ℕ} (hb : b < 120) :
    ENNReal.ofReal ((ckPq b : ℚ) : ℝ) ≤ chStd (Fin 3) (ckmg_G b) := by
  have h0 : (0 : ℝ) ≤ ((ckRho b : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ ckRho b := by unfold ckRho; positivity
    exact_mod_cast this
  have hle : ((ckRho b : ℚ) : ℝ) ≤ ((ckRho (b + 1) : ℚ) : ℝ) := by
    unfold ckRho; push_cast; linarith
  have := ck_chi3_cell h0 hle
  have hset : ckmg_G b = {g | ((ckRho b : ℚ) : ℝ) ≤ ckNorm3 g ∧ ckNorm3 g < ((ckRho (b + 1) : ℚ) : ℝ)} := rfl
  rw [hset, this]
  exact ENNReal.ofReal_le_ofReal (ck_num_chi3 b hb)


theorem ck_model_gain (A : V4) :
    ENNReal.ofReal (∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) *
        (GwQ1.Qtail (ckT a) (twoF A) - GwQ1.Qtail (ckT (a + 1)) (twoF A))) ≤
      ∫⁻ x, ∫⁻ g, ({p : V4 × (Fin 3 → ℝ) | 843 / 100 ≤ Real.sqrt (twoF p.1) ∧ twoF p.1 < xThr ∧ ckNorm3 p.2 < 6}).indicator (fun _ => (1 : ℝ≥0∞)) (x + A, g) *
          gaussianReal (ckMean (ckStepRule (x + A) g) (x + A) g) (ckSig2 (ckStepRule (x + A) g)).toNNReal
            (Ici (Real.sqrt xThr)) ∂(chStd (Fin 3)) ∂(chStd (Fin 4)) := by
  have : IsProbabilityMeasure (chStd (Fin 3)) := by unfold chStd; infer_instance
  have : IsProbabilityMeasure (chStd (Fin 4)) := by unfold chStd; infer_instance
  refine le_trans ?_ (lintegral_mono fun x => lintegral_mono fun g => ckmg_point A x g)
  rw [ckmg_int A]
  have hw : ∀ a, ((ckW a : ℚ) : ℝ) = ∑ b ∈ Finset.range 120, ((ckPq b : ℚ) : ℝ) * ((ckLev a b : ℚ) : ℝ) := by
    intro a; unfold ckW; push_cast; rfl
  have hnn : ∀ a ∈ Finset.range 121, ∀ b ∈ Finset.range 120,
      0 ≤ (GwQ1.Qtail ((ckT a : ℚ) : ℝ) (twoF A) - GwQ1.Qtail ((ckT (a + 1) : ℚ) : ℝ) (twoF A)) *
        (((ckLev a b : ℚ) : ℝ) * ((ckPq b : ℚ) : ℝ)) := by
    intro a ha b _
    have h1 := ckmg_d_nonneg A (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
    have h2 : (0 : ℝ) ≤ ((ckLev a b : ℚ) : ℝ) := by exact_mod_cast ck_lev_nonneg a b
    have h3 : (0 : ℝ) ≤ ((ckPq b : ℚ) : ℝ) := by exact_mod_cast ck_Pq_nonneg b
    positivity
  have hsum : ∑ a ∈ Finset.range 121, ((ckW a : ℚ) : ℝ) *
        (GwQ1.Qtail (ckT a) (twoF A) - GwQ1.Qtail (ckT (a + 1)) (twoF A)) =
      ∑ a ∈ Finset.range 121, ∑ b ∈ Finset.range 120,
        (GwQ1.Qtail ((ckT a : ℚ) : ℝ) (twoF A) - GwQ1.Qtail ((ckT (a + 1) : ℚ) : ℝ) (twoF A)) *
          (((ckLev a b : ℚ) : ℝ) * ((ckPq b : ℚ) : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun a ha => Finset.sum_nonneg (fun b hb => hnn a ha b hb))]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun b hb => hnn a ha b hb)]
  refine Finset.sum_le_sum fun b hb => ?_
  have ha' : a ≤ 120 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb' : b < 120 := Finset.mem_range.1 hb
  have h2 : (0 : ℝ) ≤ ((ckLev a b : ℚ) : ℝ) := by exact_mod_cast ck_lev_nonneg a b
  rw [ENNReal.ofReal_mul (ckmg_d_nonneg A ha'), ENNReal.ofReal_mul h2, ckmg_X_prob A ha']
  gcongr
  exact ckmg_G_prob_ge hb'

end GwPaper.Cr
