-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwHalfCdf

/-!
# Yw: the equiprobable quantizer (package)

`pitLeft t i` (`i < 2^t`) is a point `q ≥ 0` with `F(q) = i/2^t`, below every `z ≥ 0` with `F(z) ≥ i/2^t`; the
magnitude index satisfies `k/2^b ≤ F(|y|) < (k+1)/2^b`; leading bits of the `B`-bit index are the `t`-bit index;
under the null every record has probability exactly `2^{-(B+1)}` (`yw_qT_null`): all recorded bits are fair coins.

Proof plan.
* `yw_pitLeft_spec`: the set `{z ≥ 0 : i/2^t ≤ F z}` is nonempty (`yw_F_tendsto`, `i/2^t < 1`), bounded below by
  `0`, closed (`yw_F_continuous`, `isClosed_le`), so `sInf` belongs to it (`IsClosed.csInf_mem`): `F(q) ≥ i/2^t`;
  if `F(q) > i/2^t` and `q > 0` the IVT (`intermediate_value_Icc` on `[0, q]`, `F 0 = 0 ≤ i/2^t`) gives a smaller
  element, contradiction; if `q = 0`, `F(q) = 0` and `i/2^t ≤ 0`, so `i = 0`.
* `yw_pitLeft_le`: `csInf_le` (bounded below by `0`).
* `yw_pitIdx_spec`: `F|y| < 1` (`yw_F_lt_one`) gives `⌊2^b F⌋₊ ≤ 2^b - 1`, so the `min` is the floor;
  `Nat.floor_le`, `Nat.lt_floor_add_one`, `yw_F_nonneg`.
* `yw_topBits_pit`: `⌊2^B v⌋₊ / 2^(B-t) = ⌊2^B v / 2^(B-t)⌋₊ = ⌊2^t v⌋₊` (`Nat.floor_div_eq_div`,
  `pow_sub₀`), with both `min`s inactive.
* `yw_qT_null`: `{y | digit B y = (s, k)}`: for `s = true` it is `{y > 0 : k/N ≤ F y < (k+1)/N}`
  `= Ioi 0 ∩ Ico (pitLeft B k) (pitLeft B (k+1))` (`N = 2^B`, `k + 1 < N`; for `k + 1 = N` the upper end is `∞`),
  by `yw_pitLeft_spec`, `yw_pitLeft_le` and monotonicity; its probability is
  `(F(q_{k+1}) - F(q_k))/2 = 1/(2N)` (`yw_F_abs_prob`, symmetry `gaussianReal_map_neg`, and
  `P(Y = 0) = 0`). For `s = false` the same with `y ≤ 0` (`|y| = -y`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw


theorem yw_pitLeft_spec (t i : ℕ) (hi : i < 2 ^ t) :
    0 ≤ pitLeft t i ∧ gSignMean (pitLeft t i) = (i : ℝ) / 2 ^ t := by
  set c : ℝ := (i : ℝ) / 2 ^ t with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    exact_mod_cast hi
  set S : Set ℝ := {z : ℝ | 0 ≤ z ∧ c ≤ gSignMean z} with hS
  have hne : S.Nonempty := by
    have h1 : ∀ᶠ z in atTop, c < gSignMean z := yw_F_tendsto.eventually (lt_mem_nhds hc1)
    obtain ⟨z, hz1, hz2⟩ := (h1.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨z, hz2, hz1.le⟩
  have hcl : IsClosed S := by
    have : S = {z : ℝ | 0 ≤ z} ∩ {z | c ≤ gSignMean z} := rfl
    rw [this]
    exact (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const yw_F_continuous)
  have hbdd : BddBelow S := ⟨0, fun z hz => hz.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem hne hbdd
  have hq : pitLeft t i = sInf S := rfl
  rw [hq]
  refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
  by_contra hlt
  push_neg at hlt
  set q := sInf S with hqq
  have hqpos : 0 < q := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, yw_F_zero] at hlt
      linarith
  have hev : ∀ᶠ z in nhds q, c < gSignMean z :=
    yw_F_continuous.continuousAt.eventually (lt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set z := max (q - ε / 2) 0 with hz
  have hzq : z < q := max_lt (by linarith) hqpos
  have hzd : dist z q < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : q - ε / 2 ≤ z := le_max_left _ _
      linarith
    · linarith
  have hzS : z ∈ S := ⟨le_max_right _ _, (hball hzd).le⟩
  exact absurd (csInf_le hbdd hzS) (not_le.2 hzq)

theorem yw_pitLeft_le {t i : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (i : ℝ) / 2 ^ t ≤ gSignMean z) :
    pitLeft t i ≤ z := by
  exact csInf_le ⟨0, fun w hw => hw.1⟩ ⟨hz, h⟩

private lemma yw_pit_val (b : ℕ) (y : ℝ) : (pitIdx b y).val = ⌊(2 : ℝ) ^ b * gSignMean |y|⌋₊ := by
  have h0 : 0 ≤ gSignMean |y| := yw_F_nonneg (abs_nonneg y)
  have h1 := yw_F_lt_one |y|
  have h2 : (2 : ℝ) ^ b * gSignMean |y| < 2 ^ b := by
    have : (0 : ℝ) < 2 ^ b := by positivity
    nlinarith
  have h3 : ⌊(2 : ℝ) ^ b * gSignMean |y|⌋₊ < 2 ^ b := by
    rw [Nat.floor_lt (by positivity)]
    exact_mod_cast h2
  show min _ _ = _
  exact min_eq_left (by have := Nat.sub_add_cancel (Nat.two_pow_pos b); omega)

theorem yw_pitIdx_spec (b : ℕ) (y : ℝ) :
    ((pitIdx b y).val : ℝ) / 2 ^ b ≤ gSignMean |y| ∧ gSignMean |y| < ((pitIdx b y).val + 1 : ℝ) / 2 ^ b := by
  have h0 : 0 ≤ gSignMean |y| := yw_F_nonneg (abs_nonneg y)
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  rw [yw_pit_val]
  constructor
  · rw [div_le_iff₀ hN, mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hN, mul_comm]
    exact Nat.lt_floor_add_one _

theorem yw_topBits_pit (B t : ℕ) (ht : t ≤ B) (y : ℝ) :
    topBits B t (pitIdx B y).val = (pitIdx t y).val := by
  rw [yw_pit_val, yw_pit_val, topBits]
  have h0 : 0 ≤ gSignMean |y| := yw_F_nonneg (abs_nonneg y)
  rw [← Nat.floor_div_natCast]
  congr 1
  have : (2 : ℝ) ^ B = 2 ^ t * 2 ^ (B - t) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [this]
  field_simp


private lemma yw_pit_noatoms : NullSingletonClass (gaussianReal 0 1) :=
  ⟨fun x => (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero) (Real.volume_singleton)⟩

private lemma yw_pit_symm {T : Set ℝ} (hT : MeasurableSet T) :
    (gaussianReal 0 1).real ((fun x : ℝ => -x) ⁻¹' T) = (gaussianReal 0 1).real T := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  simp only [measureReal_def]
  congr 1
  conv_rhs => rw [← h]
  rw [Measure.map_apply measurable_neg hT]

private lemma yw_pit_Icc {z : ℝ} (hz : 0 ≤ z) : (gaussianReal 0 1).real (Set.Icc (-z) z) = gSignMean z := by
  have hs : {y : ℝ | |y| ≤ z} = Set.Icc (-z) z := by
    ext y; simp [abs_le]
  rw [← hs]
  exact yw_F_abs_prob hz

private lemma yw_pit_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioc a b) = (gSignMean b - gSignMean a) / 2 := by
  have hb : 0 ≤ b := ha.trans hab
  haveI : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have e1 : (gaussianReal 0 1).real (Set.Ico (-b) (-a)) = (gaussianReal 0 1).real (Set.Ioc a b) := by
    have : (fun x : ℝ => -x) ⁻¹' (Set.Ioc a b) = Set.Ico (-b) (-a) := by
      ext x; simp [neg_le, lt_neg]
    rw [← this]
    exact yw_pit_symm measurableSet_Ioc
  have e2 : (gaussianReal 0 1).real (Set.Icc (-b) a) =
      (gaussianReal 0 1).real (Set.Ico (-b) (-a)) + (gaussianReal 0 1).real (Set.Icc (-a) a) := by
    rw [← Set.Ico_union_Icc_eq_Icc (by linarith : -b ≤ -a) (by linarith : -a ≤ a)]
    apply measureReal_union _ measurableSet_Icc
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_lt.2 hx'.1)
  have e3 : (gaussianReal 0 1).real (Set.Icc (-b) b) =
      (gaussianReal 0 1).real (Set.Icc (-b) a) + (gaussianReal 0 1).real (Set.Ioc a b) := by
    rw [← Set.Icc_union_Ioc_eq_Icc (by linarith : -b ≤ a) hab]
    apply measureReal_union _ measurableSet_Ioc
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx'.1 (not_lt.2 hx.2)
  rw [yw_pit_Icc hb] at e3
  rw [yw_pit_Icc ha] at e2
  linarith

private lemma yw_pit_mid {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioo a b) = (gSignMean b - gSignMean a) / 2 ∧
    (gaussianReal 0 1).real (Set.Icc a b) = (gSignMean b - gSignMean a) / 2 := by
  haveI := yw_pit_noatoms
  rw [← yw_pit_Ioc ha hab]
  constructor
  · simp only [measureReal_def]
    rw [measure_congr Ioo_ae_eq_Ioc]
  · simp only [measureReal_def]
    rw [measure_congr Ioc_ae_eq_Icc]

private lemma yw_pit_top {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Ioi a) = (1 - gSignMean a) / 2 ∧
    (gaussianReal 0 1).real (Set.Ici a) = (1 - gSignMean a) / 2 := by
  haveI := yw_pit_noatoms
  haveI : IsProbabilityMeasure (gaussianReal 0 1) := inferInstance
  have e1 : (gaussianReal 0 1).real (Set.Iio (-a)) = (gaussianReal 0 1).real (Set.Ioi a) := by
    have : (fun x : ℝ => -x) ⁻¹' (Set.Ioi a) = Set.Iio (-a) := by
      ext x; simp [lt_neg]
    rw [← this]
    exact yw_pit_symm measurableSet_Ioi
  have e2 : (gaussianReal 0 1).real (Set.Iic a) =
      (gaussianReal 0 1).real (Set.Iio (-a)) + (gaussianReal 0 1).real (Set.Icc (-a) a) := by
    rw [← Set.Iio_union_Icc_eq_Iic (by linarith : -a ≤ a)]
    apply measureReal_union _ measurableSet_Icc
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx (not_lt.2 hx'.1)
  have e3 : (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioi a) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.2 fun x hx hx' => absurd hx (not_le.2 hx')) measurableSet_Ioi,
      Set.Iic_union_Ioi]
    simp
  rw [yw_pit_Icc ha] at e2
  have h1 : (gaussianReal 0 1).real (Set.Ioi a) = (1 - gSignMean a) / 2 := by linarith
  refine ⟨h1, ?_⟩
  rw [← h1]
  simp only [measureReal_def]
  rw [measure_congr Ioi_ae_eq_Ici]

/-- digit characterization -/
private lemma yw_pit_char (B : ℕ) (k : Fin (2 ^ B)) (y : ℝ) :
    pitIdx B y = k ↔ (k.val : ℝ) / 2 ^ B ≤ gSignMean |y| ∧ gSignMean |y| < (k.val + 1 : ℝ) / 2 ^ B := by
  have h0 : 0 ≤ gSignMean |y| := yw_F_nonneg (abs_nonneg y)
  have hN : (0 : ℝ) < 2 ^ B := by positivity
  constructor
  · intro h
    have := yw_pitIdx_spec B y
    rw [h] at this
    exact this
  · rintro ⟨h1, h2⟩
    apply Fin.ext
    rw [yw_pit_val, Nat.floor_eq_iff (by positivity)]
    rw [div_le_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    constructor <;> nlinarith

private lemma yw_pit_char_mid (B : ℕ) (k : Fin (2 ^ B)) (hk : k.val + 1 < 2 ^ B) (y : ℝ) :
    pitIdx B y = k ↔ pitLeft B k.val ≤ |y| ∧ |y| < pitLeft B (k.val + 1) := by
  have hN : (0 : ℝ) < 2 ^ B := by positivity
  obtain ⟨-, hFa⟩ := yw_pitLeft_spec B k.val k.isLt
  obtain ⟨-, hFb⟩ := yw_pitLeft_spec B (k.val + 1) hk
  push_cast at hFb
  rw [yw_pit_char]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨yw_pitLeft_le (abs_nonneg y) h1, ?_⟩
    by_contra hh
    rw [not_lt] at hh
    have := yw_F_mono hh
    rw [hFb] at this
    linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := yw_F_mono h1
      rw [hFa] at this
      exact this
    · by_contra hh
      rw [not_lt] at hh
      have := yw_pitLeft_le (abs_nonneg y) (t := B) (i := k.val + 1) (by push_cast; exact hh)
      linarith

private lemma yw_pit_char_top (B : ℕ) (k : Fin (2 ^ B)) (hk : ¬ k.val + 1 < 2 ^ B) (y : ℝ) :
    pitIdx B y = k ↔ pitLeft B k.val ≤ |y| := by
  have hN : (0 : ℝ) < 2 ^ B := by positivity
  obtain ⟨-, hFa⟩ := yw_pitLeft_spec B k.val k.isLt
  have hk1 : k.val + 1 = 2 ^ B := by have := k.isLt; omega
  have hk1' : ((k.val : ℝ) + 1) / 2 ^ B = 1 := by
    rw [div_eq_one_iff_eq hN.ne']
    exact_mod_cast hk1
  rw [yw_pit_char, hk1']
  constructor
  · rintro ⟨h1, -⟩
    exact yw_pitLeft_le (abs_nonneg y) h1
  · intro h1
    refine ⟨?_, yw_F_lt_one _⟩
    have := yw_F_mono h1
    rw [hFa] at this
    exact this

theorem yw_qT_null (B : ℕ) (d : Bool × Fin (2 ^ B)) : qT B 0 d = 1 / 2 ^ (B + 1) := by
  haveI := yw_pit_noatoms
  obtain ⟨s, k⟩ := d
  unfold qT
  change (gaussianReal 0 1).real _ = _
  have hN : (0 : ℝ) < 2 ^ B := by positivity
  obtain ⟨ha0, hFa⟩ := yw_pitLeft_spec B k.val k.isLt
  set a := pitLeft B k.val with ha
  have hmem : ∀ y, digit B y = (s, k) ↔ (decide (0 < y) = s ∧ pitIdx B y = k) := by
    intro y; simp [digit, Prod.ext_iff]
  have hgoal : (1 : ℝ) / 2 ^ (B + 1) = (1 / 2 ^ B) / 2 := by
    rw [pow_succ]; field_simp
  rw [hgoal]
  by_cases hk : k.val + 1 < 2 ^ B
  · obtain ⟨hb0, hFb⟩ := yw_pitLeft_spec B (k.val + 1) hk
    push_cast at hFb
    set b := pitLeft B (k.val + 1) with hb
    have hab : a ≤ b := by
      apply yw_pitLeft_le hb0
      rw [hFb]
      gcongr
      linarith
    obtain ⟨hm1, hm2⟩ := yw_pit_mid ha0 hab
    have hv : (gSignMean b - gSignMean a) / 2 = (1 / 2 ^ B) / 2 := by
      rw [hFa, hFb]; field_simp; ring
    have hch := yw_pit_char_mid B k hk
    cases s
    · -- false
      have hsub1 : (fun x : ℝ => -x) ⁻¹' Set.Ioo a b ⊆ {y : ℝ | digit B y = (false, k)} := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem]
        have hy' : a < -y ∧ -y < b := hy
        have hy0 : ¬ 0 < y := by
          have : 0 < -y := lt_of_le_of_lt ha0 hy'.1
          intro h; linarith
        refine ⟨by simpa using hy0, (hch y).2 ?_⟩
        rw [abs_of_nonpos (by linarith [not_lt.1 hy0])]
        exact ⟨hy'.1.le, hy'.2⟩
      have hsub2 : {y : ℝ | digit B y = (false, k)} ⊆ (fun x : ℝ => -x) ⁻¹' Set.Icc a b := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem] at hy
        have hy0 : ¬ 0 < y := by simpa using hy.1
        have := (hch y).1 hy.2
        rw [abs_of_nonpos (by linarith [not_lt.1 hy0])] at this
        exact ⟨this.1, this.2.le⟩
      have l1 := measureReal_mono hsub1 (μ := gaussianReal 0 1)
      have l2 := measureReal_mono hsub2 (μ := gaussianReal 0 1)
      rw [yw_pit_symm measurableSet_Ioo] at l1
      rw [yw_pit_symm measurableSet_Icc] at l2
      linarith
    · -- true
      have hsub1 : Set.Ioo a b ⊆ {y : ℝ | digit B y = (true, k)} := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem]
        have hy0 : 0 < y := lt_of_le_of_lt ha0 hy.1
        refine ⟨by simpa using hy0, (hch y).2 ?_⟩
        rw [abs_of_pos hy0]
        exact ⟨hy.1.le, hy.2⟩
      have hsub2 : {y : ℝ | digit B y = (true, k)} ⊆ Set.Icc a b := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem] at hy
        have hy0 : 0 < y := by simpa using hy.1
        have := (hch y).1 hy.2
        rw [abs_of_pos hy0] at this
        exact ⟨this.1, this.2.le⟩
      have l1 := measureReal_mono hsub1 (μ := gaussianReal 0 1)
      have l2 := measureReal_mono hsub2 (μ := gaussianReal 0 1)
      linarith
  · obtain ⟨ht1, ht2⟩ := yw_pit_top ha0
    have hv : (1 - gSignMean a) / 2 = (1 / 2 ^ B) / 2 := by
      have hk1 : k.val + 1 = 2 ^ B := by have := k.isLt; omega
      have hk1' : (k.val : ℝ) + 1 = 2 ^ B := by exact_mod_cast hk1
      rw [hFa]
      have : 1 - (k.val : ℝ) / 2 ^ B = 1 / 2 ^ B := by
        field_simp; linarith
      rw [this]
    have hch := yw_pit_char_top B k hk
    cases s
    · have hsub1 : (fun x : ℝ => -x) ⁻¹' Set.Ioi a ⊆ {y : ℝ | digit B y = (false, k)} := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem]
        have hy' : a < -y := hy
        have hy0 : ¬ 0 < y := by
          have : 0 < -y := lt_of_le_of_lt ha0 hy'
          intro h; linarith
        refine ⟨by simpa using hy0, (hch y).2 ?_⟩
        rw [abs_of_nonpos (by linarith [not_lt.1 hy0])]
        exact hy'.le
      have hsub2 : {y : ℝ | digit B y = (false, k)} ⊆ (fun x : ℝ => -x) ⁻¹' Set.Ici a := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem] at hy
        have hy0 : ¬ 0 < y := by simpa using hy.1
        have := (hch y).1 hy.2
        rw [abs_of_nonpos (by linarith [not_lt.1 hy0])] at this
        exact this
      have l1 := measureReal_mono hsub1 (μ := gaussianReal 0 1)
      have l2 := measureReal_mono hsub2 (μ := gaussianReal 0 1)
      rw [yw_pit_symm measurableSet_Ioi] at l1
      rw [yw_pit_symm measurableSet_Ici] at l2
      linarith
    · have hsub1 : Set.Ioi a ⊆ {y : ℝ | digit B y = (true, k)} := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem]
        have hy0 : 0 < y := lt_of_le_of_lt ha0 hy
        refine ⟨by simpa using hy0, (hch y).2 ?_⟩
        rw [abs_of_pos hy0]
        exact hy.le
      have hsub2 : {y : ℝ | digit B y = (true, k)} ⊆ Set.Ici a := by
        intro y hy
        rw [Set.mem_setOf_eq, hmem] at hy
        have hy0 : 0 < y := by simpa using hy.1
        have := (hch y).1 hy.2
        rw [abs_of_pos hy0] at this
        exact this
      have l1 := measureReal_mono hsub1 (μ := gaussianReal 0 1)
      have l2 := measureReal_mono hsub2 (μ := gaussianReal 0 1)
      linarith

end GwPaper.Yw
