-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CmFubini
import GwPaper.CmCubicDecay
import GwPaper.CmS2Decay
import GwPaper.CdPlanch

/-!
# CmTailC: `∫_{b ≥ 0, c > 32} ‖G‖^20 ≤ 1/5`, `‖G‖^32 ≤ 1/5000` (package)

Values (mpmath, with the constant 6 of `cm_cubic_decay`): `0.1398` and `8.6e-5`.
Plan. `cm_lint_iter` on the indicator of `cmTailCSet` (`Set.indicator`, `lintegral_indicator`): for fixed `(b, c)` with
`b ≥ 0`, `c > 32` and every `a`: `‖G‖^n ≤ S^{n-2} ‖G‖²` where `S^{n-2}` is `(6/c)^{(n-2)/3}` (from `cm_cubic_decay`; `n = 20`:
`(‖G‖³)^6 ≤ (6/c)^6`, `n = 32`: power 10) for `b ≤ 4c`, and `(8/b)^{(n-2)/2}` (from `cm_S2_decay`, `2b - 6c ≥ b/2` for
`b ≥ 4c`; powers 9 and 15) for `b > 4c`. Then `cd_parseval_le b c`: `∫⁻ a ‖G‖^n ≤ S^{n-2} π`. Remaining 2-D integrals in
closed form (`lintegral_prod` / `setLIntegral_prod`, `integral_Ioi_rpow_of_lt`, `ofReal_integral_eq_lintegral_ofReal`):
`∫_{32}^∞ 4c π (6/c)^p dc = 4π 6^p 32^{2-p}/(p-2)` (`p = 6, 10`) and
`∫_{32}^∞ ∫_{4c}^∞ π (8/b)^q db dc = π 8^q 4^{1-q} 32^{2-q}/((q-1)(q-2))` (`q = 9, 15`); `π < 3.15`, `norm_num`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cmtc_pt (p q n : ℕ) (hn1 : n = 2 + 3 * p) (hn2 : n = 2 + 2 * q) (a b c : ℝ)
    (hb : 0 ≤ b) (hc : 32 < c) :
    ‖cdG ![a, b, c]‖ ^ n ≤
      ‖cdG ![a, b, c]‖ ^ 2 * (if b ≤ 4 * c then (6 / c) ^ p else (8 / b) ^ q) := by
  have hc0 : 0 < c := by linarith
  have hg0 : 0 ≤ ‖cdG ![a, b, c]‖ := norm_nonneg _
  split_ifs with h
  · have h3 : ‖cdG ![a, b, c]‖ ^ 3 ≤ 6 / c := by
      rw [le_div_iff₀ hc0]; exact cm_cubic_decay a b c hc0
    have : ‖cdG ![a, b, c]‖ ^ n = ‖cdG ![a, b, c]‖ ^ 2 * (‖cdG ![a, b, c]‖ ^ 3) ^ p := by
      rw [← pow_mul, ← pow_add, hn1, add_comm]
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 p) (by positivity)
  · replace h := not_le.1 h
    have hb0 : 0 < b := by linarith
    have hS := cm_S2_decay a b c hc0.le (by linarith)
    have h2 : ‖cdG ![a, b, c]‖ ^ 2 ≤ 8 / b := by
      rw [le_div_iff₀ hb0]; nlinarith [sq_nonneg ‖cdG ![a, b, c]‖]
    have : ‖cdG ![a, b, c]‖ ^ n = ‖cdG ![a, b, c]‖ ^ 2 * (‖cdG ![a, b, c]‖ ^ 2) ^ q := by
      rw [← pow_mul, ← pow_add, hn2, add_comm]
    rw [this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 q) (by positivity)

private theorem cmtc_cmF (n : ℕ) (y : Θ) : cmF n y = ENNReal.ofReal (‖cdG y‖ ^ n) := by
  unfold cmF
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private theorem cmtc_meas (n : ℕ) : Measurable (cmF n) := by
  unfold cmF
  have hm : Measurable fun y : Θ => (‖cdG y‖₊ : ℝ≥0∞) :=
    (ENNReal.continuous_coe.comp (continuous_nnNorm.comp cd_continuous_G)).measurable
  exact hm.pow_const n

private theorem cmtc_set : MeasurableSet cmTailCSet := by
  show MeasurableSet ({y : Θ | 0 ≤ y 1} ∩ {y : Θ | (32 : ℝ) < y 2})
  exact (measurableSet_le measurable_const (measurable_pi_apply (1 : Fin 3) : Measurable fun y : Θ => y 1)).inter
    (measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3) : Measurable fun y : Θ => y 2))

/-- inner a-integral. -/
private theorem cmtc_inner (p q n : ℕ) (hn1 : n = 2 + 3 * p) (hn2 : n = 2 + 2 * q) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 32 < c) :
    ∫⁻ a : ℝ, cmF n ![a, b, c] ≤
      ENNReal.ofReal π * ENNReal.ofReal (if b ≤ 4 * c then (6 / c) ^ p else (8 / b) ^ q) := by
  have hH : 0 ≤ (if b ≤ 4 * c then (6 / c) ^ p else (8 / b) ^ q) := by
    have hc0 : 0 < c := by linarith
    split_ifs with h
    · positivity
    · have : 0 < b := by linarith [not_le.1 h]
      positivity
  calc ∫⁻ a : ℝ, cmF n ![a, b, c]
      ≤ ∫⁻ a : ℝ, (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (if b ≤ 4 * c then (6 / c) ^ p else (8 / b) ^ q) := by
        refine lintegral_mono fun a => ?_
        rw [cmtc_cmF, show (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖cdG ![a, b, c]‖ ^ 2) by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal],
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (cmtc_pt p q n hn1 hn2 a b c hb hc)
    _ = (∫⁻ a : ℝ, (‖cdG ![a, b, c]‖₊ : ℝ≥0∞) ^ 2) *
          ENNReal.ofReal (if b ≤ 4 * c then (6 / c) ^ p else (8 / b) ^ q) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' (cd_parseval_le b c) le_rfl


private theorem cmtc_Ioi (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 < x) :
    ∫⁻ t in Ioi x, ENNReal.ofReal (((t ^ (k + 1))⁻¹)) = ENNReal.ofReal (((x ^ k)⁻¹) / k) := by
  have ha : (-(k + 1 : ℝ)) < -1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hint := integrableOn_Ioi_rpow_of_lt ha hx
  have heq : ∀ t ∈ Ioi x, (t ^ (k + 1))⁻¹ = t ^ (-(k + 1 : ℝ)) := by
    intro t ht
    have : (0 : ℝ) < t := hx.trans ht
    rw [Real.rpow_neg this.le, ← Real.rpow_natCast]
    norm_num
  have h1 : ∫⁻ t in Ioi x, ENNReal.ofReal (((t ^ (k + 1))⁻¹)) =
      ∫⁻ t in Ioi x, ENNReal.ofReal (t ^ (-(k + 1 : ℝ))) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [heq t ht])
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
      Real.rpow_nonneg (hx.trans ht).le _)),
    integral_Ioi_rpow_of_lt ha hx]
  congr 1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (-(k + 1 : ℝ) + 1) = -(k : ℝ) := by ring
  rw [this, Real.rpow_neg hx.le, Real.rpow_natCast]
  field_simp

/-- first piece: `b ≤ 4c`. -/
private theorem cmtc_g1 (i : ℕ) :
    ∫⁻ q : ℝ × ℝ, ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2}).indicator
        (fun q => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) q
      = ENNReal.ofReal (4 * 6 ^ (i + 3) * (((32 : ℝ) ^ (i + 1))⁻¹ / ((i + 1 : ℕ) : ℝ))) := by
  have hmS : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2} := by
    show MeasurableSet ({q : ℝ × ℝ | 0 ≤ q.1} ∩ ({q : ℝ × ℝ | q.1 ≤ 4 * q.2} ∩ {q : ℝ × ℝ | (32 : ℝ) < q.2}))
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst (measurable_snd.const_mul 4)).inter
        (measurableSet_lt measurable_const measurable_snd))
  have hm : Measurable (({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2}).indicator
        (fun q : ℝ × ℝ => ENNReal.ofReal ((6 / q.2) ^ (i + 3)))) :=
    Measurable.indicator (by fun_prop) hmS
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
  have key : ∀ c : ℝ, ∫⁻ b : ℝ, ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2}).indicator
        (fun q => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) (b, c)
      = (Ioi (32 : ℝ)).indicator
          (fun c => ENNReal.ofReal (4 * 6 ^ (i + 3) * ((c ^ (i + 2))⁻¹))) c := by
    intro c
    by_cases hc : 32 < c
    · have hc0 : 0 < c := by linarith
      have : (fun b : ℝ => ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2}).indicator
          (fun q => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) (b, c))
          = (Icc 0 (4 * c)).indicator (fun _ => ENNReal.ofReal ((6 / c) ^ (i + 3))) := by
        funext b
        by_cases hb : b ∈ Icc 0 (4 * c)
        · simp only [indicator, mem_setOf_eq, hb, if_true]
          rw [if_pos ⟨hb.1, hb.2, hc⟩]
        · simp only [indicator, mem_setOf_eq, hb, if_false]
          rw [if_neg]
          rintro ⟨h1, h2, _⟩
          exact hb ⟨h1, h2⟩
      rw [this, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        indicator_of_mem (show c ∈ Ioi (32 : ℝ) from hc), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hc' : c ^ (i + 2) ≠ 0 := by positivity
      rw [div_pow, show c ^ (i + 3) = c ^ (i + 2) * c from pow_succ c (i + 2)]
      field_simp
      ring
    · rw [indicator_of_notMem (show c ∉ Ioi (32 : ℝ) from hc)]
      have : (fun b : ℝ => ({q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2}).indicator
          (fun q => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) (b, c)) = fun _ => 0 := by
        funext b
        rw [indicator_of_notMem]
        rintro ⟨_, _, h3⟩
        exact hc h3
      rw [this]; simp
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Ioi]
  have : ∀ c : ℝ, ENNReal.ofReal (4 * 6 ^ (i + 3) * ((c ^ (i + 2))⁻¹)) =
      ENNReal.ofReal (4 * 6 ^ (i + 3)) * ENNReal.ofReal ((c ^ (i + 1 + 1))⁻¹) := by
    intro c
    rw [← ENNReal.ofReal_mul (by positivity)]
  simp_rw [this]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cmtc_Ioi (i + 1) (by omega) 32 (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]


/-- second piece: `b > 4c`. -/
private theorem cmtc_g2 (j : ℕ) :
    ∫⁻ q : ℝ × ℝ, ({q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2}).indicator
        (fun q => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) q
      = ENNReal.ofReal (8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2) *
          (((32 : ℝ) ^ (j + 1))⁻¹ / ((j + 1 : ℕ) : ℝ))) := by
  have hmS : MeasurableSet {q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2} := by
    show MeasurableSet ({q : ℝ × ℝ | 4 * q.2 < q.1} ∩ {q : ℝ × ℝ | (32 : ℝ) < q.2})
    exact (measurableSet_lt (measurable_snd.const_mul 4) measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
  have hm : Measurable (({q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2}).indicator
        (fun q : ℝ × ℝ => ENNReal.ofReal ((8 / q.1) ^ (j + 3)))) :=
    Measurable.indicator (by fun_prop) hmS
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
  have key : ∀ c : ℝ, ∫⁻ b : ℝ, ({q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2}).indicator
        (fun q => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) (b, c)
      = (Ioi (32 : ℝ)).indicator
          (fun c => ENNReal.ofReal (8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2)) *
            ENNReal.ofReal ((c ^ (j + 1 + 1))⁻¹)) c := by
    intro c
    by_cases hc : 32 < c
    · have hc0 : 0 < c := by linarith
      have : (fun b : ℝ => ({q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2}).indicator
          (fun q => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) (b, c))
          = (Ioi (4 * c)).indicator (fun b => ENNReal.ofReal (8 ^ (j + 3)) *
              ENNReal.ofReal ((b ^ (j + 2 + 1))⁻¹)) := by
        funext b
        by_cases hb : b ∈ Ioi (4 * c)
        · have h1 : (b, c) ∈ {q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2} := ⟨hb, hc⟩
          rw [indicator_of_mem h1, indicator_of_mem hb, ← ENNReal.ofReal_mul (by positivity),
            div_pow]
          congr 1
        · have h1 : (b, c) ∉ {q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2} := fun h => hb h.1
          rw [indicator_of_notMem h1, indicator_of_notMem hb]
      rw [this, lintegral_indicator measurableSet_Ioi,
        indicator_of_mem (show c ∈ Ioi (32 : ℝ) from hc),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        cmtc_Ioi (j + 2) (by omega) (4 * c) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hc' : c ^ (j + 2) ≠ 0 := by positivity
      rw [mul_pow, show c ^ (j + 1 + 1) = c ^ (j + 2) from rfl]
      push_cast
      field_simp
    · rw [indicator_of_notMem (show c ∉ Ioi (32 : ℝ) from hc)]
      have : (fun b : ℝ => ({q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2}).indicator
          (fun q => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) (b, c)) = fun _ => 0 := by
        funext b
        rw [indicator_of_notMem]
        rintro ⟨_, h3⟩
        exact hc h3
      rw [this]; simp
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cmtc_Ioi (j + 1) (by omega) 32 (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]


private theorem cmtc_gen (i j n : ℕ) (hn1 : n = 2 + 3 * (i + 3)) (hn2 : n = 2 + 2 * (j + 3)) :
    ∫⁻ y in cmTailCSet, cmF n y ≤ ENNReal.ofReal π *
      (ENNReal.ofReal (4 * 6 ^ (i + 3) * (((32 : ℝ) ^ (i + 1))⁻¹ / ((i + 1 : ℕ) : ℝ))) +
       ENNReal.ofReal (8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2) *
          (((32 : ℝ) ^ (j + 1))⁻¹ / ((j + 1 : ℕ) : ℝ)))) := by
  set R1 : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 4 * q.2 ∧ 32 < q.2} with hR1
  set R2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | 4 * q.2 < q.1 ∧ 32 < q.2} with hR2
  have hmR1 : MeasurableSet R1 := by
    show MeasurableSet ({q : ℝ × ℝ | 0 ≤ q.1} ∩ ({q : ℝ × ℝ | q.1 ≤ 4 * q.2} ∩ {q : ℝ × ℝ | (32 : ℝ) < q.2}))
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst (measurable_snd.const_mul 4)).inter
        (measurableSet_lt measurable_const measurable_snd))
  have hm1 : Measurable (R1.indicator
        (fun q : ℝ × ℝ => ENNReal.ofReal ((6 / q.2) ^ (i + 3)))) :=
    Measurable.indicator (by fun_prop) hmR1
  rw [← lintegral_indicator cmtc_set, cm_lint_iter _ ((cmtc_meas n).indicator cmtc_set)]
  calc ∫⁻ q : ℝ × ℝ, ∫⁻ a : ℝ, cmTailCSet.indicator (cmF n) ![a, q.1, q.2]
      ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal π *
          (R1.indicator (fun q : ℝ × ℝ => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) q +
           R2.indicator (fun q : ℝ × ℝ => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) q) := by
        refine lintegral_mono fun q => ?_
        obtain ⟨b, c⟩ := q
        by_cases h : 0 ≤ b ∧ 32 < c
        · have hmem : ∀ a : ℝ, (![a, b, c] : Θ) ∈ cmTailCSet := by
            intro a
            exact ⟨by simpa using h.1, by simpa [cmCM] using h.2⟩
          have e1 : ∀ a : ℝ, cmTailCSet.indicator (cmF n) ![a, (b, c).1, (b, c).2]
              = cmF n ![a, b, c] := fun a => indicator_of_mem (hmem a) _
          simp_rw [e1]
          refine (cmtc_inner (i + 3) (j + 3) n hn1 hn2 b c h.1 h.2).trans ?_
          refine mul_le_mul_right ?_ _
          by_cases hb : b ≤ 4 * c
          · rw [if_pos hb, indicator_of_mem (show (b, c) ∈ R1 from ⟨h.1, hb, h.2⟩)]
            exact le_self_add
          · rw [if_neg hb, indicator_of_mem (show (b, c) ∈ R2 from ⟨not_le.1 hb, h.2⟩)]
            exact le_add_self
        · have hnot : ∀ a : ℝ, (![a, b, c] : Θ) ∉ cmTailCSet := by
            intro a hh
            apply h
            exact ⟨by simpa using hh.1, by simpa [cmCM] using hh.2⟩
          have e1 : ∀ a : ℝ, cmTailCSet.indicator (cmF n) ![a, (b, c).1, (b, c).2] = 0 :=
            fun a => indicator_of_notMem (hnot a) _
          simp_rw [e1]
          simp
    _ = ENNReal.ofReal π * ((∫⁻ q : ℝ × ℝ,
          R1.indicator (fun q : ℝ × ℝ => ENNReal.ofReal ((6 / q.2) ^ (i + 3))) q) +
          ∫⁻ q : ℝ × ℝ, R2.indicator (fun q : ℝ × ℝ => ENNReal.ofReal ((8 / q.1) ^ (j + 3))) q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
    _ = _ := by rw [hR1, hR2, cmtc_g1, cmtc_g2]

private theorem cmtc_fin (i j n : ℕ) (hn1 : n = 2 + 3 * (i + 3)) (hn2 : n = 2 + 2 * (j + 3))
    (r : ℝ)
    (hr : 63 / 20 * (4 * 6 ^ (i + 3) * (((32 : ℝ) ^ (i + 1))⁻¹ / ((i + 1 : ℕ) : ℝ)) +
       8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2) *
          (((32 : ℝ) ^ (j + 1))⁻¹ / ((j + 1 : ℕ) : ℝ))) ≤ r) :
    ∫⁻ y in cmTailCSet, cmF n y ≤ ENNReal.ofReal r := by
  refine (cmtc_gen i j n hn1 hn2).trans ?_
  have h1 : 0 ≤ 4 * 6 ^ (i + 3) * (((32 : ℝ) ^ (i + 1))⁻¹ / ((i + 1 : ℕ) : ℝ)) := by positivity
  have h2 : 0 ≤ 8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2) *
          (((32 : ℝ) ^ (j + 1))⁻¹ / ((j + 1 : ℕ) : ℝ)) := by positivity
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_mul Real.pi_pos.le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hr)
  have := Real.pi_lt_d2
  have h3 : 0 ≤ 4 * 6 ^ (i + 3) * (((32 : ℝ) ^ (i + 1))⁻¹ / ((i + 1 : ℕ) : ℝ)) +
      8 ^ (j + 3) / ((j + 2 : ℕ) : ℝ) / 4 ^ (j + 2) *
          (((32 : ℝ) ^ (j + 1))⁻¹ / ((j + 1 : ℕ) : ℝ)) := by linarith
  exact mul_le_mul_of_nonneg_right (by norm_num at this ⊢; linarith) h3

theorem cm_tail_c :
    (∫⁻ y in cmTailCSet, cmF 20 y ≤ ENNReal.ofReal (1 / 5)) ∧
      ∫⁻ y in cmTailCSet, cmF 32 y ≤ ENNReal.ofReal (1 / 5000) := by
  constructor
  · exact cmtc_fin 3 6 20 (by norm_num) (by norm_num) _ (by norm_num)
  · exact cmtc_fin 7 12 32 (by norm_num) (by norm_num) _ (by norm_num)

end GwPaper.Cr
