-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbAtoms
import GwPaper.TbWeights
import GwPaper.TbCdfLower

/-!
# Tb package `TbOffsetAvg`: the headline -- shift average of the miss ≤ the certificate's atom sum

Statements:
* `tb_avg_lhs`: the shift average equals the average over the uniform offset law on `F`, with the normalised offset
  clipped at 1 (`T x := min (sqn x / (5/4)) 1`; on `F ⊆ truncOct` the clip is inactive);
* `tb_avg_hcdf`: `ofReal (bccF n j) ≤ P_F(T ≤ (j+1)/n)` for `j < n`;
* `tb_offset_avg_aux` (= `tb_offset_avg` of `TbMain`).

Proof plan.
1. `tb_avg_lhs`: `GwReach.lintegral_offset (cellUnif volume F') (cellUnif volume F) (fun u => cellRep hF (θ - u))
   (GwReach.measurable_offset hF hFm θ) (GwReach.map_offset_unif volume hF hF' hFm hF'm θ)
   (fun x => m (sqn x / (5/4))) (hm.measurable.comp (by fun_prop))` (measurability of `sqn`: unfold `sqn`,
   `Finset.measurable_sum`/`Continuous.measurable`; `Monotone.measurable` for `m`). Then `lintegral_congr_ae`:
   `cellUnif volume F = (volume F)⁻¹ • volume.restrict F`; `Measure.ae_smul_measure` (a.e. w.r.t. `c • μ` from a.e.
   w.r.t. `μ`) and `ae_restrict_of_forall_mem hFm`: for `x ∈ F`, `sqn x ≤ 5/4` (`tb_cov_rad x (hsub hx)`), so
   `sqn x / (5/4) ≤ 1` and `min _ 1 = sqn x / (5/4)` (`min_eq_left`, `div_le_one`).
2. `tb_avg_hcdf`: case `j + 1 = n` (`j = n - 1`): `bccF n j = 1` (`tb_bccF_last`); `((j:ℝ)+1)/n = 1`
   (`Nat.cast` arithmetic, `div_self`), the set is `univ` (`min_le_right`), and `cellUnif volume F univ = 1`
   (`GwReach.cellUnif_isProb volume (by rw [tb_vol_fund ..]; norm_num) (by rw [tb_vol_fund ..]; norm_num)`,
   `measure_univ`). Case `j + 1 < n`: `t_j := (j+1)/n < 1`, so `{T ≤ t_j} = {x | sqn x ≤ 5/4 · t_j}`
   (`min_le_iff`: `min a 1 ≤ t ↔ a ≤ t ∨ 1 ≤ t`, and `1 ≤ t` is false; `div_le_iff₀`). Put
   `P := (cellUnif volume F {x | sqn x ≤ 5/4 · t_j}).toReal` and use `tb_bccF_le_of n j hj P ENNReal.toReal_nonneg`:
   for `i ≤ j`, `bccCdfLb t_i ≤ (P_F{sqn ≤ 5/4 t_i}).toReal ≤ P` by `tb_cdf_lb_aux` (via
   `ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)`) and `measure_mono` (`t_i ≤ t_j`: `div_le_div_of_nonneg_right`,
   `Nat.cast_le`), `ENNReal.toReal_mono`. Conclude with `ENNReal.ofReal_le_of_le_toReal`.
3. `tb_offset_avg_aux`: `rw [tb_avg_lhs ...]`; `haveI := GwReach.cellUnif_isProb volume ...` (volume 4: `tb_vol_fund`);
   apply `tb_atoms_aux (cellUnif volume F) T hT n hn (fun j => ((j:ℝ)+1)/n) (bccF n) htj (tb_bccF_mono n)
   (tb_bccF_nonneg n 0) (tb_bccF_last n hn) (tb_avg_hcdf ...) hTn m hm hmfin`, where `hT` is measurability of `T`
   (`Measurable.min`, constants), `htj` from `div_le_div_of_nonneg_right` and `n > 0`, and `hTn ω : T ω ≤ 1 = t_{n-1}`
   (`min_le_right`; `((n - 1 : ℕ) : ℝ) + 1 = n`: `Nat.cast_sub hn`, `Nat.cast_one`, `ring`, `div_self`). The right side
   matches because `bccW n j` unfolds to `bccF n j - (if j = 0 then 0 else bccF n (j - 1))` (`rfl`; `simp only [bccW]`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

private lemma tbo_meas_sqn : Measurable (fun x : Fin 3 → ℝ => sqn x) := by
  unfold sqn
  fun_prop

theorem tb_avg_lhs (F F' : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hF' : GwReach.IsFundCell bccHom F') (hF'm : MeasurableSet F') (θ : Fin 3 → ℝ)
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) :
    ∫⁻ u, m (sqn (GwReach.cellRep hF (θ - u)) / (5 / 4)) ∂(GwReach.cellUnif volume F') =
      ∫⁻ x, m (min (sqn x / (5 / 4)) 1) ∂(GwReach.cellUnif volume F) := by
  have h1 := GwReach.lintegral_offset (GwReach.cellUnif volume F') (GwReach.cellUnif volume F)
    (fun u => GwReach.cellRep hF (θ - u)) (GwReach.measurable_offset hF hFm θ)
    (GwReach.map_offset_unif volume hF hF' hFm hF'm θ)
    (fun x => m (sqn x / (5 / 4))) (hm.measurable.comp (tbo_meas_sqn.div_const _))
  rw [h1]
  apply lintegral_congr_ae
  unfold GwReach.cellUnif
  refine Measure.ae_smul_measure ?_ _
  rw [ae_restrict_iff' hFm]
  refine Filter.Eventually.of_forall fun x hx => ?_
  have hle : sqn x / (5 / 4) ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact tb_cov_rad x (hsub hx)
  simp only [min_eq_left hle]

theorem tb_avg_hcdf (F : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (n : ℕ) (hn : 1 ≤ n) :
    ∀ j < n, ENNReal.ofReal (bccF n j) ≤
      GwReach.cellUnif volume F {x | min (sqn x / (5 / 4)) 1 ≤ ((j : ℝ) + 1) / n} := by
  intro j hj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hjn : j + 1 = n
  · have hb : bccF n j = 1 := by
      have : j = n - 1 := by omega
      rw [this]; exact tb_bccF_last n hn
    have ht : ((j : ℝ) + 1) / n = 1 := by
      have : (j : ℝ) + 1 = n := by exact_mod_cast hjn
      rw [this, div_self hnpos.ne']
    have hset : {x : Fin 3 → ℝ | min (sqn x / (5 / 4)) 1 ≤ ((j : ℝ) + 1) / n} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, ht]
      exact min_le_right _ _
    haveI := GwReach.cellUnif_isProb (volume : Measure (Fin 3 → ℝ)) (F := F)
      (by rw [tb_vol_fund F hF hFm]; norm_num) (by rw [tb_vol_fund F hF hFm]; norm_num)
    rw [hset, measure_univ, hb]
    simp
  · have hjn' : j + 1 < n := by omega
    have htlt : ((j : ℝ) + 1) / n < 1 := by
      rw [div_lt_one hnpos]
      exact_mod_cast hjn'
    have hset : {x : Fin 3 → ℝ | min (sqn x / (5 / 4)) 1 ≤ ((j : ℝ) + 1) / n} =
        {x | sqn x ≤ 5 / 4 * (((j : ℝ) + 1) / n)} := by
      ext x
      simp only [Set.mem_setOf_eq, min_le_iff]
      constructor
      · rintro (h | h)
        · rw [div_le_iff₀ (by norm_num)] at h
          linarith
        · linarith
      · intro h
        left
        rw [div_le_iff₀ (by norm_num)]
        linarith
    rw [hset]
    haveI := GwReach.cellUnif_isProb (volume : Measure (Fin 3 → ℝ)) (F := F)
      (by rw [tb_vol_fund F hF hFm]; norm_num) (by rw [tb_vol_fund F hF hFm]; norm_num)
    apply ENNReal.ofReal_le_of_le_toReal
    apply tb_bccF_le_of n j hjn' _ ENNReal.toReal_nonneg
    intro i hi
    have h1 := tb_cdf_lb_aux F hF hFm hsub hsup (((i : ℝ) + 1) / n)
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at h1
    refine h1.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have : ((i : ℝ) + 1) / n ≤ ((j : ℝ) + 1) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hi) hnpos.le
    linarith

theorem tb_offset_avg_aux (F F' : Set (Fin 3 → ℝ)) (hF : GwReach.IsFundCell bccHom F) (hFm : MeasurableSet F)
    (hsub : F ⊆ truncOct) (hsup : truncOctOpen ⊆ F) (hF' : GwReach.IsFundCell bccHom F')
    (hF'm : MeasurableSet F') (θ : Fin 3 → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) (hmfin : ∀ x, m x ≠ ⊤) :
    ∫⁻ u, m (sqn (GwReach.cellRep hF (θ - u)) / (5 / 4)) ∂(GwReach.cellUnif volume F') ≤
      ∑ j ∈ range n, ENNReal.ofReal (bccW n j) * m (((j : ℝ) + 1) / n) := by
  rw [tb_avg_lhs F F' hF hFm hsub hF' hF'm θ m hm]
  haveI := GwReach.cellUnif_isProb (volume : Measure (Fin 3 → ℝ)) (F := F)
    (by rw [tb_vol_fund F hF hFm]; norm_num) (by rw [tb_vol_fund F hF hFm]; norm_num)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : Measurable (fun x : Fin 3 → ℝ => min (sqn x / (5 / 4)) 1) :=
    (tbo_meas_sqn.div_const _).min measurable_const
  have hmono : Monotone (fun j : ℕ => ((j : ℝ) + 1) / n) := by
    intro a b hab
    exact div_le_div_of_nonneg_right (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
                                         linarith) hnpos.le
  have hTn : ∀ x : Fin 3 → ℝ, min (sqn x / (5 / 4)) 1 ≤ (((n - 1 : ℕ) : ℝ) + 1) / n := by
    intro x
    have : (((n - 1 : ℕ) : ℝ) + 1) / n = 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      have : (n : ℝ) - 1 + 1 = n := by ring
      rw [this, div_self hnpos.ne']
    rw [this]
    exact min_le_right _ _
  have := tb_atoms_aux (GwReach.cellUnif volume F) (fun x => min (sqn x / (5 / 4)) 1) hT n hn
    (fun j => ((j : ℝ) + 1) / n) (bccF n) hmono (tb_bccF_mono n) (tb_bccF_nonneg n 0)
    (tb_bccF_last n hn) (tb_avg_hcdf F hF hFm hsub hsup n hn) hTn m hm hmfin
  simpa only [bccW] using this

end GwPaper.Ct
