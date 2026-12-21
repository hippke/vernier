-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: Theorem A with its numbers, fully machine-checked.

For every adaptive algorithm (design `d` reading `C` distinct samples, any transcript test `φ`) of size
`≤ 0.01` whose realised read sets satisfy the frame condition for every template (model M1), the
population power at the three sample-budget points is below 0.9:

| point | samples `C` | depth `D` | certified population-power bound |
|---|---|---|---|
| A | 1e8 | 14.39 | 0.899570 |
| B | 1e9 | 45.47 | 0.899930 |
| C | 1e10 | 143.77 | 0.899991 |

(`λ(D, c, C)` = the noncentrality mapping `lamU3`, `M = 20000` right Riemann nodes in `c`, `J = 48` Poisson terms,
threshold `tCert = 13.276704 ≤ t_{0.01}`.) The same bounds hold for the curve itself,
`∫_0^1 Q4(0.01, λ(D, c, C)) dc` (`curveA/B/C`).
-/
import GwQ9.PartsA
import GwQ9.PartsB
import GwQ9.PartsC
import GwQ9.Population

open Real Finset GwQ1 GwQ7 MeasureTheory TauCeti Set
open scoped ENNReal

set_option exponentiation.threshold 2048

namespace GwQ9

/-- The kernel-checked blocks give a lower bound of the sum of node values `k = 1..M`. -/
theorem nodes_ge (Kn Kd M J Bk nb : ℕ) (hM : Bk * nb = M) (Lp : ℕ → ℕ)
    (hparts : ∀ i < nb, Nat.ble (Lp i) (sumR (nodeU Kn Kd M J) (Bk * i + 1) Bk) = true) :
    ∑ i ∈ range nb, (Lp i : ℝ) ≤ ∑ k ∈ range M, (nodeU Kn Kd M J (k + 1) : ℝ) := by
  rw [← hM, sum_blocks (fun k => (nodeU Kn Kd (Bk * nb) J (k + 1) : ℝ)) Bk nb]
  refine sum_le_sum fun i hi => ?_
  have h := Nat.le_of_ble_eq_true (hparts i (mem_range.1 hi))
  rw [sumR_eq, ← hM] at h
  have h' : (Lp i : ℝ) ≤ ((∑ k ∈ range Bk, nodeU Kn Kd (Bk * nb) J (Bk * i + 1 + k) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  refine h'.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  rw [show Bk * i + 1 + k = Bk * i + k + 1 by ring]

/-- Right Riemann sum of `UBnd` from the node values. -/
theorem riemann_cert (Cs D : ℝ) (Kn Kd M J : ℕ) (hM : 0 < M) (hKd : 0 < Kd)
    (hC : (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32 = (Kn : ℝ) / Kd)
    (L : ℝ) (hL : L ≤ ∑ k ∈ range M, (nodeU Kn Kd M J (k + 1) : ℝ)) :
    (∑ k ∈ range M, UBnd J tCert (lamU3 Cs D ((k + 1 : ℕ) / M))) / M ≤
      1 - L / (M * ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ)))) := by
  have hS : (0 : ℝ) < (sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ)) := by
    have := sX_pos; have := sQ_pos; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∑ k ∈ range M, UBnd J tCert (lamU3 Cs D ((k + 1 : ℕ) / M)) ≤
      ∑ k ∈ range M, (1 - (nodeU Kn Kd M J (k + 1) : ℝ) / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ)))) :=
    sum_le_sum fun k _ => UBnd_node Cs D Kn Kd M J (k + 1) hM hKd hC
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div] at h1
  rw [div_le_iff₀ hMr]
  have h2 : L / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) ≤
      (∑ k ∈ range M, (nodeU Kn Kd M J (k + 1) : ℝ)) / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) :=
    div_le_div_of_nonneg_right hL hS.le
  have e : (1 - L / (M * ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))))) * M =
      M - L / ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))) := by
    have hM0 : (M : ℝ) ≠ 0 := hMr.ne'
    field_simp <;> ring
  rw [e]
  linarith

/-- The certified curve bound for a sample-budget point, from the kernel blocks; valid for every `λ(c)` between
`0` and `λ(D, c, C)` of the certified point (fewer samples, larger depth). -/
theorem curve_cert (Cs D : ℝ) (hCs : 0 ≤ Cs) (Kn Kd : ℕ) (hKd : 0 < Kd)
    (hC : (16 / 100) * 2 * (75 / 100) * min Tobs (Cs / 2960) / D ^ 2 * 5 / 32 = (Kn : ℝ) / Kd)
    (Lp : ℕ → ℕ) (hparts : ∀ i < 20, Nat.ble (Lp i) (sumR (nodeU Kn Kd 20000 48) (1000 * i + 1) 1000) = true)
    (lamF : ℝ → ℝ) (hlam0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    (hle : ∀ c ∈ Icc (0 : ℝ) 1, lamF c ≤ lamU3 Cs D c) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamF c)) ≤
      ENNReal.ofReal (1 - (∑ i ∈ range 20, (Lp i : ℝ)) /
        ((20000 : ℕ) * ((sX : ℝ) * ((sQ : ℝ) * (sQ : ℝ))))) := by
  have hlam : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamU3 Cs D c := fun c _ => lamU3_nonneg hCs D c
  have hmono : MonotoneOn (lamU3 Cs D) (Icc 0 1) :=
    (lamU3_monotoneOn hCs D).mono Icc_subset_Ici_self
  have h2 := riemann_upper (fun c => ENNReal.ofReal (Q4 (1 / 100) (lamF c)))
    (fun c => UBnd 48 tCert (lamU3 Cs D c))
    (fun a ha b hb hab => UBnd_monotoneOn 48 tCert_nonneg (hlam a ha) (hlam b hb) (hmono ha hb hab))
    (fun c hc => UBnd_nonneg 48 tCert_nonneg (hlam c hc))
    (fun c hc => ENNReal.ofReal_le_ofReal ((Q4_le_Qtail (hlam0 c hc) tCert_nonneg size_tCert).trans
      ((Qtail_le_UBnd 48 tCert_nonneg (hlam0 c hc)).trans
        (UBnd_monotoneOn 48 tCert_nonneg (hlam0 c hc) (hlam c hc) (hle c hc))))) 20000
    (by norm_num)
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  exact riemann_cert Cs D Kn Kd 20000 48 (by norm_num) hKd hC _
    (nodes_ge Kn Kd 20000 48 1000 20 (by norm_num) Lp hparts)

/-! ## The three sample-budget points -/

lemma hC_A : (16 / 100) * 2 * (75 / 100) * min Tobs ((100000000 : ℝ) / 2960) / (1439 / 100 : ℝ) ^ 2
    * 5 / 32 = (KnA : ℝ) / KdA := by
  unfold Tobs KnA KdA; rw [min_eq_right (by norm_num)]; norm_num

lemma hC_B : (16 / 100) * 2 * (75 / 100) * min Tobs ((1000000000 : ℝ) / 2960) / (4547 / 100 : ℝ) ^ 2
    * 5 / 32 = (KnB : ℝ) / KdB := by
  unfold Tobs KnB KdB; rw [min_eq_right (by norm_num)]; norm_num

lemma hC_C : (16 / 100) * 2 * (75 / 100) * min Tobs ((10000000000 : ℝ) / 2960) / (14377 / 100 : ℝ) ^ 2
    * 5 / 32 = (KnC : ℝ) / KdC := by
  unfold Tobs KnC KdC; rw [min_eq_right (by norm_num)]; norm_num

/-- **The curve at (C, D) = (1e8, 14.39)**: `∫_0^1 Q4(0.01, λ(D, c, C)) dc ≤ 0.899570`. -/
theorem curveA : ∫⁻ c in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Q4 (1 / 100) (lamU3 100000000 (1439 / 100) c)) ≤ ENNReal.ofReal (899570 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnA KdA (by unfold KdA; norm_num) hC_A LpA partsA_ok _
    (fun c _ => lamU3_nonneg (by norm_num) _ c) (fun c _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotA_eq, sX_eq, sQ_eq]; unfold LtotA; norm_num

/-- **The curve at (C, D) = (1e9, 45.47)**: `∫_0^1 Q4(0.01, λ(D, c, C)) dc ≤ 0.899930`. -/
theorem curveB : ∫⁻ c in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Q4 (1 / 100) (lamU3 1000000000 (4547 / 100) c)) ≤ ENNReal.ofReal (899930 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnB KdB (by unfold KdB; norm_num) hC_B LpB partsB_ok _
    (fun c _ => lamU3_nonneg (by norm_num) _ c) (fun c _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotB_eq, sX_eq, sQ_eq]; unfold LtotB; norm_num

/-- **The curve at (C, D) = (1e10, 143.77)**: `∫_0^1 Q4(0.01, λ(D, c, C)) dc ≤ 0.899991`. -/
theorem curveC : ∫⁻ c in Icc (0 : ℝ) 1,
    ENNReal.ofReal (Q4 (1 / 100) (lamU3 10000000000 (14377 / 100) c)) ≤ ENNReal.ofReal (899991 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnC KdC (by unfold KdC; norm_num) hC_C LpC partsC_ok _
    (fun c _ => lamU3_nonneg (by norm_num) _ c) (fun c _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotC_eq, sX_eq, sQ_eq]; unfold LtotC; norm_num

/-- The certified curve bounds extend to fewer samples and larger depths (`λ` is monotone). -/
theorem curve_region {Cs D Cs' D' B : ℝ} (hCs : 0 ≤ Cs') (hCle : Cs' ≤ Cs) (hD0 : 0 < D) (hDle : D ≤ D')
    (hcurve : ∀ lamF : ℝ → ℝ, (∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c) →
      (∀ c ∈ Icc (0 : ℝ) 1, lamF c ≤ lamU3 Cs D c) →
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamF c)) ≤ ENNReal.ofReal B) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamU3 Cs' D' c)) ≤ ENNReal.ofReal B :=
  hcurve _ (fun c _ => lamU3_nonneg hCs D' c) (fun c _ => lamU3_anti hCs hCle hD0 hDle c)

lemma regionA (lamF : ℝ → ℝ) (h0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    (hle : ∀ c ∈ Icc (0 : ℝ) 1, lamF c ≤ lamU3 100000000 (1439 / 100) c) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamF c)) ≤ ENNReal.ofReal (899570 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnA KdA (by unfold KdA; norm_num) hC_A LpA partsA_ok lamF h0
    hle).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotA_eq, sX_eq, sQ_eq]; unfold LtotA; norm_num

lemma regionB (lamF : ℝ → ℝ) (h0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    (hle : ∀ c ∈ Icc (0 : ℝ) 1, lamF c ≤ lamU3 1000000000 (4547 / 100) c) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamF c)) ≤ ENNReal.ofReal (899930 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnB KdB (by unfold KdB; norm_num) hC_B LpB partsB_ok lamF h0
    hle).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotB_eq, sX_eq, sQ_eq]; unfold LtotB; norm_num

lemma regionC (lamF : ℝ → ℝ) (h0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ lamF c)
    (hle : ∀ c ∈ Icc (0 : ℝ) 1, lamF c ≤ lamU3 10000000000 (14377 / 100) c) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (Q4 (1 / 100) (lamF c)) ≤ ENNReal.ofReal (899991 / 1000000) := by
  refine (curve_cert _ _ (by norm_num) KnC KdC (by unfold KdC; norm_num) hC_C LpC partsC_ok lamF h0
    hle).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [LtotC_eq, sX_eq, sQ_eq]; unfold LtotC; norm_num

variable {T : Type*} [Fintype T] [DecidableEq T] {C : ℕ}

/-- **Theorem A with numbers, point A (1e8 samples, D = 14.39).** Every adaptive algorithm of size
`≤ 0.01` (M1 frame condition for every template) has population power `≤ 0.899570 < 0.9`. -/
theorem impossibleA (d : Design T C) (hC : C ≤ 100000000) {D : ℝ} (hD : 1439 / 100 ≤ D)
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ 1 / 100) :
    popPower d ν w (lamU3 C D) φ ≤ ENNReal.ofReal (899570 / 1000000) :=
  (theoremA_population_Q4 d ν w hframe _ _ φ hφ hsize).trans
    (curve_region (Cs := 100000000) (D := 1439 / 100) (Nat.cast_nonneg C) (by exact_mod_cast hC) (by norm_num) hD regionA)

/-- **Theorem A with numbers, point B (1e9 samples, D = 45.47).** -/
theorem impossibleB (d : Design T C) (hC : C ≤ 1000000000) {D : ℝ} (hD : 4547 / 100 ≤ D)
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ 1 / 100) :
    popPower d ν w (lamU3 C D) φ ≤ ENNReal.ofReal (899930 / 1000000) :=
  (theoremA_population_Q4 d ν w hframe _ _ φ hφ hsize).trans
    (curve_region (Cs := 1000000000) (D := 4547 / 100) (Nat.cast_nonneg C) (by exact_mod_cast hC) (by norm_num) hD regionB)

/-- **Theorem A with numbers, point C (1e10 samples, D = 143.77).** -/
theorem impossibleC (d : Design T C) (hC : C ≤ 10000000000) {D : ℝ} (hD : 14377 / 100 ≤ D)
    {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ 1 / 100) :
    popPower d ν w (lamU3 C D) φ ≤ ENNReal.ofReal (899991 / 1000000) :=
  (theoremA_population_Q4 d ν w hframe _ _ φ hφ hsize).trans
    (curve_region (Cs := 10000000000) (D := 14377 / 100) (Nat.cast_nonneg C) (by exact_mod_cast hC) (by norm_num) hD regionC)

/-- **The three points, strict form: population power `< 0.9`** for every adaptive algorithm of size
`≤ 0.01` reading `C ≤ 1e8` (resp. `1e9`, `1e10`) samples at depth `D ≥ 14.39` (resp. `45.47`, `143.77`). -/
theorem impossible_lt_nine_tenths (d : Design T C) {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [IsProbabilityMeasure ν] (w : Θ → T → Fin 4 → ℝ) (hframe : ∀ θ, d.IsFrame (w θ))
    (φ : (Fin C → ℝ) → ℝ) (hφ : IsStatisticalTest φ)
    (hsize : ∫ x, φ (d.tr x) ∂dataLaw (0 : T → ℝ) ≤ 1 / 100) (D : ℝ) :
    (C ≤ 100000000 → 1439 / 100 ≤ D → popPower d ν w (lamU3 C D) φ < ENNReal.ofReal (9 / 10)) ∧
    (C ≤ 1000000000 → 4547 / 100 ≤ D → popPower d ν w (lamU3 C D) φ < ENNReal.ofReal (9 / 10)) ∧
    (C ≤ 10000000000 → 14377 / 100 ≤ D → popPower d ν w (lamU3 C D) φ < ENNReal.ofReal (9 / 10)) := by
  have hlt : ∀ x : ℝ, x < 9 / 10 → ENNReal.ofReal x < ENNReal.ofReal (9 / 10) := fun x hx =>
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hx
  refine ⟨fun hC hD => ?_, fun hC hD => ?_, fun hC hD => ?_⟩
  · exact (impossibleA d hC hD ν w hframe φ hφ hsize).trans_lt (hlt _ (by norm_num))
  · exact (impossibleB d hC hD ν w hframe φ hφ hsize).trans_lt (hlt _ (by norm_num))
  · exact (impossibleC d hC hD ν w hframe φ hφ hsize).trans_lt (hlt _ (by norm_num))

end GwQ9
