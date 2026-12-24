-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkVolGen
import GwPaper.CiKbox
import GwPaper.CiGam

/-!
# CkKin: sources near the boundary lie in six thin slabs

A whitened step `|s| ≤ 0.45` moves `f` by at most `h₀ = 0.45 (1 + Mw₂₀/Mw₂₂)/Mw₀₀`, `fdot` by at most
`h₁ = 0.45/Mw₁₁`, `fddot` by at most `h₂ = 0.45/Mw₂₂` (`ckStep`, `|s_i| ≤ |s|`). So `θ₀ ∈ K \ ckKin` violates one
constraint after a move, hence lies in one of six slabs (`f` within `h₀` of 20 or 1500; `fdot` within `h₁` of 0 or within
`h₁ + h₀/τ` of `-f/τ`; `fddot` within `h₂` of 0 or within `h₂ + 5h₀/τ²` of `5f/τ²`), each a region between graphs
(`ck_vol_graph`). This replaces the Steiner inequality of U6 (exact slab sum / vol(K) = 3.1486e-5,
Steiner estimate 3.15e-5).

## Plan
* `ck_kin_closed`: `ckKin = ⋂_{|s| ≤ 9/20} (· + ckStep s)⁻¹' Kbox` (`ci_kbox_closed`, `isClosed_iInter`, continuity of
  translation).
* `ck_step_bounds`: unfold `ckStep`; `|s i| ≤ ckNorm3 s` (`Real.abs_le_sqrt`, `single_le_sum`); positivity of the `chMw`
  diagonal entries (`ci_Tspan_pos`, `Real.pi_pos`, `Real.sqrt_pos`).
* `ck_vol_K_diff`: `K \ ckKin ⊆ ⋃ of six sets` (if `θ₀ ∈ K` and each slab condition fails, every constraint holds after any
  move with these bounds: linear inequalities, `linarith`); `measure_union_le` five times, `measure_mono` into
  `ck_vol_graph` regions, closed-form integrals (`integral_pow`, `integral_const_mul`), and `ckSlab` is their sum.
Expected 150-280 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-- Maximal move of `f` under a whitened step of length `≤ 0.45`. -/
def ckH0 : ℝ := 9 / 20 * (1 + chMw 2 0 / chMw 2 2) / chMw 0 0
/-- Maximal move of `fdot`. -/
def ckH1 : ℝ := 9 / 20 / chMw 1 1
/-- Maximal move of `fddot`. -/
def ckH2 : ℝ := 9 / 20 / chMw 2 2

/-- Sum of the six slab volumes. -/
def ckSlab : ℝ :=
  5 * ((fLo + ckH0) ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) + 5 * (fHi ^ 3 - (fHi - ckH0) ^ 3) / (3 * tauSD ^ 3) +
    ckH1 * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) +
    (ckH1 + ckH0 / tauSD) * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) +
    ckH2 * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD)) +
    (ckH2 + 5 * ckH0 / tauSD ^ 2) * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD))

private lemma ckkin_chMw00 : chMw 0 0 = π * Tspan / Real.sqrt 3 := by simp [chMw]
private lemma ckkin_chMw11 : chMw 1 1 = π * Tspan ^ 2 / (6 * Real.sqrt 5) := by simp [chMw]
private lemma ckkin_chMw22 : chMw 2 2 = π * Tspan ^ 3 / (60 * Real.sqrt 7) := by simp [chMw]
private lemma ckkin_chMw20 : chMw 2 0 = π * Tspan ^ 3 / (40 * Real.sqrt 3) := by simp [chMw]

private lemma ckkin_pos_chMw : 0 < chMw 0 0 ∧ 0 < chMw 1 1 ∧ 0 < chMw 2 2 ∧ 0 < chMw 2 0 := by
  have hT := ci_Tspan_pos
  have hp := Real.pi_pos
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  rw [ckkin_chMw00, ckkin_chMw11, ckkin_chMw22, ckkin_chMw20]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity

theorem ck_kin_closed : IsClosed ckKin := by
  have : ckKin = ⋂ s : Fin 3 → ℝ, ⋂ _ : ckNorm3 s ≤ 9 / 20, (fun θ : Θ => θ + ckStep s) ⁻¹' Kbox := by
    ext θ
    simp [ckKin]
  rw [this]
  exact isClosed_iInter fun s => isClosed_iInter fun _ => ci_kbox_closed.preimage (by fun_prop)

private lemma ckkin_abs_le (s : Fin 3 → ℝ) (i : Fin 3) : |s i| ≤ ckNorm3 s := by
  apply Real.abs_le_sqrt
  have := Finset.single_le_sum (f := fun a : Fin 3 => s a ^ 2) (fun a _ => sq_nonneg (s a))
    (Finset.mem_univ i)
  simpa using this

private lemma ckkin_H_nonneg : 0 ≤ ckH0 ∧ 0 ≤ ckH1 ∧ 0 ≤ ckH2 := by
  obtain ⟨h0, h1, h2, h20⟩ := ckkin_pos_chMw
  refine ⟨?_, ?_, ?_⟩
  · unfold ckH0; positivity
  · unfold ckH1; positivity
  · unfold ckH2; positivity

theorem ck_step_bounds (s : Fin 3 → ℝ) (hs : ckNorm3 s ≤ 9 / 20) :
    |ckStep s 0| ≤ ckH0 ∧ |ckStep s 1| ≤ ckH1 ∧ |ckStep s 2| ≤ ckH2 := by
  obtain ⟨h0, h1, h2, h20⟩ := ckkin_pos_chMw
  have a0 : |s 0| ≤ 9 / 20 := (ckkin_abs_le s 0).trans hs
  have a1 : |s 1| ≤ 9 / 20 := (ckkin_abs_le s 1).trans hs
  have a2 : |s 2| ≤ 9 / 20 := (ckkin_abs_le s 2).trans hs
  refine ⟨?_, ?_, ?_⟩
  · simp only [ckStep, Matrix.cons_val_zero]
    unfold ckH0
    rw [abs_div, abs_of_pos h0]
    apply div_le_div_of_nonneg_right _ h0.le
    have e : s 0 - chMw 2 0 * (s 2 / chMw 2 2) = s 0 - (chMw 2 0 / chMw 2 2) * s 2 := by ring
    rw [e]
    have hq : 0 < chMw 2 0 / chMw 2 2 := div_pos h20 h2
    calc |s 0 - chMw 2 0 / chMw 2 2 * s 2| ≤ |s 0| + |chMw 2 0 / chMw 2 2 * s 2| := abs_sub _ _
      _ = |s 0| + chMw 2 0 / chMw 2 2 * |s 2| := by rw [abs_mul, abs_of_pos hq]
      _ ≤ 9 / 20 + chMw 2 0 / chMw 2 2 * (9 / 20) := by gcongr
      _ = _ := by ring
  · simp only [ckStep, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold ckH1
    rw [abs_div, abs_of_pos h1]
    exact div_le_div_of_nonneg_right a1 h1.le
  · simp only [ckStep]
    unfold ckH2
    show |s 2 / chMw 2 2| ≤ _
    rw [abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right a2 h2.le

private lemma ckkin_tau_pos : 0 < tauSD := by unfold tauSD; norm_num

private lemma ckkin_H0_le : ckH0 ≤ 1 := by
  obtain ⟨h0, h1, h2, h20⟩ := ckkin_pos_chMw
  have hp : (3 : ℝ) < π := Real.pi_gt_three
  have hT : (3 : ℝ) * 10 ^ 7 ≤ Tspan := by unfold Tspan; norm_num
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := by linarith
  have h7p : 0 < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have hq : chMw 2 0 / chMw 2 2 ≤ 5 := by
    rw [ckkin_chMw20, ckkin_chMw22]
    have hTp : 0 < Tspan := by linarith
    have hpp : 0 < π := by linarith
    have hP : 0 < π * Tspan ^ 3 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e : 5 * (π * Tspan ^ 3 / (60 * Real.sqrt 7)) = π * Tspan ^ 3 / (12 * Real.sqrt 7) := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left hP.le (by positivity) (by nlinarith)
  have hM : 100 ≤ chMw 0 0 := by
    rw [ckkin_chMw00, le_div_iff₀ h3p]
    nlinarith
  unfold ckH0
  rw [div_le_one h0]
  have : 0 ≤ chMw 2 0 / chMw 2 2 := (div_pos h20 h2).le
  nlinarith

private lemma ckkin_int2 (c a b : ℝ) : ∫ f in a..b, c * f ^ 2 = c * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma ckkin_int1 (c a b : ℝ) : ∫ f in a..b, c * f = c * (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma ckkin_cong {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (F : ℝ → ℝ) :
    ∫ f in a..b, F (max f 0) = ∫ f in a..b, F f := by
  refine intervalIntegral.integral_congr fun f hf => ?_
  rw [Set.uIcc_of_le hab] at hf
  show F (max f 0) = F f
  rw [max_eq_left (by linarith [hf.1])]

private lemma ckkin_reg {a b : ℝ} (hab : a ≤ b) {l1 u1 l2 u2 : ℝ → ℝ} (hl1 : Continuous l1) (hu1 : Continuous u1)
    (hl2 : Continuous l2) (hu2 : Continuous u2) (h1 : ∀ f, l1 f ≤ u1 f) (h2 : ∀ f, l2 f ≤ u2 f) {S : Set Θ}
    (hS : S ⊆ {θ : Θ | θ 0 ∈ Icc a b ∧ θ 1 ∈ Icc (l1 (θ 0)) (u1 (θ 0)) ∧ θ 2 ∈ Icc (l2 (θ 0)) (u2 (θ 0))})
    (x : ℝ) (hx : (∫ f in a..b, (u1 f - l1 f) * (u2 f - l2 f)) = x) :
    0 ≤ x ∧ volume S ≤ ENNReal.ofReal x := by
  refine ⟨?_, ?_⟩
  · rw [← hx]
    exact intervalIntegral.integral_nonneg hab fun f _ => mul_nonneg (by linarith [h1 f]) (by linarith [h2 f])
  · rw [← hx]
    exact (measure_mono hS).trans (ck_vol_graph hab hl1 hu1 hl2 hu2 h1 h2).le

private def ckkinR1 : Set Θ := {θ | θ 0 ∈ Icc fLo (fLo + ckH0) ∧ θ 1 ∈ Icc (-(θ 0 / tauSD)) 0 ∧
  θ 2 ∈ Icc 0 (5 * θ 0 / tauSD ^ 2)}
private def ckkinR2 : Set Θ := {θ | θ 0 ∈ Icc (fHi - ckH0) fHi ∧ θ 1 ∈ Icc (-(θ 0 / tauSD)) 0 ∧
  θ 2 ∈ Icc 0 (5 * θ 0 / tauSD ^ 2)}
private def ckkinR3 : Set Θ := {θ | θ 0 ∈ Icc fLo fHi ∧ θ 1 ∈ Icc (-ckH1) 0 ∧
  θ 2 ∈ Icc 0 (5 * θ 0 / tauSD ^ 2)}
private def ckkinR4 : Set Θ := {θ | θ 0 ∈ Icc fLo fHi ∧ θ 1 ∈ Icc (-(θ 0 / tauSD)) (-(θ 0 / tauSD) + (ckH1 + ckH0 / tauSD)) ∧
  θ 2 ∈ Icc 0 (5 * θ 0 / tauSD ^ 2)}
private def ckkinR5 : Set Θ := {θ | θ 0 ∈ Icc fLo fHi ∧ θ 1 ∈ Icc (-(θ 0 / tauSD)) 0 ∧ θ 2 ∈ Icc 0 ckH2}
private def ckkinR6 : Set Θ := {θ | θ 0 ∈ Icc fLo fHi ∧ θ 1 ∈ Icc (-(θ 0 / tauSD)) 0 ∧
  θ 2 ∈ Icc (5 * θ 0 / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2)) (5 * θ 0 / tauSD ^ 2)}

private lemma ckkin_R1 : 0 ≤ 5 * ((fLo + ckH0) ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3) ∧
    volume ckkinR1 ≤ ENNReal.ofReal (5 * ((fLo + ckH0) ^ 3 - fLo ^ 3) / (3 * tauSD ^ 3)) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fLo := by unfold fLo; norm_num
  refine ckkin_reg (a := fLo) (b := fLo + ckH0) (l1 := fun f => -(max f 0 / tauSD)) (u1 := fun _ => 0) (l2 := fun _ => 0)
    (u2 := fun f => 5 * max f 0 / tauSD ^ 2) (by linarith) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun f => by have := le_max_right f 0; show -(max f 0 / tauSD) ≤ 0; rw [neg_nonpos]; positivity)
    (fun f => by have := le_max_right f 0; show (0:ℝ) ≤ 5 * max f 0 / tauSD ^ 2; positivity) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, ?_, ?_⟩
    · show θ 1 ∈ Icc (-(max (θ 0) 0 / tauSD)) 0
      rw [hm]; exact h1
    · show θ 2 ∈ Icc 0 (5 * max (θ 0) 0 / tauSD ^ 2)
      rw [hm]; exact h2
  · rw [ckkin_cong hfl (by linarith) (fun m => (0 - -(m / tauSD)) * (5 * m / tauSD ^ 2 - 0))]
    have : (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) = fun f => (5 / tauSD ^ 3) * f ^ 2 := by
      funext f; field_simp; ring
    show ∫ f in fLo..(fLo + ckH0), (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) f = _
    rw [this, ckkin_int2]
    field_simp


private lemma ckkin_R2 : 0 ≤ 5 * (fHi ^ 3 - (fHi - ckH0) ^ 3) / (3 * tauSD ^ 3) ∧
    volume ckkinR2 ≤ ENNReal.ofReal (5 * (fHi ^ 3 - (fHi - ckH0) ^ 3) / (3 * tauSD ^ 3)) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have H0' := ckkin_H0_le
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fHi - ckH0 := by unfold fHi; linarith
  refine ckkin_reg (a := fHi - ckH0) (b := fHi) (l1 := fun f => -(max f 0 / tauSD)) (u1 := fun _ => 0)
    (l2 := fun _ => 0) (u2 := fun f => 5 * max f 0 / tauSD ^ 2) (by linarith) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
    (fun f => by have := le_max_right f 0; show -(max f 0 / tauSD) ≤ 0; rw [neg_nonpos]; positivity)
    (fun f => by have := le_max_right f 0; show (0:ℝ) ≤ 5 * max f 0 / tauSD ^ 2; positivity) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, ?_, ?_⟩
    · show θ 1 ∈ Icc (-(max (θ 0) 0 / tauSD)) 0
      rw [hm]; exact h1
    · show θ 2 ∈ Icc 0 (5 * max (θ 0) 0 / tauSD ^ 2)
      rw [hm]; exact h2
  · rw [ckkin_cong hfl (by unfold fHi; linarith) (fun m => (0 - -(m / tauSD)) * (5 * m / tauSD ^ 2 - 0))]
    have : (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) = fun f => (5 / tauSD ^ 3) * f ^ 2 := by
      funext f; field_simp; ring
    show ∫ f in (fHi - ckH0)..fHi, (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) f = _
    rw [this, ckkin_int2]
    field_simp

private lemma ckkin_R3 : 0 ≤ ckH1 * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) ∧
    volume ckkinR3 ≤ ENNReal.ofReal (ckH1 * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2))) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fLo := by unfold fLo; norm_num
  refine ckkin_reg (a := fLo) (b := fHi) (l1 := fun _ => -ckH1) (u1 := fun _ => 0)
    (l2 := fun _ => 0) (u2 := fun f => 5 * max f 0 / tauSD ^ 2) (by unfold fLo fHi; norm_num) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun f => by show -ckH1 ≤ 0; linarith)
    (fun f => by have := le_max_right f 0; show (0:ℝ) ≤ 5 * max f 0 / tauSD ^ 2; positivity) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, h1, ?_⟩
    show θ 2 ∈ Icc 0 (5 * max (θ 0) 0 / tauSD ^ 2)
    rw [hm]; exact h2
  · rw [ckkin_cong hfl (by unfold fLo fHi; norm_num) (fun m => (0 - -ckH1) * (5 * m / tauSD ^ 2 - 0))]
    have : (fun f : ℝ => (0 - -ckH1) * (5 * f / tauSD ^ 2 - 0)) = fun f => (ckH1 * 5 / tauSD ^ 2) * f := by
      funext f; field_simp; ring
    show ∫ f in fLo..fHi, (fun f : ℝ => (0 - -ckH1) * (5 * f / tauSD ^ 2 - 0)) f = _
    rw [this, ckkin_int1]
    field_simp

private lemma ckkin_R4 : 0 ≤ (ckH1 + ckH0 / tauSD) * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2)) ∧
    volume ckkinR4 ≤ ENNReal.ofReal ((ckH1 + ckH0 / tauSD) * (5 * (fHi ^ 2 - fLo ^ 2) / (2 * tauSD ^ 2))) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fLo := by unfold fLo; norm_num
  have hc : 0 ≤ ckH1 + ckH0 / tauSD := by positivity
  refine ckkin_reg (a := fLo) (b := fHi) (l1 := fun f => -(max f 0 / tauSD))
    (u1 := fun f => -(max f 0 / tauSD) + (ckH1 + ckH0 / tauSD))
    (l2 := fun _ => 0) (u2 := fun f => 5 * max f 0 / tauSD ^ 2) (by unfold fLo fHi; norm_num) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun f => by show -(max f 0 / tauSD) ≤ -(max f 0 / tauSD) + (ckH1 + ckH0 / tauSD); linarith)
    (fun f => by have := le_max_right f 0; show (0:ℝ) ≤ 5 * max f 0 / tauSD ^ 2; positivity) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, ?_, ?_⟩
    · show θ 1 ∈ Icc (-(max (θ 0) 0 / tauSD)) (-(max (θ 0) 0 / tauSD) + (ckH1 + ckH0 / tauSD))
      rw [hm]; exact h1
    · show θ 2 ∈ Icc 0 (5 * max (θ 0) 0 / tauSD ^ 2)
      rw [hm]; exact h2
  · rw [ckkin_cong hfl (by unfold fLo fHi; norm_num) (fun m => (-(m / tauSD) + (ckH1 + ckH0 / tauSD) - -(m / tauSD)) * (5 * m / tauSD ^ 2 - 0))]
    have : (fun f : ℝ => (-(f / tauSD) + (ckH1 + ckH0 / tauSD) - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) =
        fun f => ((ckH1 + ckH0 / tauSD) * 5 / tauSD ^ 2) * f := by
      funext f; field_simp; ring
    show ∫ f in fLo..fHi, (fun f : ℝ => (-(f / tauSD) + (ckH1 + ckH0 / tauSD) - -(f / tauSD)) * (5 * f / tauSD ^ 2 - 0)) f = _
    rw [this, ckkin_int1]
    field_simp

private lemma ckkin_R5 : 0 ≤ ckH2 * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD)) ∧
    volume ckkinR5 ≤ ENNReal.ofReal (ckH2 * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD))) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fLo := by unfold fLo; norm_num
  refine ckkin_reg (a := fLo) (b := fHi) (l1 := fun f => -(max f 0 / tauSD)) (u1 := fun _ => 0)
    (l2 := fun _ => 0) (u2 := fun _ => ckH2) (by unfold fLo fHi; norm_num) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
    (fun f => by have := le_max_right f 0; show -(max f 0 / tauSD) ≤ 0; rw [neg_nonpos]; positivity)
    (fun f => by show (0:ℝ) ≤ ckH2; exact H2) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, ?_, h2⟩
    show θ 1 ∈ Icc (-(max (θ 0) 0 / tauSD)) 0
    rw [hm]; exact h1
  · rw [ckkin_cong hfl (by unfold fLo fHi; norm_num) (fun m => (0 - -(m / tauSD)) * (ckH2 - 0))]
    have : (fun f : ℝ => (0 - -(f / tauSD)) * (ckH2 - 0)) = fun f => (ckH2 / tauSD) * f := by
      funext f; field_simp; ring
    show ∫ f in fLo..fHi, (fun f : ℝ => (0 - -(f / tauSD)) * (ckH2 - 0)) f = _
    rw [this, ckkin_int1]
    field_simp

private lemma ckkin_R6 : 0 ≤ (ckH2 + 5 * ckH0 / tauSD ^ 2) * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD)) ∧
    volume ckkinR6 ≤ ENNReal.ofReal ((ckH2 + 5 * ckH0 / tauSD ^ 2) * ((fHi ^ 2 - fLo ^ 2) / (2 * tauSD))) := by
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hfl : (0 : ℝ) ≤ fLo := by unfold fLo; norm_num
  have hc : 0 ≤ ckH2 + 5 * ckH0 / tauSD ^ 2 := by positivity
  refine ckkin_reg (a := fLo) (b := fHi) (l1 := fun f => -(max f 0 / tauSD)) (u1 := fun _ => 0)
    (l2 := fun f => 5 * max f 0 / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2))
    (u2 := fun f => 5 * max f 0 / tauSD ^ 2) (by unfold fLo fHi; norm_num) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
    (fun f => by have := le_max_right f 0; show -(max f 0 / tauSD) ≤ 0; rw [neg_nonpos]; positivity)
    (fun f => by show 5 * max f 0 / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2) ≤ 5 * max f 0 / tauSD ^ 2; linarith) ?_ _ ?_
  · rintro θ ⟨h0, h1, h2⟩
    have hm : max (θ 0) 0 = θ 0 := max_eq_left (by linarith [h0.1])
    refine ⟨h0, ?_, ?_⟩
    · show θ 1 ∈ Icc (-(max (θ 0) 0 / tauSD)) 0
      rw [hm]; exact h1
    · show θ 2 ∈ Icc (5 * max (θ 0) 0 / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2)) (5 * max (θ 0) 0 / tauSD ^ 2)
      rw [hm]; exact h2
  · rw [ckkin_cong hfl (by unfold fLo fHi; norm_num) (fun m => (0 - -(m / tauSD)) * (5 * m / tauSD ^ 2 - (5 * m / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2))))]
    have : (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - (5 * f / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2)))) =
        fun f => ((ckH2 + 5 * ckH0 / tauSD ^ 2) / tauSD) * f := by
      funext f; field_simp; ring
    show ∫ f in fLo..fHi, (fun f : ℝ => (0 - -(f / tauSD)) * (5 * f / tauSD ^ 2 - (5 * f / tauSD ^ 2 - (ckH2 + 5 * ckH0 / tauSD ^ 2)))) f = _
    rw [this, ckkin_int1]
    field_simp

private lemma ckkin_sub : Kbox \ ckKin ⊆ ckkinR1 ∪ ckkinR2 ∪ ckkinR3 ∪ ckkinR4 ∪ ckkinR5 ∪ ckkinR6 := by
  rintro θ ⟨hK, hnot⟩
  obtain ⟨H0, H1, H2⟩ := ckkin_H_nonneg
  have ht := ckkin_tau_pos
  have hnot' : ∃ s : Fin 3 → ℝ, ckNorm3 s ≤ 9 / 20 ∧ θ + ckStep s ∉ Kbox := by
    unfold ckKin at hnot
    simp only [mem_ofPred_eq, not_forall] at hnot
    obtain ⟨s, hs, hv⟩ := hnot
    exact ⟨s, hs, hv⟩
  obtain ⟨s, hs, hv⟩ := hnot'
  obtain ⟨b0, b1, b2⟩ := ck_step_bounds s hs
  rw [abs_le] at b0 b1 b2
  have k0 := hK 0
  have k1 := hK 1
  have k2 := hK 2
  simp only [loC, hiC, Fin.isValue, ite_true] at k0 k1 k2
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ite_false, ite_true] at k0 k1 k2
  have key : (θ 0 + ckStep s 0 < fLo) ∨ (fHi < θ 0 + ckStep s 0) ∨
      (θ 1 + ckStep s 1 < -((θ 0 + ckStep s 0) / tauSD)) ∨ (0 < θ 1 + ckStep s 1) ∨
      (θ 2 + ckStep s 2 < 0) ∨ (5 * (θ 0 + ckStep s 0) / tauSD ^ 2 < θ 2 + ckStep s 2) := by
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    apply hv
    intro i
    fin_cases i
    · simp only [loC, hiC, Fin.isValue, ite_true, Fin.zero_eta, Pi.add_apply]
      exact ⟨c1, c2⟩
    · simp only [loC, hiC, Fin.isValue, Fin.mk_one, Pi.add_apply, show (1 : Fin 3) ≠ 0 by decide, ite_false,
        ite_true]
      exact ⟨c3, c4⟩
    · simp only [loC, hiC, Fin.isValue, Fin.reduceFinMk, Pi.add_apply, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true]
      exact ⟨c5, c6⟩
  have e1 : (θ 0 + ckStep s 0) / tauSD = θ 0 / tauSD + ckStep s 0 / tauSD := add_div _ _ _
  have e2 : -(ckH0 / tauSD) ≤ ckStep s 0 / tauSD := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) ht.le
  have e3 : 5 * (θ 0 + ckStep s 0) / tauSD ^ 2 = 5 * θ 0 / tauSD ^ 2 + 5 * ckStep s 0 / tauSD ^ 2 := by ring
  have e4 : -(5 * ckH0 / tauSD ^ 2) ≤ 5 * ckStep s 0 / tauSD ^ 2 := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmem0 : θ 0 ∈ Icc fLo fHi := ⟨k0.1, k0.2⟩
  rcases key with c | c | c | c | c | c
  · left; left; left; left; left
    exact ⟨⟨k0.1, by linarith⟩, k1, k2⟩
  · left; left; left; left; right
    exact ⟨⟨by linarith, k0.2⟩, k1, k2⟩
  · rw [e1] at c
    left; left; right
    exact ⟨hmem0, ⟨k1.1, by linarith⟩, k2⟩
  · left; left; left; right
    exact ⟨hmem0, ⟨by linarith, k1.2⟩, k2⟩
  · left; right
    exact ⟨hmem0, k1, ⟨k2.1, by linarith⟩⟩
  · rw [e3] at c
    right
    exact ⟨hmem0, k1, ⟨by linarith, k2.2⟩⟩

theorem ck_vol_K_diff : volume (Kbox \ ckKin) ≤ ENNReal.ofReal ckSlab := by
  obtain ⟨a1, v1⟩ := ckkin_R1
  obtain ⟨a2, v2⟩ := ckkin_R2
  obtain ⟨a3, v3⟩ := ckkin_R3
  obtain ⟨a4, v4⟩ := ckkin_R4
  obtain ⟨a5, v5⟩ := ckkin_R5
  obtain ⟨a6, v6⟩ := ckkin_R6
  have hu : volume (ckkinR1 ∪ ckkinR2 ∪ ckkinR3 ∪ ckkinR4 ∪ ckkinR5 ∪ ckkinR6) ≤
      volume ckkinR1 + volume ckkinR2 + volume ckkinR3 + volume ckkinR4 + volume ckkinR5 + volume ckkinR6 := by
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact measure_union_le _ _
  calc volume (Kbox \ ckKin) ≤ _ := measure_mono ckkin_sub
    _ ≤ _ := hu
    _ ≤ ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ +
          ENNReal.ofReal _ := by gcongr
    _ = ENNReal.ofReal ckSlab := by
      unfold ckSlab
      rw [← ENNReal.ofReal_add a1 a2, ← ENNReal.ofReal_add (by positivity) a3,
        ← ENNReal.ofReal_add (by positivity) a4, ← ENNReal.ofReal_add (by positivity) a5,
        ← ENNReal.ofReal_add (by positivity) a6]

end GwPaper.Cr
