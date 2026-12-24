-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChNumCov
import GwPaper.NvMain

/-!
# Ch: numeric leaves, the negligible tail cells and `2 Φ̄(8)`  [kernel]

Values: direction 0 cells `[0,80)`: `9.5e-19`; direction 2 cells `[80,160)`:
`9.4e-19`; direction 1 (all 160 cells): `2.4e-24`; `2 Φ̄(8) = 1.2442e-15`.

## Proof plan
Same interval evaluation as `ChNumPE0a`; here crude bounds suffice: on these cells `cmin ≥ 5` (direction 0, `q < 0`;
direction 2, `q > 0`) or `s² ≤ 0.546`, `|t| ≤ 10⁻⁴` (direction 1), so `chEmg(cmin) ≤ Φ̄(cmin/s) + exp(-μ cmin + μ²s²/2)`
is tiny; bound each cell by `chEmg` at the cell's `cmin` (or by the Gaussian cell probability where `cmin` is
small, i.e. for `|q|` near `8`: `Φ̄(q₀) - Φ̄(q₁) ≤ φ(|q|_min)/10`). `2Φ̄(8) ≤ 2 φ(8)/8` (Mills ratio:
`Φ̄(z) ≤ φ(z)/z`, provable by `φ' = -zφ` and integration).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

open GwPaper.Nv NvExpr in
private lemma pe_numA :
    ProbabilityTheory.gaussianPDFReal 0 1 ((57/5)/(129/100)) / ((57/5)/(129/100)) +
      Real.exp (-((1143372/200000) * (57/5)) + (1143372/200000)^2 * ((129/100)^2) / 2) ≤ 1 / 10^16 := by
  have h1 := nv_le (p := 128) (e := .div (gaussPdfE (.div (.rat 57 5) (.rat 129 100))) (.div (.rat 57 5) (.rat 129 100)))
    (n := 1) (d := 10^17) (by decide +kernel)
  have h2 := nv_le (p := 128) (e := .exp (.add (.neg (.mul (.rat 1143372 200000) (.rat 57 5)))
      (.div (.mul (.npow (.rat 1143372 200000) 2) (.npow (.rat 129 100) 2)) (.rat 2 1))))
    (n := 5) (d := 10^17) (by decide +kernel)
  simp only [NvExpr.eval, eval_gaussPdfE] at h1 h2
  norm_num at h1 h2 ⊢
  linarith

open GwPaper.Nv NvExpr in
private lemma pe_numB :
    ProbabilityTheory.gaussianPDFReal 0 1 ((41/5)/(37/50)) / ((41/5)/(37/50)) +
      Real.exp (-((1143372/200000) * (41/5)) + (1143372/200000)^2 * ((37/50)^2) / 2) ≤ 1 / 10^16 := by
  have h1 := nv_le (p := 128) (e := .div (gaussPdfE (.div (.rat 41 5) (.rat 37 50))) (.div (.rat 41 5) (.rat 37 50)))
    (n := 1) (d := 10^17) (by decide +kernel)
  have h2 := nv_le (p := 128) (e := .exp (.add (.neg (.mul (.rat 1143372 200000) (.rat 41 5)))
      (.div (.mul (.npow (.rat 1143372 200000) 2) (.npow (.rat 37 50) 2)) (.rat 2 1))))
    (n := 5) (d := 10^17) (by decide +kernel)
  simp only [NvExpr.eval, eval_gaussPdfE] at h1 h2
  norm_num at h1 h2 ⊢
  linarith

open GwPaper.Nv NvExpr in
private lemma pe_numC :
    ProbabilityTheory.gaussianPDFReal 0 1 ((29/5)/(37/50)) / ((29/5)/(37/50)) +
      Real.exp (-((1143372/200000) * (29/5)) + (1143372/200000)^2 * ((37/50)^2) / 2) ≤ 4 / 10^11 := by
  have h1 := nv_le (p := 128) (e := .div (gaussPdfE (.div (.rat 29 5) (.rat 37 50))) (.div (.rat 29 5) (.rat 37 50)))
    (n := 1) (d := 10^13) (by decide +kernel)
  have h2 := nv_le (p := 128) (e := .exp (.add (.neg (.mul (.rat 1143372 200000) (.rat 29 5)))
      (.div (.mul (.npow (.rat 1143372 200000) 2) (.npow (.rat 37 50) 2)) (.rat 2 1))))
    (n := 35) (d := 10^12) (by decide +kernel)
  simp only [NvExpr.eval, eval_gaussPdfE] at h1 h2
  norm_num at h1 h2 ⊢
  linarith

open GwPaper.Nv NvExpr in
private lemma pe_numM :
    ProbabilityTheory.gaussianPDFReal 0 1 6 / 6 ≤ 2 / 10^9 := by
  have h1 := nv_le (p := 128) (e := .div (gaussPdfE (.rat 6 1)) (.rat 6 1))
    (n := 2) (d := 10^9) (by decide +kernel)
  simp only [NvExpr.eval, eval_gaussPdfE] at h1
  norm_num at h1 ⊢
  linarith

open GwPaper.Nv NvExpr in
private lemma pe_num8 :
    ProbabilityTheory.gaussianPDFReal 0 1 8 / 8 ≤ 64 / 10^17 := by
  have h1 := nv_le (p := 128) (e := .div (gaussPdfE (.rat 8 1)) (.rat 8 1))
    (n := 64) (d := 10^17) (by decide +kernel)
  simp only [NvExpr.eval, eval_gaussPdfE] at h1
  norm_num at h1 ⊢
  linarith

/-! ## Gaussian tail facts -/

private lemma pe_phibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  have hc : Ioi z = (Iic z)ᶜ := by ext x; simp
  rw [GwPaper.Nv.Phi_eq_real, chPhibar, hc, measureReal_compl measurableSet_Iic]
  simp

private lemma pe_phibar_nonneg (z : ℝ) : 0 ≤ chPhibar z := measureReal_nonneg

private lemma pe_phibar_le_one (z : ℝ) : chPhibar z ≤ 1 := measureReal_le_one

private lemma pe_phibar_anti {a b : ℝ} (h : a ≤ b) : chPhibar b ≤ chPhibar a :=
  measureReal_mono (Ioi_subset_Ioi h)

private lemma pe_phibar_neg (z : ℝ) : chPhibar (-z) = 1 - chPhibar z := by
  rw [pe_phibar_eq, pe_phibar_eq, GwPaper.Nv.Phi_neg]

private lemma pe_mills {z : ℝ} (hz : 0 < z) :
    chPhibar z ≤ ProbabilityTheory.gaussianPDFReal 0 1 z / z := by
  rw [pe_phibar_eq]; exact GwPaper.Nv.one_sub_Phi_le_mills hz

/-- EMG tail, upper bound for `c ≥ c0` and `s ≤ smax`. -/
private lemma pe_emg_le {c s μ c0 smax S : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) (hsm : s ≤ smax)
    (hS : s ^ 2 ≤ S) (hc0 : 0 < c0) (hc : c0 ≤ c) :
    chEmg c s μ ≤ ProbabilityTheory.gaussianPDFReal 0 1 (c0 / smax) / (c0 / smax) +
      Real.exp (-(μ * c0) + μ ^ 2 * S / 2) := by
  have hsmax : 0 < smax := lt_of_lt_of_le hs hsm
  have h1 : chPhibar (c / s) ≤ ProbabilityTheory.gaussianPDFReal 0 1 (c0 / smax) / (c0 / smax) := by
    refine le_trans (pe_phibar_anti ?_) (pe_mills (by positivity))
    exact div_le_div₀ (by linarith) hc hs hsm
  have h2 : Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * (1 - chPhibar (c / s - μ * s))
      ≤ Real.exp (-(μ * c0) + μ ^ 2 * S / 2) := by
    have e1 : Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) ≤ Real.exp (-(μ * c0) + μ ^ 2 * S / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hc hμ, mul_le_mul_of_nonneg_left hS (sq_nonneg μ)]
    have e2 : 1 - chPhibar (c / s - μ * s) ≤ 1 := by linarith [pe_phibar_nonneg (c / s - μ * s)]
    calc _ ≤ Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left e2 (Real.exp_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact e1
  unfold chEmg
  linarith

/-- One cell. -/
private lemma pe_cell_le {yb t s smax S c0 B : ℝ} (k : ℕ) (hyb : 0 < yb) (hs : 0 < s)
    (hsm : s ≤ smax) (hS : s ^ 2 ≤ S) (hc0 : 0 < c0)
    (hc : ∀ q : ℝ, -8 + (k : ℝ) / 10 ≤ q → q ≤ -8 + (k : ℝ) / 10 + 1 / 10 →
      c0 ≤ yb - t * q - q ^ 2 / yb)
    (hB : ProbabilityTheory.gaussianPDFReal 0 1 (c0 / smax) / (c0 / smax) +
      Real.exp (-((yb / 2) * c0) + (yb / 2) ^ 2 * S / 2) ≤ B) :
    chPeCell yb t s k ≤
      (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + ((k + 1 : ℕ) : ℝ) / 10)) * B := by
  have hq : (-8 + (k : ℝ) / 10 + 1 / 10) = -8 + ((k + 1 : ℕ) : ℝ) / 10 := by push_cast; ring
  unfold chPeCell
  simp only []
  rw [hq]
  have hmass : 0 ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + ((k + 1 : ℕ) : ℝ) / 10) := by
    have := pe_phibar_anti (a := -8 + (k : ℝ) / 10) (b := -8 + ((k + 1 : ℕ) : ℝ) / 10)
      (by push_cast; linarith)
    linarith
  apply mul_le_mul_of_nonneg_left _ hmass
  refine le_trans (min_le_right _ _) ?_
  have hcm : c0 ≤ min (yb - t * (-8 + (k : ℝ) / 10) - (-8 + (k : ℝ) / 10) ^ 2 / yb)
      (yb - t * (-8 + ((k + 1 : ℕ) : ℝ) / 10) - (-8 + ((k + 1 : ℕ) : ℝ) / 10) ^ 2 / yb) := by
    refine le_min (hc _ le_rfl (by linarith)) ?_
    rw [← hq]
    exact hc _ (by linarith) le_rfl
  refine le_trans (pe_emg_le (by positivity) hs hsm hS hc0 hcm) hB

/-- Chunk bound by telescoping. -/
private lemma pe_chunk_le {yb t s smax S c0 B : ℝ} (k0 k1 : ℕ) (hk : k0 ≤ k1) (hyb : 0 < yb)
    (hs : 0 < s) (hsm : s ≤ smax) (hS : s ^ 2 ≤ S) (hc0 : 0 < c0)
    (hc : ∀ k : ℕ, k0 ≤ k → k < k1 → ∀ q : ℝ, -8 + (k : ℝ) / 10 ≤ q → q ≤ -8 + (k : ℝ) / 10 + 1 / 10 →
      c0 ≤ yb - t * q - q ^ 2 / yb)
    (hB : ProbabilityTheory.gaussianPDFReal 0 1 (c0 / smax) / (c0 / smax) +
      Real.exp (-((yb / 2) * c0) + (yb / 2) ^ 2 * S / 2) ≤ B) :
    chPeChunk yb t s k0 k1 ≤
      (chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + (k1 : ℝ) / 10)) * B := by
  unfold chPeChunk
  have hcell : ∀ k ∈ Finset.Ico k0 k1, chPeCell yb t s k ≤
      (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + ((k + 1 : ℕ) : ℝ) / 10)) * B := by
    intro k hk'
    rw [Finset.mem_Ico] at hk'
    exact pe_cell_le k hyb hs hsm hS hc0 (hc k hk'.1 hk'.2) hB
  refine le_trans (Finset.sum_le_sum hcell) ?_
  rw [← Finset.sum_mul]
  have htel : ∀ n, k0 ≤ n →
      ∑ k ∈ Finset.Ico k0 n, (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + ((k + 1 : ℕ) : ℝ) / 10))
        = chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + (n : ℝ) / 10) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring
  rw [htel k1 hk]

/-! ## Facts on `s` -/

private lemma pe_sp_facts (i : Fin 3) {smax : ℝ} (hsmax : 0 < smax)
    (h : chCa i i - chCaq i i ^ 2 ≤ smax ^ 2) :
    0 < chSp i ∧ chSp i ≤ smax ∧ chSp i ^ 2 ≤ smax ^ 2 := by
  have hp : 0 < chCa i i - chCaq i i ^ 2 := by linarith [ch_num_sp i]
  have hsq : chSp i ^ 2 = chCa i i - chCaq i i ^ 2 := Real.sq_sqrt hp.le
  refine ⟨Real.sqrt_pos.mpr hp, ?_, by rw [hsq]; exact h⟩
  exact Real.sqrt_le_iff.mpr ⟨hsmax.le, h⟩

private lemma pe_g_le_one (k : ℕ) : chPhibar (-8 + (k : ℝ) / 10) ≤ 1 := pe_phibar_le_one _

/-! ## Direction 0 / 2 -/

theorem ch_num_pe_0_lo : chPeChunk chYb (chCaq 0 0) (chSp 0) 0 80 ≤ 1 / 10 ^ 15 := by
  obtain ⟨-, -, -, g0, -, -⟩ := ch_num_enclose
  rw [abs_le] at g0
  obtain ⟨hs, hsm, hS⟩ := pe_sp_facts 0 (smax := 129 / 100) (by norm_num) (by
    obtain ⟨h0, -, -, g0, -, -⟩ := ch_num_enclose
    rw [abs_le] at h0 g0
    nlinarith [g0.1, g0.2, h0.1, h0.2])
  have hyb : 0 < chYb := by unfold chYb; norm_num
  have := pe_chunk_le (yb := chYb) (t := chCaq 0 0) (s := chSp 0) (smax := 129 / 100)
    (S := (129 / 100) ^ 2) (c0 := 57 / 5) (B := 1 / 10 ^ 16) 0 80 (by norm_num) hyb hs hsm hS
    (by norm_num) ?_ ?_
  · refine le_trans this ?_
    have h1 := pe_g_le_one 0
    have h2 := pe_phibar_nonneg (-8 + ((80 : ℕ) : ℝ) / 10)
    nlinarith
  · intro k _ hk q hq1 hq2
    have hk' : (k : ℝ) ≤ 79 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    unfold chYb
    nlinarith [g0.1, g0.2, mul_nonneg (by linarith : (0:ℝ) ≤ 8 + q) (by linarith : (0:ℝ) ≤ -q)]
  · have := pe_numA
    unfold chYb
    norm_num at this ⊢
    exact this

theorem ch_num_pe_2_hi : chPeChunk chYb (chCaq 2 2) (chSp 2) 80 160 ≤ 1 / 10 ^ 15 := by
  obtain ⟨-, -, h2, -, -, g2⟩ := ch_num_enclose
  rw [abs_le] at h2 g2
  obtain ⟨hs, hsm, hS⟩ := pe_sp_facts 2 (smax := 129 / 100) (by norm_num)
    (by nlinarith [g2.1, g2.2, h2.1, h2.2])
  have hyb : 0 < chYb := by unfold chYb; norm_num
  have := pe_chunk_le (yb := chYb) (t := chCaq 2 2) (s := chSp 2) (smax := 129 / 100)
    (S := (129 / 100) ^ 2) (c0 := 57 / 5) (B := 1 / 10 ^ 16) 80 160 (by norm_num) hyb hs hsm hS
    (by norm_num) ?_ ?_
  · refine le_trans this ?_
    have h1 := pe_g_le_one 80
    have h2 := pe_phibar_nonneg (-8 + ((160 : ℕ) : ℝ) / 10)
    nlinarith
  · intro k hk _ q hq1 hq2
    have hk' : (80 : ℝ) ≤ k := by exact_mod_cast hk
    have hk'' : (k : ℝ) ≤ 159 := by exact_mod_cast Nat.lt_succ_iff.mp ‹k < 160›
    unfold chYb
    nlinarith [g2.1, g2.2, mul_nonneg (by linarith : (0:ℝ) ≤ q) (by linarith : (0:ℝ) ≤ 8 - q),
      mul_nonneg (by linarith : (0:ℝ) ≤ q) (by linarith : (0:ℝ) ≤ -(chCaq 2 2) - 193 / 100)]
  · have := pe_numA
    unfold chYb
    norm_num at this ⊢
    exact this

theorem ch_num_pe_1 : chPeChunk chYb (chCaq 1 1) (chSp 1) 0 160 ≤ 1 / 10 ^ 15 := by
  obtain ⟨-, h1, -, -, g1, -⟩ := ch_num_enclose
  rw [abs_le] at h1 g1
  obtain ⟨hs, hsm, hS⟩ := pe_sp_facts 1 (smax := 37 / 50) (by norm_num)
    (by nlinarith [g1.1, g1.2, h1.1, h1.2])
  have hyb : 0 < chYb := by unfold chYb; norm_num
  have split : chPeChunk chYb (chCaq 1 1) (chSp 1) 0 160 =
      chPeChunk chYb (chCaq 1 1) (chSp 1) 0 20 + chPeChunk chYb (chCaq 1 1) (chSp 1) 20 140 +
        chPeChunk chYb (chCaq 1 1) (chSp 1) 140 160 := by
    unfold chPeChunk
    rw [Finset.sum_Ico_consecutive _ (show 0 ≤ 20 by norm_num) (show 20 ≤ 140 by norm_num),
      Finset.sum_Ico_consecutive _ (show 0 ≤ 140 by norm_num) (show 140 ≤ 160 by norm_num)]
  have hM := pe_numM
  have hMills := pe_mills (z := 6) (by norm_num)
  have hP6 : chPhibar 6 ≤ 2 / 10 ^ 9 := le_trans hMills hM
  have hP6' := pe_phibar_nonneg 6
  have hP8 := pe_phibar_nonneg 8
  -- crude bound on c
  have hcB : ∀ q : ℝ, -8 ≤ q → q ≤ 8 → 29 / 5 ≤ chYb - chCaq 1 1 * q - q ^ 2 / chYb := by
    intro q hq1 hq2
    unfold chYb
    nlinarith [g1.1, g1.2, mul_nonneg (by linarith : (0:ℝ) ≤ q + 8) (by linarith : (0:ℝ) ≤ 8 - q),
      mul_nonneg (by linarith : (0:ℝ) ≤ chCaq 1 1 + 1 / 10 ^ 4) (by linarith : (0:ℝ) ≤ 8 - q),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 10 ^ 4 - chCaq 1 1) (by linarith : (0:ℝ) ≤ q + 8)]
  have hcA : ∀ q : ℝ, -6 ≤ q → q ≤ 6 → 41 / 5 ≤ chYb - chCaq 1 1 * q - q ^ 2 / chYb := by
    intro q hq1 hq2
    unfold chYb
    nlinarith [g1.1, g1.2, mul_nonneg (by linarith : (0:ℝ) ≤ q + 6) (by linarith : (0:ℝ) ≤ 6 - q),
      mul_nonneg (by linarith : (0:ℝ) ≤ chCaq 1 1 + 1 / 10 ^ 4) (by linarith : (0:ℝ) ≤ 6 - q),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 10 ^ 4 - chCaq 1 1) (by linarith : (0:ℝ) ≤ q + 6)]
  have hBnum : ProbabilityTheory.gaussianPDFReal 0 1 ((29/5)/(37/50)) / ((29/5)/(37/50)) +
      Real.exp (-((chYb / 2) * (29/5)) + (chYb / 2) ^ 2 * ((37/50)^2) / 2) ≤ 4 / 10^11 := by
    have := pe_numC
    unfold chYb
    norm_num at this ⊢
    exact this
  have hAnum : ProbabilityTheory.gaussianPDFReal 0 1 ((41/5)/(37/50)) / ((41/5)/(37/50)) +
      Real.exp (-((chYb / 2) * (41/5)) + (chYb / 2) ^ 2 * ((37/50)^2) / 2) ≤ 1 / 10^16 := by
    have := pe_numB
    unfold chYb
    norm_num at this ⊢
    exact this
  -- the three chunks
  have c1 := pe_chunk_le (yb := chYb) (t := chCaq 1 1) (s := chSp 1) (smax := 37 / 50)
    (S := (37 / 50) ^ 2) (c0 := 29 / 5) (B := 4 / 10 ^ 11) 0 20 (by norm_num) hyb hs hsm hS
    (by norm_num) (fun k _ hk q hq1 hq2 => by
      have hk' : (k : ℝ) ≤ 19 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      exact hcB q (by linarith) (by linarith)) hBnum
  have c2 := pe_chunk_le (yb := chYb) (t := chCaq 1 1) (s := chSp 1) (smax := 37 / 50)
    (S := (37 / 50) ^ 2) (c0 := 41 / 5) (B := 1 / 10 ^ 16) 20 140 (by norm_num) hyb hs hsm hS
    (by norm_num) (fun k hk0 hk q hq1 hq2 => by
      have hk' : (k : ℝ) ≤ 139 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hk0' : (20 : ℝ) ≤ k := by exact_mod_cast hk0
      exact hcA q (by linarith) (by linarith)) hAnum
  have c3 := pe_chunk_le (yb := chYb) (t := chCaq 1 1) (s := chSp 1) (smax := 37 / 50)
    (S := (37 / 50) ^ 2) (c0 := 29 / 5) (B := 4 / 10 ^ 11) 140 160 (by norm_num) hyb hs hsm hS
    (by norm_num) (fun k hk0 hk q hq1 hq2 => by
      have hk' : (k : ℝ) ≤ 159 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hk0' : (140 : ℝ) ≤ k := by exact_mod_cast hk0
      exact hcB q (by linarith) (by linarith)) hBnum
  -- masses
  have e0 : (-8 + ((0 : ℕ) : ℝ) / 10) = -8 := by norm_num
  have e20 : (-8 + ((20 : ℕ) : ℝ) / 10) = -6 := by norm_num
  have e140 : (-8 + ((140 : ℕ) : ℝ) / 10) = 6 := by norm_num
  have e160 : (-8 + ((160 : ℕ) : ℝ) / 10) = 8 := by norm_num
  rw [e0, e20] at c1
  rw [e20, e140] at c2
  rw [e140, e160] at c3
  have n8 := pe_phibar_neg 8
  have n6 := pe_phibar_neg 6
  have m1 : chPhibar (-8) - chPhibar (-6) ≤ 2 / 10 ^ 9 := by
    have : chPhibar (-8) = 1 - chPhibar 8 := n8
    have : chPhibar (-6) = 1 - chPhibar 6 := n6
    linarith
  have m2 : 0 ≤ chPhibar (-6) - chPhibar 6 := by
    have := pe_phibar_le_one 6
    have : chPhibar (-6) = 1 - chPhibar 6 := n6
    linarith
  have m2' : chPhibar (-6) - chPhibar 6 ≤ 1 := by
    have : chPhibar (-6) = 1 - chPhibar 6 := n6
    linarith
  have m3 : chPhibar 6 - chPhibar 8 ≤ 2 / 10 ^ 9 := by linarith
  have m1' : 0 ≤ chPhibar (-8) - chPhibar (-6) := by
    have : chPhibar (-8) = 1 - chPhibar 8 := n8
    have : chPhibar (-6) = 1 - chPhibar 6 := n6
    have := pe_phibar_le_one 8
    have := pe_phibar_anti (a := 6) (b := 8) (by norm_num)
    linarith
  have m3' : 0 ≤ chPhibar 6 - chPhibar 8 := by
    have := pe_phibar_anti (a := 6) (b := 8) (by norm_num)
    linarith
  rw [split]
  have t1 : (chPhibar (-8) - chPhibar (-6)) * (4 / 10 ^ 11) ≤ (2 / 10 ^ 9) * (4 / 10 ^ 11) :=
    mul_le_mul_of_nonneg_right m1 (by norm_num)
  have t2 : (chPhibar (-6) - chPhibar 6) * (1 / 10 ^ 16) ≤ 1 * (1 / 10 ^ 16) :=
    mul_le_mul_of_nonneg_right m2' (by norm_num)
  have t3 : (chPhibar 6 - chPhibar 8) * (4 / 10 ^ 11) ≤ (2 / 10 ^ 9) * (4 / 10 ^ 11) :=
    mul_le_mul_of_nonneg_right m3 (by norm_num)
  norm_num at t1 t2 t3 c1 c2 c3 ⊢
  linarith

theorem ch_num_phibar8 : 2 * chPhibar 8 ≤ 13 / 10 ^ 16 := by
  have h := pe_mills (z := 8) (by norm_num)
  have := pe_num8
  norm_num at h this ⊢
  linarith

end GwPaper.Cr
