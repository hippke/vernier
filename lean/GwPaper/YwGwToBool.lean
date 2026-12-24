-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwSimBits
import GwPaper.YwRotBits
import GwPaper.YwSimTV
import GwPaper.YwRotTV
import GwPaper.YwChirpR
import GwPaper.YwBoxAvg
import GwExponent.Algebra.YoChirpSums
import GwExponent.Algebra.YoMain

/-!
# Yw: a digital GW test on the box prior gives a Boolean test on the lattice prior (package)

Direction "GW fast ⇒ Boolean fast" (so: Boolean hard ⇒ GW hard). For every digital test circuit `A` (format `b`) and
parameters `L ≥ 1`, `t, b ≤ B`, `0 ≤ ρ₀ ≤ 1`, sign amplitude `0 ≤ h ≤ √n/2`, there is a Boolean test circuit with
at most `size A + 2n simCost(t,r) + n rotCost(r)` gates, EXACTLY the null acceptance of `A` on digitized `N(0, I)`
data, and lattice-averaged acceptance at least the box-averaged acceptance of `A` at Gaussian amplitude
`hG = ρ₀ h/(√2 L)` minus the simulation and rotation errors. (Non-uniform: the circuit depends on `A` through one
fixed label offset `δ*`.)

Proof plan. Let `F θ = dAcc m b hG A θ`; continuous (`yw_dAcc_continuous`) hence measurable, values in `[0,1]`
(`yw_accR_mem`, `integral_mono` on a probability measure). `yw_box_exists` gives `δ* ∈ cell` with
`dAltBox ≤ (1/N) ∑_θ F(labelR θ + δ*)`. Circuit: `Bc = (A.pre (simCirc m b B t r (tabTau L t r)) (2n) (2n(B+r))).pre
(rotCirc m δ* ρ₀ r) (2n) (n(3r+2))`. Size: `yw_pre_size` twice, `yw_simCirc_size`, `yw_rotCirc_size`. `Bc.N = 2n`.
Acceptance on `bBits x`: `yw_rot_acc` (the inner test has `N = 2n`), then `yw_sim_acc`: equals
`rotAvg (simAvg (accR A ∘ dBits)) x`. Null: `yw_rot_null` then `yw_sim_null` (= `dNull`). Alternative, label `θ`:
`yw_rot_tv` with `a = chirpMean m h θ` (`|a| ≤ 1/2`: `yo_chirp_abs_le_half`; `∑ a² ≤ h²`: `yo_chirp_sum_sq`;
pairs `≤ h⁴/n`: `yw_chirpR_pairs` with `yo_main_grid_eq`), so the error is `≤ ywChirpErrRot m h r`
(monotonicity of `½√(e^x - 1)`), and the rotated ideal means are `chirpMeanR m (ρ₀ h/√2) (labelR θ + δ*)`
(`yw_rotMean_chirp`) `= L · chirpMeanR m hG (labelR θ + δ*)` (`yw_chirpR_scale`). Then `yw_sim_tv` with
`μ = chirpMeanR m hG (labelR θ + δ*)` (`|L μ| ≤ ρ₀ h/(√2 √n) ≤ 1/2`, `yw_chirpR_abs`) and the sums
`yw_chirpR_sum_sq`, `yw_chirpR_sum_four` bound the error by `ywChirpErrSim m hG L t r`. Average over `θ`
(`mixExpect` unfolds to the label average; `Finset.sum_div`, `abs_sub_le`), then `δ*`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private instance ywg_prob {ι : Type*} [Fintype ι] (v : ι → ℝ) : IsProbabilityMeasure (gShift v) := by
  unfold gShift gNull; infer_instance

private lemma ywg_tab_nonneg (L : ℝ) (t r : ℕ) : 0 ≤ ywTab L t r := by
  unfold ywTab
  have h1 : 0 ≤ 12 * Real.exp (-(L ^ 2) / 2) / L ^ 2 := by positivity
  have h2 : 0 ≤ 3 * (1 / (2 ^ t * (2 * (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi))))) ^ 2 := by positivity
  have h3 : 0 ≤ 3 * (L * 2 / 2 ^ r) ^ 2 := by positivity
  linarith

private lemma ywg_err_sim_le (m t r : ℕ) (L hG : ℝ) (μ : CIdx m → ℝ) (h2 : ∑ j, μ j ^ 2 ≤ hG ^ 2)
    (h4 : ∑ j, μ j ^ 4 ≤ hG ^ 4 / (m : ℝ) ^ 3) :
    ywErrSim L t r μ ≤ ywChirpErrSim m hG L t r := by
  unfold ywErrSim ywChirpErrSim
  have he : 0 ≤ Real.exp 1 - 2 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have ht := ywg_tab_nonneg L t r
  have e1 : 4 * (Real.exp 1 - 2) * hG ^ 4 / (m : ℝ) ^ 3 = 4 * (Real.exp 1 - 2) * (hG ^ 4 / (m : ℝ) ^ 3) := by ring
  rw [e1]
  gcongr

private lemma ywg_err_rot_le (m r : ℕ) (h : ℝ) (S2 S4 : ℝ) (h2 : S2 ≤ h ^ 2) (h4 : S4 ≤ h ^ 4 / (m : ℝ) ^ 3) :
    1 / 2 * Real.sqrt (Real.exp (64 / 4 ^ r * S2 + 4 * S4) - 1) ≤ ywChirpErrRot m h r := by
  unfold ywChirpErrRot
  have e1 : 4 * h ^ 4 / (m : ℝ) ^ 3 = 4 * (h ^ 4 / (m : ℝ) ^ 3) := by ring
  rw [e1]
  gcongr

theorem yw_gw_to_bool (m b B t r : ℕ) (hm : 1 ≤ m) (hb : b ≤ B) (ht : t ≤ B) {L ρ₀ h : ℝ} (hL : 1 ≤ L)
    (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1) (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (A : RCirc) (hA : A.N = (b + 1) * (2 * m ^ 3)) :
    ∃ Bc : RCirc, Bc.N = 2 * m ^ 3 ∧
      Bc.C.size ≤ A.C.size + 2 * m ^ 3 * simCost t r + m ^ 3 * rotCost r ∧
      boolNull (m := m) Bc = dNull m b A ∧
      dAltBox m b (ρ₀ * h / (Real.sqrt 2 * L)) A - ywChirpErrSim m (ρ₀ * h / (Real.sqrt 2 * L)) L t r -
          ywChirpErrRot m h r ≤ boolAlt m h Bc := by
  classical
  have hL0 : 0 < L := by linarith
  have hn : (0 : ℝ) < Real.sqrt ((m : ℝ) ^ 3) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  obtain ⟨hG, hGdef⟩ : ∃ hG : ℝ, hG = ρ₀ * h / (Real.sqrt 2 * L) := ⟨_, rfl⟩
  rw [← hGdef]
  have hFc : Continuous (dAcc m b hG A) := yw_dAcc_continuous m b hG A
  have hFb : ∀ θ, |dAcc m b hG A θ| ≤ 1 := by
    intro θ
    have := norm_integral_le_of_norm_le_const (μ := gShift (chirpMeanR m hG θ))
      (f := fun y => accR A (dBits (digitVec b y))) (C := 1)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (yw_accR_mem A _).1]; exact (yw_accR_mem A _).2)
    unfold dAcc
    simpa [Measure.real] using this
  obtain ⟨δ, -, hle⟩ := yw_box_exists m hm (dAcc m b hG A) hFc.measurable ⟨1, hFb⟩
  have hle' : dAltBox m b hG A ≤ (∑ θ : Label m, dAcc m b hG A (labelR θ + δ)) /
      (Fintype.card (Label m) : ℝ) := hle
  obtain ⟨Bc, hBc⟩ : ∃ Bc : RCirc, Bc = (A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3)
      (2 * m ^ 3 * (B + r))).pre (rotCirc m δ ρ₀ r) (2 * m ^ 3) (m ^ 3 * (3 * r + 2)) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : RCirc, A1 = A.pre (simCirc m b B t r (tabTau L t r)) (2 * m ^ 3)
      (2 * m ^ 3 * (B + r)) := ⟨_, rfl⟩
  rw [← hA1] at hBc
  have hA1N : A1.N = 2 * m ^ 3 := by rw [hA1]; rfl
  have hacc : ∀ x, accR Bc (bBits x) = rotAvg m δ ρ₀ r (fun v => accR A1 (bBits v)) x := by
    intro x
    rw [hBc]
    exact yw_rot_acc m δ ρ₀ r hm A1 hA1N x
  have hacc1 : ∀ v, accR A1 (bBits v) = simAvg m b B t r (tabTau L t r) (fun d => accR A (dBits d)) v := by
    intro v
    rw [hA1]
    exact yw_sim_acc m b B t r (tabTau L t r) ht hb hm A hA v
  have e1 : (fun x => accR Bc (bBits x)) = rotAvg m δ ρ₀ r (fun v => accR A1 (bBits v)) := funext hacc
  have e2 : (fun v => accR A1 (bBits v)) = simAvg m b B t r (tabTau L t r) (fun d => accR A (dBits d)) :=
    funext hacc1
  refine ⟨Bc, by rw [hBc]; rfl, ?_, ?_, ?_⟩
  · rw [hBc, (yw_pre_size A1 _ _ _).1, hA1, (yw_pre_size A _ _ _).1]
    have h1 := yw_simCirc_size m b B t r (tabTau L t r)
    have h2 := yw_rotCirc_size m δ ρ₀ r
    linarith
  · unfold boolNull dNull
    rw [e1, yw_rot_null, e2, yw_sim_null m b B t r hb ht hL0 (fun d => accR A (dBits d))]
  · -- alternative
    have hcard : (0 : ℝ) < (Fintype.card (Label m) : ℝ) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have : (Fintype.card (Label m) : ℝ) = (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ 3) := by
        simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      rw [this]; positivity
    have hθ : ∀ θ : Label m, dAcc m b hG A (labelR θ + δ) - ywChirpErrSim m hG L t r -
        ywChirpErrRot m h r ≤ expect (prodLaw (chirpMean m h θ)) (fun x => accR Bc (bBits x)) := by
      intro θ
      rw [e1]
      have hg01 : ∀ v : CIdx m → Bool, 0 ≤ accR A1 (bBits v) ∧ accR A1 (bBits v) ≤ 1 := fun v => yw_accR_mem A1 _
      have ha : ∀ j, |chirpMean m h θ j| ≤ 1 / 2 := fun j => yo_chirp_abs_le_half m h0 hh θ j
      have h1 := yw_rot_tv m δ hρ0 hρ1 r (chirpMean m h θ) ha (fun v : CIdx m → Bool => accR A1 (bBits v)) hg01
      set μ := chirpMeanR m hG (labelR θ + δ) with hμdef
      have hmean : rotMeanIdeal m δ ρ₀ (chirpMean m h θ) = fun j => L * μ j := by
        rw [yo_main_grid_eq, yw_rotMean_chirp]
        funext j
        have hs : hG = ρ₀ * h / Real.sqrt 2 / L := by rw [hGdef, div_div]
        rw [hμdef, hs, yw_chirpR_scale m hL0.ne']
      rw [hmean] at h1
      have hμ : ∀ j, |L * μ j| ≤ 1 / 2 := by
        intro j
        have hj : L * μ j = chirpMeanR m (ρ₀ * h / Real.sqrt 2) (labelR θ + δ) j := by
          have hs : hG = ρ₀ * h / Real.sqrt 2 / L := by rw [hGdef, div_div]
          rw [hμdef, hs, yw_chirpR_scale m hL0.ne']
        rw [hj]
        refine (yw_chirpR_abs m _ _ j).trans ?_
        have hs2 : 0 < Real.sqrt 2 := by positivity
        have hnn : 0 ≤ ρ₀ * h / Real.sqrt 2 := by positivity
        rw [abs_of_nonneg hnn, div_le_iff₀ hn]
        have : ρ₀ * h / Real.sqrt 2 ≤ h := by
          rw [div_le_iff₀ hs2]
          have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          nlinarith [mul_nonneg hρ0 h0, mul_nonneg (sub_nonneg.2 hρ1) h0]
        linarith
      have h2 := yw_sim_tv m b B t r hb ht hL μ hμ (fun d => accR A (dBits d)) (fun d => yw_accR_mem A _)
      have hsq : ∑ j, μ j ^ 2 ≤ hG ^ 2 := yw_chirpR_sum_sq m hG _
      have hfour : ∑ j, μ j ^ 4 ≤ hG ^ 4 / (m : ℝ) ^ 3 := yw_chirpR_sum_four m hG _
      have hes := ywg_err_sim_le m t r L hG μ hsq hfour
      have her := ywg_err_rot_le m r h (∑ j, chirpMean m h θ j ^ 2)
        (∑ l : Fin (m ^ 3), (chirpMean m h θ (l, 0) ^ 2 + chirpMean m h θ (l, 1) ^ 2) ^ 2)
        (yo_chirp_sum_sq m h θ)
        (by
          have := yw_chirpR_pairs m h (labelR θ)
          simpa only [yo_main_grid_eq] using this)
      have h2' := h2.trans hes
      have h3 : expect (prodLaw fun j => L * μ j) (fun v : CIdx m → Bool => accR A1 (bBits v)) =
          expect (prodLaw fun j => L * μ j)
            (simAvg m b B t r (tabTau L t r) fun d => accR A (dBits d)) := by rw [e2]
      rw [abs_le] at h1 h2'
      have hd : (∫ y, accR A (dBits (digitVec b y)) ∂gShift μ) = dAcc m b hG A (labelR θ + δ) := rfl
      have h1' := h1.1
      have h2'' := h2'.1
      linarith
    have hsum : ∑ θ : Label m, (dAcc m b hG A (labelR θ + δ) - ywChirpErrSim m hG L t r -
        ywChirpErrRot m h r) ≤ ∑ θ : Label m,
          expect (prodLaw (chirpMean m h θ)) (fun x => accR Bc (bBits x)) :=
      Finset.sum_le_sum fun θ _ => hθ θ
    have hsum2 : ∑ θ : Label m, (dAcc m b hG A (labelR θ + δ) - ywChirpErrSim m hG L t r -
        ywChirpErrRot m h r) = ∑ θ : Label m, dAcc m b hG A (labelR θ + δ) -
          (Fintype.card (Label m) : ℝ) * (ywChirpErrSim m hG L t r + ywChirpErrRot m h r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have hle2 := (le_div_iff₀ hcard).1 hle'
    unfold boolAlt mixExpect
    rw [le_div_iff₀ hcard]
    linarith

end GwPaper.Yw
