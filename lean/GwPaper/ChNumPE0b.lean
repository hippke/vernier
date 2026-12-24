-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChNumCov
import GwPaper.NvMain

/-!
# Ch: numeric leaf, tail cells `120 ≤ k < 160` of direction 0  [kernel]

`Σ_{k=120}^{159} chPeCell ȳ t s k ≤ 508 / 10 ^ 8` with `ȳ = 11.43372`, `t = chCaq 0 0`, `s = chSp 0`
(value 5.075e-6; U7's arb cell sums agree after the reflection `q ↦ -q`).

## Proof plan
Interval evaluation of 40 cells, each `(Φ̄(q₀) - Φ̄(q₁)) · min 1 (chEmg(cmin, s, ȳ/2))` with `q₀ = -8 + k/10`.
Enclosures of `t` and `s` from `ch_num_enclose` (`s = √(chCa - t²)`, `Real.sqrt_le_sqrt`, `Real.le_sqrt`); `cmin` is a
`min` of two quadratic expressions in `t` (monotone in `t` on each cell: linear). `chEmg` needs upper bounds of
`Φ̄(c/s)`, `exp(-μc + μ²s²/2)`, and `1 - Φ̄(c/s - μs)` (`Φ̄` is antitone: `chPhibar` is a measure of `Ioi`; use the
lower end of the argument interval); the cell probabilities need lower bounds of `Φ̄(q₁)` and upper bounds of `Φ̄(q₀)`.
Gaussian tail and exp enclosures: Nv toolkit (`NvGaussTail`, `NvGaussCdf`, `NvExpIv`; `Nv.Phi` relates to `chPhibar` by
`chPhibar z = 1 - Nv.Phi z`), `decide +kernel` on the integer interval arithmetic with the soundness lemma (GwQ5/Sound
pattern). If one compile exceeds the 6 GB cap, split the cell range into private lemmas proved in separate helper files
named `ChNumPE0b_1`, `ChNumPE0b_2` (and report it).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

lemma pe_phibar_eq (z : ℝ) : chPhibar z = 1 - Nv.Phi z := by
  unfold chPhibar
  rw [Nv.Phi_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic]
  simp

lemma pe_phi_nonneg (z : ℝ) : 0 ≤ Nv.Phi z := by
  unfold Nv.Phi; exact cdf_nonneg _ _

lemma pe_phi_le_one (z : ℝ) : Nv.Phi z ≤ 1 := by
  unfold Nv.Phi; exact cdf_le_one _ _

lemma pe_phibar_nonneg (z : ℝ) : 0 ≤ chPhibar z := by
  rw [pe_phibar_eq]; linarith [pe_phi_le_one z]

lemma pe_phibar_le_one (z : ℝ) : chPhibar z ≤ 1 := by
  rw [pe_phibar_eq]; linarith [pe_phi_nonneg z]

lemma pe_diff {z w : ℝ} (h : z ≤ w) :
    chPhibar z - chPhibar w = ∫ x in z..w, gaussianPDFReal 0 1 x := by
  rw [pe_phibar_eq, pe_phibar_eq]
  have := Nv.Phi_sub h
  linarith

lemma pe_phibar_anti {a b : ℝ} (h : a ≤ b) : chPhibar b ≤ chPhibar a := by
  have h0 : 0 ≤ ∫ x in a..b, gaussianPDFReal 0 1 x :=
    intervalIntegral.integral_nonneg h (fun x _ => gaussianPDFReal_nonneg _ _ _)
  linarith [pe_diff h]

lemma pe_phibar_neg (z : ℝ) : chPhibar (-z) = 1 - chPhibar z := by
  rw [pe_phibar_eq, pe_phibar_eq, Nv.Phi_neg]

lemma pe_mills {W : ℝ} (hW : 0 < W) :
    chPhibar W ≤ Real.exp (-(W ^ 2 / 2)) / W / Real.sqrt (2 * π) := by
  rw [pe_phibar_eq]
  have := Nv.one_sub_Phi_le_mills hW
  rw [Nv.gaussPdf_eq] at this
  calc 1 - Nv.Phi W ≤ _ := this
    _ = _ := by rw [div_right_comm]

lemma pe_exp_int (κ a δ : ℝ) (hκ : κ ≠ 0) :
    ∫ x in a..a + δ, Real.exp (-κ * (x - a)) = (1 - Real.exp (-κ * δ)) / κ := by
  have hd : ∀ x ∈ Set.uIcc a (a + δ), HasDerivAt (fun x => -Real.exp (-κ * (x - a)) / κ)
      (Real.exp (-κ * (x - a))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -κ * (x - a)) (-κ) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-κ)
    have h2 := (h1.exp).neg.div_const κ
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp
  field_simp
  ring

def pe_exu (b δ : ℝ) : ℝ := Real.exp (-(b ^ 2 / 2)) * (1 - Real.exp (-(b * δ))) / b
def pe_exl (b δ : ℝ) : ℝ :=
  Real.exp (-(b ^ 2 / 2)) * (1 - Real.exp (-((b + δ / 2) * δ))) / (b + δ / 2)

lemma pe_cell_up {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    chPhibar a - chPhibar (a + δ) ≤ pe_exu a δ / Real.sqrt (2 * π) := by
  rw [pe_diff (show a ≤ a + δ by linarith)]
  have hs : 0 < Real.sqrt (2 * π) := by positivity
  have hint : ∫ x in a..a + δ, Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-a * (x - a))
      = Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * ((1 - Real.exp (-a * δ)) / a) := by
    rw [intervalIntegral.integral_const_mul, pe_exp_int a a δ ha.ne']
  calc ∫ x in a..a + δ, gaussianPDFReal 0 1 x
      ≤ ∫ x in a..a + δ, Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-a * (x - a)) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact (integrable_gaussianPDFReal 0 1).intervalIntegrable
        · apply Continuous.intervalIntegrable; fun_prop
        · intro x hx
          rw [Nv.gaussPdf_eq]
          have : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(a ^ 2 / 2)) * Real.exp (-a * (x - a)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - a)])
          calc Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π)
              ≤ (Real.exp (-(a ^ 2 / 2)) * Real.exp (-a * (x - a))) / Real.sqrt (2 * π) := by gcongr
            _ = _ := by ring
    _ = pe_exu a δ / Real.sqrt (2 * π) := by
        rw [hint]; unfold pe_exu; ring_nf

lemma pe_cell_lo {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    pe_exl a δ / Real.sqrt (2 * π) ≤ chPhibar a - chPhibar (a + δ) := by
  rw [pe_diff (show a ≤ a + δ by linarith)]
  have hs : 0 < Real.sqrt (2 * π) := by positivity
  have hk : 0 < a + δ / 2 := by linarith
  have hint : ∫ x in a..a + δ, Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-(a + δ / 2) * (x - a))
      = Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * ((1 - Real.exp (-(a + δ / 2) * δ)) / (a + δ / 2)) := by
    rw [intervalIntegral.integral_const_mul, pe_exp_int (a + δ / 2) a δ hk.ne']
  calc pe_exl a δ / Real.sqrt (2 * π)
      = ∫ x in a..a + δ, Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-(a + δ / 2) * (x - a)) := by
        rw [hint]; unfold pe_exl; ring_nf
    _ ≤ ∫ x in a..a + δ, gaussianPDFReal 0 1 x := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact (integrable_gaussianPDFReal 0 1).intervalIntegrable
        · intro x hx
          rw [Nv.gaussPdf_eq]
          have : Real.exp (-(a ^ 2 / 2)) * Real.exp (-(a + δ / 2) * (x - a)) ≤ Real.exp (-(x ^ 2 / 2)) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
          calc Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-(a + δ / 2) * (x - a))
              = (Real.exp (-(a ^ 2 / 2)) * Real.exp (-(a + δ / 2) * (x - a))) / Real.sqrt (2 * π) := by ring
            _ ≤ _ := by gcongr

def pe_runU (a : ℝ) (D N : ℕ) : ℝ := ∑ j ∈ Finset.range N, pe_exu (a + (j : ℝ) / D) (1 / D)
def pe_runL (a : ℝ) (D N : ℕ) : ℝ := ∑ j ∈ Finset.range N, pe_exl (a + (j : ℝ) / D) (1 / D)

lemma pe_run_up {a : ℝ} (ha : 0 < a) {D : ℕ} (hD : 0 < D) (N : ℕ) :
    chPhibar a - chPhibar (a + (N : ℝ) / D) ≤ pe_runU a D N / Real.sqrt (2 * π) := by
  induction N with
  | zero => simp [pe_runU]
  | succ n ih =>
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hb : 0 < a + (n : ℝ) / D := by positivity
    have hc := pe_cell_up hb (show (0 : ℝ) < 1 / D by positivity)
    have e : a + ((n + 1 : ℕ) : ℝ) / D = a + (n : ℝ) / D + 1 / D := by push_cast; ring
    rw [e, pe_runU, Finset.sum_range_succ, add_div]
    rw [pe_runU] at ih
    linarith

lemma pe_run_lo {a : ℝ} (ha : 0 ≤ a) {D : ℕ} (hD : 0 < D) (N : ℕ) :
    pe_runL a D N / Real.sqrt (2 * π) ≤ chPhibar a - chPhibar (a + (N : ℝ) / D) := by
  induction N with
  | zero => simp [pe_runL]
  | succ n ih =>
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hb : 0 ≤ a + (n : ℝ) / D := by positivity
    have hc := pe_cell_lo hb (show (0 : ℝ) < 1 / D by positivity)
    have e : a + ((n + 1 : ℕ) : ℝ) / D = a + (n : ℝ) / D + 1 / D := by push_cast; ring
    rw [e, pe_runL, Finset.sum_range_succ, add_div]
    rw [pe_runL] at ih
    linarith

def pe_segU : ℝ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | a, r :: l => pe_runU a r.1 r.2 + pe_segU (a + (r.2 : ℝ) / r.1) l
def pe_segL : ℝ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | a, r :: l => pe_runL a r.1 r.2 + pe_segL (a + (r.2 : ℝ) / r.1) l
def pe_segEnd : ℝ → List (ℕ × ℕ) → ℝ
  | a, [] => a
  | a, r :: l => pe_segEnd (a + (r.2 : ℝ) / r.1) l

lemma pe_segEnd_ge (l : List (ℕ × ℕ)) : ∀ a : ℝ, a ≤ pe_segEnd a l := by
  induction l with
  | nil => intro a; simp [pe_segEnd]
  | cons r l ih =>
    intro a
    simp only [pe_segEnd]
    have : (0 : ℝ) ≤ (r.2 : ℝ) / r.1 := by positivity
    linarith [ih (a + (r.2 : ℝ) / r.1)]

lemma pe_seg_up (l : List (ℕ × ℕ)) : ∀ {a : ℝ}, 0 < a → (∀ r ∈ l, 0 < r.1) →
    chPhibar a - chPhibar (pe_segEnd a l) ≤ pe_segU a l / Real.sqrt (2 * π) := by
  induction l with
  | nil => intro a _ _; simp [pe_segEnd, pe_segU]
  | cons r l ih =>
    intro a ha hl
    have hr : 0 < r.1 := hl r (List.mem_cons_self ..)
    have h1 := pe_run_up ha hr r.2
    have hpos : 0 < a + (r.2 : ℝ) / r.1 := by positivity
    have h2 := ih hpos (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [pe_segEnd, pe_segU, add_div]
    linarith

lemma pe_seg_lo (l : List (ℕ × ℕ)) : ∀ {a : ℝ}, 0 ≤ a → (∀ r ∈ l, 0 < r.1) →
    pe_segL a l / Real.sqrt (2 * π) ≤ chPhibar a - chPhibar (pe_segEnd a l) := by
  induction l with
  | nil => intro a _ _; simp [pe_segEnd, pe_segL]
  | cons r l ih =>
    intro a ha hl
    have hr : 0 < r.1 := hl r (List.mem_cons_self ..)
    have h1 := pe_run_lo ha hr r.2
    have hpos : 0 ≤ a + (r.2 : ℝ) / r.1 := by positivity
    have h2 := ih hpos (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [pe_segEnd, pe_segL, add_div]
    linarith

lemma pe_phibar_up (l : List (ℕ × ℕ)) {a : ℝ} (ha : 0 < a) (hl : ∀ r ∈ l, 0 < r.1) :
    chPhibar a ≤ (pe_segU a l + Real.exp (-(pe_segEnd a l ^ 2 / 2)) / pe_segEnd a l) /
      Real.sqrt (2 * π) := by
  have h1 := pe_seg_up l ha hl
  have hW : 0 < pe_segEnd a l := lt_of_lt_of_le ha (pe_segEnd_ge l a)
  have h2 := pe_mills hW
  rw [add_div, div_right_comm (Real.exp _) _ _]
  rw [div_right_comm] at h2
  linarith

lemma pe_phibar_lo (l : List (ℕ × ℕ)) {a : ℝ} (ha : 0 ≤ a) (hl : ∀ r ∈ l, 0 < r.1) :
    pe_segL a l / Real.sqrt (2 * π) ≤ chPhibar a := by
  have h1 := pe_seg_lo l ha hl
  have h2 := pe_phibar_nonneg (pe_segEnd a l)
  linarith


/-! ## EMG bound for a box of parameters -/

lemma pe_emg_nonneg (c s μ : ℝ) : 0 ≤ chEmg c s μ := by
  unfold chEmg
  have h1 := pe_phibar_nonneg (c / s)
  have h2 := pe_phibar_le_one (c / s - μ * s)
  exact add_nonneg h1 (mul_nonneg (Real.exp_nonneg _) (by linarith))

lemma pe_emg_le {c s μ : ℝ} (cl ch slo shi wl ub wh xE P1 E Q : ℝ) (hμ : 0 ≤ μ)
    (hcl : cl ≤ c) (hch : c ≤ ch) (hsl : slo ≤ s) (hsh : s ≤ shi) (hs0 : 0 < slo)
    (hwl1 : wl * shi ≤ cl) (hwl2 : wl * slo ≤ cl) (hub1 : ch ≤ ub * shi) (hub2 : ch ≤ ub * slo)
    (hwh : ub - μ * slo ≤ wh) (hxE : -μ * cl + μ ^ 2 * shi ^ 2 / 2 ≤ xE)
    (hP1 : chPhibar wl ≤ P1) (hE : Real.exp xE ≤ E) (hQ : chPhibar (-wh) ≤ Q) :
    chEmg c s μ ≤ P1 + E * Q := by
  have hs : 0 < s := lt_of_lt_of_le hs0 hsl
  have hwl : wl ≤ c / s := by
    rw [le_div_iff₀ hs]
    have : wl * s ≤ cl := by
      rcases le_total 0 wl with h | h
      · exact le_trans (mul_le_mul_of_nonneg_left hsh h) hwl1
      · exact le_trans (mul_le_mul_of_nonpos_left hsl h) hwl2
    linarith
  have hub : c / s ≤ ub := by
    rw [div_le_iff₀ hs]
    have : ch ≤ ub * s := by
      rcases le_total 0 ub with h | h
      · exact le_trans hub2 (mul_le_mul_of_nonneg_left hsl h)
      · exact le_trans hub1 (mul_le_mul_of_nonpos_left hsh h)
    linarith
  have h1 : chPhibar (c / s) ≤ P1 := le_trans (pe_phibar_anti hwl) hP1
  have hz : c / s - μ * s ≤ wh := by
    have : μ * slo ≤ μ * s := mul_le_mul_of_nonneg_left hsl hμ
    linarith
  have h3 : 1 - chPhibar (c / s - μ * s) ≤ Q := by
    rw [← pe_phibar_neg]
    exact le_trans (pe_phibar_anti (by linarith)) hQ
  have h2 : Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) ≤ E := by
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    have h4 : s ^ 2 ≤ shi ^ 2 := pow_le_pow_left₀ hs.le hsh 2
    have h5 : μ * cl ≤ μ * c := mul_le_mul_of_nonneg_left hcl hμ
    have h6 : μ ^ 2 * s ^ 2 ≤ μ ^ 2 * shi ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hE0 : 0 ≤ E := le_trans (Real.exp_nonneg _) h2
  have h7 : 0 ≤ 1 - chPhibar (c / s - μ * s) := by linarith [pe_phibar_le_one (c / s - μ * s)]
  unfold chEmg
  have := mul_le_mul h2 h3 h7 hE0
  linarith

theorem pe_cell_le {t s : ℝ} (k : ℕ) (tlo thi slo shi cl ch wl ub wh xE D P1 E Q : ℝ)
    (hq : 0 ≤ -8 + (k : ℝ) / 10)
    (htl : tlo ≤ t) (hth : t ≤ thi) (ht0 : 0 ≤ tlo)
    (hsl : slo ≤ s) (hsh : s ≤ shi) (hs0 : 0 < slo)
    (hcl : cl ≤ chYb - thi * (-8 + (k : ℝ) / 10 + 1 / 10) - (-8 + (k : ℝ) / 10 + 1 / 10) ^ 2 / chYb)
    (hch : chYb - tlo * (-8 + (k : ℝ) / 10 + 1 / 10) - (-8 + (k : ℝ) / 10 + 1 / 10) ^ 2 / chYb ≤ ch)
    (hwl1 : wl * shi ≤ cl) (hwl2 : wl * slo ≤ cl)
    (hub1 : ch ≤ ub * shi) (hub2 : ch ≤ ub * slo)
    (hwh : ub - chYb / 2 * slo ≤ wh)
    (hxE : -(chYb / 2) * cl + (chYb / 2) ^ 2 * shi ^ 2 / 2 ≤ xE)
    (hD : chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) ≤ D)
    (hP1 : chPhibar wl ≤ P1) (hE : Real.exp xE ≤ E) (hQ : chPhibar (-wh) ≤ Q) :
    chPeCell chYb t s k ≤ D * min 1 (P1 + E * Q) := by
  have hyb : (0 : ℝ) < chYb := by unfold chYb; norm_num
  simp only [chPeCell]
  generalize hq0 : -8 + (k : ℝ) / 10 = q0 at *
  have hq1 : 0 ≤ q0 + 1 / 10 := by linarith
  have ht : 0 ≤ t := le_trans ht0 htl
  have hmin : min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb)
      = chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb := by
    apply min_eq_right
    have h1 : t * q0 ≤ t * (q0 + 1 / 10) := mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : q0 ^ 2 / chYb ≤ (q0 + 1 / 10) ^ 2 / chYb := by
      apply div_le_div_of_nonneg_right _ hyb.le
      exact pow_le_pow_left₀ hq (by linarith) 2
    linarith
  rw [hmin]
  have hc1 : cl ≤ chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb := by
    have : t * (q0 + 1 / 10) ≤ thi * (q0 + 1 / 10) := mul_le_mul_of_nonneg_right hth hq1
    linarith
  have hc2 : chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb ≤ ch := by
    have : tlo * (q0 + 1 / 10) ≤ t * (q0 + 1 / 10) := mul_le_mul_of_nonneg_right htl hq1
    linarith
  have hemg := pe_emg_le cl ch slo shi wl ub wh xE P1 E Q (by positivity : 0 ≤ chYb / 2) hc1 hc2
    hsl hsh hs0 hwl1 hwl2 hub1 hub2 hwh hxE hP1 hE hQ
  have hemg0 := pe_emg_nonneg (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb) s (chYb / 2)
  have hd0 : 0 ≤ chPhibar q0 - chPhibar (q0 + 1 / 10) := by
    linarith [pe_phibar_anti (show q0 ≤ q0 + 1 / 10 by linarith)]
  have hm : min 1 (chEmg (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb) s (chYb / 2))
      ≤ min 1 (P1 + E * Q) := min_le_min_left _ hemg
  have hm0 : 0 ≤ min 1 (chEmg (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb) s (chYb / 2)) :=
    le_min zero_le_one hemg0
  calc _ ≤ (chPhibar q0 - chPhibar (q0 + 1 / 10)) * min 1 (P1 + E * Q) :=
        mul_le_mul_of_nonneg_left hm hd0
    _ ≤ D * min 1 (P1 + E * Q) := mul_le_mul_of_nonneg_right hD (le_trans hm0 hm)

/-- every cell is at most its probability mass -/
lemma pe_cell_le_mass (yb t s : ℝ) (k : ℕ) :
    chPeCell yb t s k ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) := by
  simp only [chPeCell]
  have hd0 : 0 ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) := by
    linarith [pe_phibar_anti (show -8 + (k : ℝ) / 10 ≤ -8 + (k : ℝ) / 10 + 1 / 10 by linarith)]
  calc _ ≤ (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hd0
    _ = _ := mul_one _

lemma pe_tele (k0 m : ℕ) : ∑ k ∈ Finset.Ico k0 (k0 + m),
    (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) =
      chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + ((k0 + m : ℕ) : ℝ) / 10) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    have : (-8 + ((k0 + m + 1 : ℕ) : ℝ) / 10) = -8 + ((k0 + m : ℕ) : ℝ) / 10 + 1 / 10 := by
      push_cast; ring
    rw [this]; ring

/-- tail cells `k0 ≤ k < k1`: at most the telescoped mass -/
lemma pe_chunk_le_tail (yb t s : ℝ) (k0 k1 : ℕ) (h : k0 ≤ k1) :
    chPeChunk yb t s k0 k1 ≤ chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + (k1 : ℝ) / 10) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold chPeChunk
  rw [← pe_tele]
  exact Finset.sum_le_sum fun k _ => pe_cell_le_mass yb t s k


/-! ## Expression builders for the Gaussian tail bounds -/

section Expr
open GwPaper.Nv

def pe_exuE (b δ : NvExpr) : NvExpr :=
  .div (.mul (.exp (.neg (.div (.npow b 2) (.rat 2 1)))) (.sub (.rat 1 1) (.exp (.neg (.mul b δ))))) b

def pe_exlE (b δ : NvExpr) : NvExpr :=
  .div (.mul (.exp (.neg (.div (.npow b 2) (.rat 2 1))))
    (.sub (.rat 1 1) (.exp (.neg (.mul (.add b (.div δ (.rat 2 1))) δ))))) (.add b (.div δ (.rat 2 1)))

def pe_runUE (a : NvExpr) (D N : ℕ) : NvExpr :=
  sumE (fun j => pe_exuE (.add a (.rat (j : ℤ) D)) (.rat 1 D)) N
def pe_runLE (a : NvExpr) (D N : ℕ) : NvExpr :=
  sumE (fun j => pe_exlE (.add a (.rat (j : ℤ) D)) (.rat 1 D)) N

def pe_segUE : NvExpr → List (ℕ × ℕ) → NvExpr
  | _, [] => .rat 0 1
  | a, r :: l => .add (pe_runUE a r.1 r.2) (pe_segUE (.add a (.rat (r.2 : ℤ) r.1)) l)
def pe_segLE : NvExpr → List (ℕ × ℕ) → NvExpr
  | _, [] => .rat 0 1
  | a, r :: l => .add (pe_runLE a r.1 r.2) (pe_segLE (.add a (.rat (r.2 : ℤ) r.1)) l)
def pe_segEndE : NvExpr → List (ℕ × ℕ) → NvExpr
  | a, [] => a
  | a, r :: l => pe_segEndE (.add a (.rat (r.2 : ℤ) r.1)) l

def pe_sqrt2pi : NvExpr := .sqrt (.mul (.rat 2 1) .pi)

/-- upper bound expression of the normal tail at `a`: segments plus Mills tail -/
def pe_upE (a : NvExpr) (l : List (ℕ × ℕ)) : NvExpr :=
  .div (.add (pe_segUE a l) (.div (.exp (.neg (.div (.npow (pe_segEndE a l) 2) (.rat 2 1)))) (pe_segEndE a l)))
    pe_sqrt2pi
/-- lower bound expression of the normal tail at `a` -/
def pe_loE (a : NvExpr) (l : List (ℕ × ℕ)) : NvExpr := .div (pe_segLE a l) pe_sqrt2pi
/-- bound of the mass between `a` and the end of the segments -/
def pe_dnE (a : NvExpr) (l : List (ℕ × ℕ)) : NvExpr := .div (pe_segUE a l) pe_sqrt2pi

lemma pe_eval_exuE (b δ : NvExpr) : (pe_exuE b δ).eval = pe_exu b.eval δ.eval := by
  simp [pe_exuE, NvExpr.eval, pe_exu]
lemma pe_eval_exlE (b δ : NvExpr) : (pe_exlE b δ).eval = pe_exl b.eval δ.eval := by
  simp [pe_exlE, NvExpr.eval, pe_exl]

lemma pe_eval_runUE (a : NvExpr) (D N : ℕ) : (pe_runUE a D N).eval = pe_runU a.eval D N := by
  unfold pe_runUE pe_runU
  rw [eval_sumE]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pe_eval_exuE]
  simp [NvExpr.eval]
lemma pe_eval_runLE (a : NvExpr) (D N : ℕ) : (pe_runLE a D N).eval = pe_runL a.eval D N := by
  unfold pe_runLE pe_runL
  rw [eval_sumE]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pe_eval_exlE]
  simp [NvExpr.eval]

lemma pe_eval_segUE (l : List (ℕ × ℕ)) : ∀ a : NvExpr, (pe_segUE a l).eval = pe_segU a.eval l := by
  induction l with
  | nil => intro a; simp [pe_segUE, pe_segU, NvExpr.eval]
  | cons r l ih =>
    intro a
    simp only [pe_segUE, pe_segU, NvExpr.eval, pe_eval_runUE, ih]
    simp [NvExpr.eval]
lemma pe_eval_segLE (l : List (ℕ × ℕ)) : ∀ a : NvExpr, (pe_segLE a l).eval = pe_segL a.eval l := by
  induction l with
  | nil => intro a; simp [pe_segLE, pe_segL, NvExpr.eval]
  | cons r l ih =>
    intro a
    simp only [pe_segLE, pe_segL, NvExpr.eval, pe_eval_runLE, ih]
    simp [NvExpr.eval]
lemma pe_eval_segEndE (l : List (ℕ × ℕ)) : ∀ a : NvExpr, (pe_segEndE a l).eval = pe_segEnd a.eval l := by
  induction l with
  | nil => intro a; simp [pe_segEndE, pe_segEnd]
  | cons r l ih =>
    intro a
    simp only [pe_segEndE, pe_segEnd, ih]
    simp [NvExpr.eval]

lemma pe_eval_sqrt2pi : pe_sqrt2pi.eval = Real.sqrt (2 * π) := by
  simp [pe_sqrt2pi, NvExpr.eval]

lemma pe_eval_upE (a : NvExpr) (l : List (ℕ × ℕ)) :
    (pe_upE a l).eval = (pe_segU a.eval l + Real.exp (-(pe_segEnd a.eval l ^ 2 / 2)) / pe_segEnd a.eval l) /
      Real.sqrt (2 * π) := by
  simp [pe_upE, NvExpr.eval, pe_eval_segUE, pe_eval_segEndE, pe_eval_sqrt2pi]
lemma pe_eval_loE (a : NvExpr) (l : List (ℕ × ℕ)) :
    (pe_loE a l).eval = pe_segL a.eval l / Real.sqrt (2 * π) := by
  simp [pe_loE, NvExpr.eval, pe_eval_segLE, pe_eval_sqrt2pi]
lemma pe_eval_dnE (a : NvExpr) (l : List (ℕ × ℕ)) :
    (pe_dnE a l).eval = pe_segU a.eval l / Real.sqrt (2 * π) := by
  simp [pe_dnE, NvExpr.eval, pe_eval_segUE, pe_eval_sqrt2pi]

end Expr

/-! ## Checked bounds (kernel) -/

/-- upper bound of `Φ̄(w)`, `w = wn/wd > 0` -/
theorem pe_up_check (w B : ℝ) (wn : ℤ) (wd : ℕ) (hw : w = (wn : ℝ) / wd) (hwn : 0 < wn) (hwd : 0 < wd)
    (l : List (ℕ × ℕ)) (hl : ∀ r ∈ l, 0 < r.1) (p : ℕ) (n : ℤ) (d : ℕ) (hB : B = (n : ℝ) / d)
    (h : GwPaper.Nv.NvExpr.checkLe p (pe_upE (.rat wn wd) l) n d = true) : chPhibar w ≤ B := by
  rw [hB]
  have h1 := GwPaper.Nv.nv_le h
  rw [pe_eval_upE] at h1
  have hw0 : 0 < w := by rw [hw]; positivity
  have h2 := pe_phibar_up l (a := w) hw0 hl
  have e : (GwPaper.Nv.NvExpr.rat wn wd).eval = w := by simp [GwPaper.Nv.NvExpr.eval, hw]
  rw [e] at h1
  exact le_trans h2 h1

/-- lower bound of `Φ̄(w)`, `w = wn/wd ≥ 0` -/
theorem pe_lo_check (w B : ℝ) (wn : ℤ) (wd : ℕ) (hw : w = (wn : ℝ) / wd) (hwn : 0 ≤ wn) (hwd : 0 < wd)
    (l : List (ℕ × ℕ)) (hl : ∀ r ∈ l, 0 < r.1) (p : ℕ) (n : ℤ) (d : ℕ) (hB : B = (n : ℝ) / d)
    (h : GwPaper.Nv.NvExpr.checkGe p (pe_loE (.rat wn wd) l) n d = true) : B ≤ chPhibar w := by
  rw [hB]
  have h1 := GwPaper.Nv.nv_ge h
  rw [pe_eval_loE] at h1
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have h2 := pe_phibar_lo l (a := w) hw0 hl
  have e : (GwPaper.Nv.NvExpr.rat wn wd).eval = w := by simp [GwPaper.Nv.NvExpr.eval, hw]
  rw [e] at h1
  exact le_trans h1 h2

/-- mass of a cell `[q0, q1]`, `q1 = q0 + N/D`, single run -/
theorem pe_dn_check (q0 q1 B : ℝ) (wn : ℤ) (wd : ℕ) (hq0 : q0 = (wn : ℝ) / wd) (hwn : 0 < wn) (hwd : 0 < wd)
    (D N : ℕ) (hD : 0 < D) (hq1 : q1 = q0 + (N : ℝ) / D) (p : ℕ) (n : ℤ) (d : ℕ) (hB : B = (n : ℝ) / d)
    (h : GwPaper.Nv.NvExpr.checkLe p (pe_dnE (.rat wn wd) [(D, N)]) n d = true) :
    chPhibar q0 - chPhibar q1 ≤ B := by
  rw [hB]
  have h1 := GwPaper.Nv.nv_le h
  rw [pe_eval_dnE] at h1
  have hw0 : 0 < q0 := by rw [hq0]; positivity
  have h2 := pe_seg_up [(D, N)] hw0 (by simpa using hD)
  have e : (GwPaper.Nv.NvExpr.rat wn wd).eval = q0 := by simp [GwPaper.Nv.NvExpr.eval, hq0]
  rw [e] at h1
  have e2 : pe_segEnd q0 [(D, N)] = q1 := by simp [pe_segEnd, hq1]
  rw [e2] at h2
  exact le_trans h2 h1

theorem pe_exp_check (x B : ℝ) (xn : ℤ) (xd : ℕ) (hx : x = (xn : ℝ) / xd) (p : ℕ) (n : ℤ) (d : ℕ)
    (hB : B = (n : ℝ) / d) (h : GwPaper.Nv.NvExpr.checkLe p (.exp (.rat xn xd)) n d = true) : Real.exp x ≤ B := by
  rw [hB, hx]
  have h1 := GwPaper.Nv.nv_le h
  simpa [GwPaper.Nv.NvExpr.eval] using h1


theorem pe0b_t : (965407/500000:ℝ) ≤ chCaq 0 0 ∧ chCaq 0 0 ≤ (30169/15625:ℝ) := by
  obtain ⟨-, -, -, h, -, -⟩ := ch_num_enclose
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem pe0b_s : (15985157/12500000:ℝ) ≤ chSp 0 ∧ chSp 0 ≤ (127881637/100000000:ℝ) := by
  obtain ⟨h0, -, -, h, -, -⟩ := ch_num_enclose
  rw [abs_le] at h h0
  have ht := pe0b_t
  have e1 : chCaq 0 0 ^ 2 ≤ ((30169/15625:ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) ht.2 2
  have e2 : ((965407/500000:ℝ)) ^ 2 ≤ chCaq 0 0 ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1 2
  unfold chSp
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [h0.1, h0.2]
  · apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · nlinarith [h0.1, h0.2]

theorem pe0b_cell_120 : chPeCell chYb (chCaq 0 0) (chSp 0) 120 ≤ (162088273873099054500383/200000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((120:ℕ):ℝ) / 10) - chPhibar (-8 + ((120:ℕ):ℝ) / 10 + 1 / 10) ≤ (11013916741047159/1000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 40 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 11013916741047159 1000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (8004127/5000000:ℝ) ≤ (54715237242026273/1000000000000000000:ℝ) :=
    pe_up_check _ _ 16008254 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 45), (25, 6), (20, 9), (10, 2), (8, 1), (5, 1), (4, 1), (2, 1)] (by decide) 128 54715237242026273 1000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (3004133/200000:ℝ) ≤ (16686372435508559/5000000000:ℝ) :=
    pe_exp_check _ _ 3004133 200000 (by norm_num) 128 33372744871017118 10000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-57099557/10000000:ℝ))) ≤ (2826881084507041/500000000000000000000000:ℝ) :=
    pe_up_check _ _ 57099557 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 7), (10, 2), (8, 1), (5, 1), (2, 1)] (by decide) 128 56537621690140820 10000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 120 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (204716173/100000000:ℝ) (102358497/50000000:ℝ) (8004127/5000000:ℝ) (8004183/5000000:ℝ) (-57099557/10000000:ℝ) (3004133/200000:ℝ) (11013916741047159/1000000000000000000000:ℝ) (54715237242026273/1000000000000000000:ℝ) (16686372435508559/5000000000:ℝ) (2826881084507041/500000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_121 : chPeCell chYb (chCaq 0 0) (chSp 0) 121 ≤ (156038659854520058094109/200000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((121:ℕ):ℝ) / 10) - chPhibar (-8 + ((121:ℕ):ℝ) / 10 + 1 / 10) ≤ (73118785725934551/10000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 41 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 73118785725934551 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (2786151/2000000:ℝ) ≤ (81809494254188523/1000000000000000000:ℝ) :=
    pe_up_check _ _ 13930755 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 48), (25, 6), (20, 10), (10, 1), (8, 2), (5, 1), (4, 1), (2, 1)] (by decide) 128 81809494254188523 1000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (8269743/500000:ℝ) ≤ (3810197750902997/250000000:ℝ) :=
    pe_exp_check _ _ 8269743 500000 (by norm_num) 128 15240791003611988 1000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-2958853/500000:ℝ))) ≤ (8166464000526409/5000000000000000000000000:ℝ) :=
    pe_up_check _ _ 59177060 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 7), (10, 2), (8, 1), (4, 1), (2, 1)] (by decide) 128 16332928001052818 10000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 121 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (178148783/100000000:ℝ) (22268703/12500000:ℝ) (2786151/2000000:ℝ) (13930863/10000000:ℝ) (-2958853/500000:ℝ) (8269743/500000:ℝ) (73118785725934551/10000000000000000000000:ℝ) (81809494254188523/1000000000000000000:ℝ) (3810197750902997/250000000:ℝ) (8166464000526409/5000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_122 : chPeCell chYb (chCaq 0 0) (chSp 0) 122 ≤ (719755039926557570306967/1000000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((122:ℕ):ℝ) / 10) - chPhibar (-8 + ((122:ℕ):ℝ) / 10 + 1 / 10) ≤ (48059228423809463/10000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 42 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 48059228423809463 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (5919789/5000000:ℝ) ≤ (2364622884873013/20000000000000000:ℝ) :=
    pe_up_check _ _ 11839578 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 50), (25, 7), (20, 10), (10, 1), (8, 2), (5, 1), (4, 1), (2, 1)] (by decide) 128 11823114424365065 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (9034153/500000:ℝ) ≤ (7030166284096889/100000000:ℝ) :=
    pe_exp_check _ _ 9034153 500000 (by norm_num) 128 70301662840968890 1000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-61268241/10000000:ℝ))) ≤ (4485388155432693/10000000000000000000000000:ℝ) :=
    pe_up_check _ _ 61268241 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 6), (10, 2), (8, 1), (5, 1), (2, 1)] (by decide) 128 44853881554326930 100000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 122 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (18925809/12500000:ℝ) (151407333/100000000:ℝ) (5919789/5000000:ℝ) (5919841/5000000:ℝ) (-61268241/10000000:ℝ) (9034153/500000:ℝ) (48059228423809463/10000000000000000000000:ℝ) (2364622884873013/20000000000000000:ℝ) (7030166284096889/100000000:ℝ) (4485388155432693/10000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_123 : chPeCell chYb (chCaq 0 0) (chSp 0) 123 ≤ (636423724881724139411649/1000000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((123:ℕ):ℝ) / 10) - chPhibar (-8 + ((123:ℕ):ℝ) / 10 + 1 / 10) ≤ (6254826304907829/2000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 43 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 31274131524539145 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (9734723/10000000:ℝ) ≤ (16518307924073723/100000000000000000:ℝ) :=
    pe_up_check _ _ 9734723 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 53), (25, 7), (20, 10), (10, 2), (8, 2), (4, 1), (2, 1)] (by decide) 128 16518307924073723 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (19607127/1000000:ℝ) ≤ (32754205270419923/100000000:ℝ) :=
    pe_exp_check _ _ 19607127 1000000 (by norm_num) 128 32754205270419923 100000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-63373101/10000000:ℝ))) ≤ (5848923690138619/50000000000000000000000000:ℝ) :=
    pe_up_check _ _ 63373101 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 6), (10, 2), (8, 1), (4, 1), (2, 1)] (by decide) 128 11697847380277238 100000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 123 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (3112231/2500000:ℝ) (124490121/100000000:ℝ) (9734723/10000000:ℝ) (4867411/5000000:ℝ) (-63373101/10000000:ℝ) (19607127/1000000:ℝ) (6254826304907829/2000000000000000000000:ℝ) (16518307924073723/100000000000000000:ℝ) (32754205270419923/100000000:ℝ) (5848923690138619/50000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_124 : chPeCell chYb (chCaq 0 0) (chSp 0) 124 ≤ (539581832025443855914669/1000000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((124:ℕ):ℝ) / 10) - chPhibar (-8 + ((124:ℕ):ℝ) / 10 + 1 / 10) ≤ (10074520060270531/5000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 44 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 20149040120541062 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (761619/1000000:ℝ) ≤ (22317626825504107/100000000000000000:ℝ) :=
    pe_up_check _ _ 7616190 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 56), (25, 7), (20, 11), (10, 2), (8, 2), (4, 1), (2, 1)] (by decide) 128 22317626825504107 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (21155947/1000000:ℝ) ≤ (15413847073714529/10000000:ℝ) :=
    pe_exp_check _ _ 21155947 1000000 (by norm_num) 128 15413847073714529 10000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-65491639/10000000:ℝ))) ≤ (14473685682231409/500000000000000000000000000:ℝ) :=
    pe_up_check _ _ 65491639 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 6), (10, 2), (8, 1), (4, 1), (2, 1)] (by decide) 128 28947371364462818 1000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 124 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (97397087/100000000:ℝ) (24349497/25000000:ℝ) (761619/1000000:ℝ) (1904071/2500000:ℝ) (-65491639/10000000:ℝ) (21155947/1000000:ℝ) (10074520060270531/5000000000000000000000:ℝ) (22317626825504107/100000000000000000:ℝ) (15413847073714529/10000000:ℝ) (14473685682231409/500000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_125 : chPeCell chYb (chCaq 0 0) (chSp 0) 125 ≤ (54864370605890105411993/125000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((125:ℕ):ℝ) / 10) - chPhibar (-8 + ((125:ℕ):ℝ) / 10 + 1 / 10) ≤ (1285239612607641/1000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 45 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 12852396126076410 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (2741989/5000000:ℝ) ≤ (29175134807800303/100000000000000000:ℝ) :=
    pe_up_check _ _ 5483978 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 60), (25, 7), (20, 12), (10, 1), (8, 2), (5, 1), (4, 1), (2, 1)] (by decide) 128 29175134807800303 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (1419673/62500:ℝ) ≤ (73265312179727029/10000000:ℝ) :=
    pe_exp_check _ _ 1419673 62500 (by norm_num) 128 73265312179727029 10000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-4226491/625000:ℝ))) ≤ (67908040660107741/10000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 67623856 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 6), (10, 2), (8, 1), (4, 1), (2, 1)] (by decide) 128 67908040660107741 10000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 125 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (17532503/25000000:ℝ) (70130933/100000000:ℝ) (2741989/5000000:ℝ) (5484067/10000000:ℝ) (-4226491/625000:ℝ) (1419673/62500:ℝ) (1285239612607641/1000000000000000000000:ℝ) (29175134807800303/100000000000000000:ℝ) (73265312179727029/10000000:ℝ) (67908040660107741/10000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_126 : chPeCell chYb (chCaq 0 0) (chSp 0) 126 ≤ (34283878263561096529051/100000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((126:ℕ):ℝ) / 10) - chPhibar (-8 + ((126:ℕ):ℝ) / 10 + 1 / 10) ≤ (81166062746691693/100000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 46 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 81166062746691693 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (417261/1250000:ℝ) ≤ (36931549379127461/100000000000000000:ℝ) :=
    pe_up_check _ _ 3338088 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 64), (25, 8), (20, 12), (10, 1), (8, 2), (5, 1), (4, 1), (2, 1)] (by decide) 128 36931549379127461 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (6070897/250000:ℝ) ≤ (35174527604791189/1000000:ℝ) :=
    pe_exp_check _ _ 6070897 250000 (by norm_num) 128 35174527604791189 1000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-69769751/10000000:ℝ))) ≤ (7544705861047917/5000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 69769751 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 6), (10, 1), (8, 2), (2, 1)] (by decide) 128 15089411722095834 10000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 126 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (2668001/6250000:ℝ) (42688957/100000000:ℝ) (417261/1250000:ℝ) (834543/2500000:ℝ) (-69769751/10000000:ℝ) (6070897/250000:ℝ) (81166062746691693/100000000000000000000000:ℝ) (36931549379127461/100000000000000000:ℝ) (35174527604791189/1000000:ℝ) (7544705861047917/5000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_127 : chPeCell chYb (chCaq 0 0) (chSp 0) 127 ≤ (64358973837357336946907/250000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((127:ℕ):ℝ) / 10) - chPhibar (-8 + ((127:ℕ):ℝ) / 10 + 1 / 10) ≤ (50748766492952801/100000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 47 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 50748766492952801 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (1178519/10000000:ℝ) ≤ (22657959732517497/50000000000000000:ℝ) :=
    pe_up_check _ _ 1178519 10000000 (by norm_num) (by norm_num) (by norm_num) [(40, 68), (25, 8), (20, 13), (10, 1), (8, 2), (5, 1), (4, 1), (2, 1)] (by decide) 128 45315919465034994 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (25862409/1000000:ℝ) ≤ (17056955709865071/100000:ℝ) :=
    pe_exp_check _ _ 25862409 1000000 (by norm_num) 128 17056955709865071 100000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-17982331/2500000:ℝ))) ≤ (991457382829613/3125000000000000000000000000:ℝ) :=
    pe_up_check _ _ 71929324 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 2), (8, 1), (4, 1), (2, 1)] (by decide) 128 31726636250547616 100000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 127 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (15071099/100000000:ℝ) (753603/5000000:ℝ) (1178519/10000000:ℝ) (1178599/10000000:ℝ) (-17982331/2500000:ℝ) (25862409/1000000:ℝ) (50748766492952801/100000000000000000000000:ℝ) (22657959732517497/50000000000000000:ℝ) (17056955709865071/100000:ℝ) (991457382829613/3125000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_128 : chPeCell chYb (chCaq 0 0) (chSp 0) 128 ≤ (186340020894241840940523/1000000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((128:ℕ):ℝ) / 10) - chPhibar (-8 + ((128:ℕ):ℝ) / 10 + 1 / 10) ≤ (6283001020429397/20000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 48 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 31415005102146985 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (45953409091390561/100000000000000000:ℝ) ≤ chPhibar (994731/10000000:ℝ) :=
    pe_lo_check _ _ 994731 10000000 (by norm_num) (by norm_num) (by norm_num) [(8, 15), (5, 1), (4, 2), (2, 2)] (by decide) 128 45953409091390561 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-994731/10000000:ℝ) ≤ (54046590908609439/100000000000000000:ℝ) := by
    have := pe_phibar_neg (-((-994731/10000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (27451229/1000000:ℝ) ≤ (16708877543754037/20000:ℝ) :=
    pe_exp_check _ _ 27451229 1000000 (by norm_num) 128 83544387718770185 100000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-74102573/10000000:ℝ))) ≤ (63068505415952327/1000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 74102573 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 2), (8, 1), (2, 1)] (by decide) 128 63068505415952327 1000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 128 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-12720739/100000000:ℝ) (-6359879/50000000:ℝ) (-994731/10000000:ℝ) (-19893/200000:ℝ) (-74102573/10000000:ℝ) (27451229/1000000:ℝ) (6283001020429397/20000000000000000000000:ℝ) (54046590908609439/100000000000000000:ℝ) (16708877543754037/20000:ℝ) (63068505415952327/1000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_129 : chPeCell chYb (chCaq 0 0) (chSp 0) 129 ≤ (129851639413150586092287/1000000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((129:ℕ):ℝ) / 10) - chPhibar (-8 + ((129:ℕ):ℝ) / 10 + 1 / 10) ≤ (19253487593300143/100000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 49 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 19253487593300143 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (37450869756307517/100000000000000000:ℝ) ≤ chPhibar (3181663/10000000:ℝ) :=
    pe_lo_check _ _ 3181663 10000000 (by norm_num) (by norm_num) (by norm_num) [(8, 14), (5, 1), (4, 2), (2, 2)] (by decide) 128 37450869756307517 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-3181663/10000000:ℝ) ≤ (62549130243692483/100000000000000000:ℝ) := by
    have := pe_phibar_neg (-((-3181663/10000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (581001/20000:ℝ) ≤ (5166381010227973/1250:ℝ) :=
    pe_exp_check _ _ 581001 20000 (by norm_num) 128 41331048081823784 10000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-76289497/10000000:ℝ))) ≤ (1480136650454369/125000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 76289497 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 2), (8, 1), (2, 1)] (by decide) 128 11841093203634952 1000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 129 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-20343749/50000000:ℝ) (-40686497/100000000:ℝ) (-3181663/10000000:ℝ) (-1590787/5000000:ℝ) (-76289497/10000000:ℝ) (581001/20000:ℝ) (19253487593300143/100000000000000000000000:ℝ) (62549130243692483/100000000000000000:ℝ) (5166381010227973/1250:ℝ) (1480136650454369/125000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_130 : chPeCell chYb (chCaq 0 0) (chSp 0) 130 ≤ (1366462272211650167331/15625000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((130:ℕ):ℝ) / 10) - chPhibar (-8 + ((130:ℕ):ℝ) / 10 + 1 / 10) ≤ (1460334436513067/12500000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 50 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 11682675492104536 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (92110328302379/312500000000000:ℝ) ≤ chPhibar (5382273/10000000:ℝ) :=
    pe_lo_check _ _ 5382273 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 2), (8, 12), (5, 1), (4, 2), (2, 2)] (by decide) 128 29475305056761280 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-5382273/10000000:ℝ) ≤ (220389671697621/312500000000000:ℝ) := by
    have := pe_phibar_neg (-((-5382273/10000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (3065887/100000:ℝ) ≤ (20652758501048891/1000:ℝ) :=
    pe_exp_check _ _ 3065887 100000 (by norm_num) 128 20652758501048891 1000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-78490099/10000000:ℝ))) ≤ (4195858673125543/2000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 78490099 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 2), (8, 1), (2, 1)] (by decide) 128 20979293365627715 10000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 130 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-34414589/50000000:ℝ) (-68828157/100000000:ℝ) (-5382273/10000000:ℝ) (-168193/312500:ℝ) (-78490099/10000000:ℝ) (3065887/100000:ℝ) (1460334436513067/12500000000000000000000:ℝ) (220389671697621/312500000000000:ℝ) (20652758501048891/1000:ℝ) (4195858673125543/2000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_131 : chPeCell chYb (chCaq 0 0) (chSp 0) 131 ≤ (28534341287002309798631/500000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((131:ℕ):ℝ) / 10) - chPhibar (-8 + ((131:ℕ):ℝ) / 10 + 1 / 10) ≤ (8772954118798861/125000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 51 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 70183632950390888 1000000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (1396218366524373/6250000000000000:ℝ) ≤ chPhibar (3798281/5000000:ℝ) :=
    pe_lo_check _ _ 7596562 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 3), (8, 10), (5, 1), (4, 2), (2, 2)] (by decide) 128 22339493864389968 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-3798281/5000000:ℝ) ≤ (4853781633475627/6250000000000000:ℝ) := by
    have := pe_phibar_neg (-((-3798281/5000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (32277691/1000000:ℝ) ≤ (10423728575654473/100:ℝ) :=
    pe_exp_check _ _ 32277691 1000000 (by norm_num) 128 10423728575654473 100 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-4035219/500000:ℝ))) ≤ (17521904853286989/50000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 80704380 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 1), (8, 1), (5, 1), (2, 1)] (by decide) 128 35043809706573978 100000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 131 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-4857289/5000000:ℝ) (-97144739/100000000:ℝ) (-3798281/5000000:ℝ) (-7596457/10000000:ℝ) (-4035219/500000:ℝ) (32277691/1000000:ℝ) (8772954118798861/125000000000000000000000:ℝ) (4853781633475627/6250000000000000:ℝ) (10423728575654473/100:ℝ) (17521904853286989/50000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_132 : chPeCell chYb (chCaq 0 0) (chSp 0) 132 ≤ (3617506084302542833651/100000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((132:ℕ):ℝ) / 10) - chPhibar (-8 + ((132:ℕ):ℝ) / 10 + 1 / 10) ≤ (417436098048123/10000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 52 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 41743609804812300 1000000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (16269806728239661/100000000000000000:ℝ) ≤ chPhibar (9824529/10000000:ℝ) :=
    pe_lo_check _ _ 9824529 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 3), (8, 9), (5, 1), (4, 2), (2, 2)] (by decide) 128 16269806728239661 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-9824529/10000000:ℝ) ≤ (83730193271760339/100000000000000000:ℝ) := by
    have := pe_phibar_neg (-((-9824529/10000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (33906511/1000000:ℝ) ≤ (26569332058410087/50:ℝ) :=
    pe_exp_check _ _ 33906511 1000000 (by norm_num) 128 53138664116820174 100 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-82932339/10000000:ℝ))) ≤ (6892164041058117/125000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 82932339 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 1), (8, 1), (4, 1), (2, 1)] (by decide) 128 55137312328464936 1000000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 132 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-125637303/100000000:ℝ) (-62818121/50000000:ℝ) (-9824529/10000000:ℝ) (-307013/312500:ℝ) (-82932339/10000000:ℝ) (33906511/1000000:ℝ) (417436098048123/10000000000000000000000:ℝ) (83730193271760339/100000000000000000:ℝ) (26569332058410087/50:ℝ) (6892164041058117/125000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_133 : chPeCell chYb (chCaq 0 0) (chSp 0) 133 ≤ (11169175658618721729823/500000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((133:ℕ):ℝ) / 10) - chPhibar (-8 + ((133:ℕ):ℝ) / 10 + 1 / 10) ≤ (24581296382298291/1000000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 53 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 24581296382298291 1000000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (11358270704283061/100000000000000000:ℝ) ≤ chPhibar (6033087/5000000:ℝ) :=
    pe_lo_check _ _ 12066174 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 3), (8, 9), (5, 1), (4, 2), (2, 1)] (by decide) 128 11358270704283061 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-6033087/5000000:ℝ) ≤ (88641729295716939/100000000000000000:ℝ) := by
    have := pe_phibar_neg (-((-6033087/5000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (35545331/1000000:ℝ) ≤ (13680788200406861/5:ℝ) :=
    pe_exp_check _ _ 35545331 1000000 (by norm_num) 128 27361576400813722 10 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-10646747/1250000:ℝ))) ≤ (81635293362434339/10000000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 85173976 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 5), (10, 1), (8, 1), (4, 1), (2, 1)] (by decide) 128 81635293362434339 10000000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 133 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-154303747/100000000:ℝ) (-77151333/50000000:ℝ) (-6033087/5000000:ℝ) (-12066053/10000000:ℝ) (-10646747/1250000:ℝ) (35545331/1000000:ℝ) (24581296382298291/1000000000000000000000000:ℝ) (88641729295716939/100000000000000000:ℝ) (13680788200406861/5:ℝ) (81635293362434339/10000000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_134 : chPeCell chYb (chCaq 0 0) (chSp 0) 134 ≤ (1684373740048702505363/125000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((134:ℕ):ℝ) / 10) - chPhibar (-8 + ((134:ℕ):ℝ) / 10 + 1 / 10) ≤ (2866224353742027/200000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 54 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 14331121768710135 1000000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (18977704595494301/250000000000000000:ℝ) ≤ chPhibar (7160749/5000000:ℝ) :=
    pe_lo_check _ _ 14321498 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 4), (8, 7), (5, 1), (4, 2), (2, 1)] (by decide) 128 75910818381977204 1000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-7160749/5000000:ℝ) ≤ (231022295404505699/250000000000000000:ℝ) := by
    have := pe_phibar_neg (-((-7160749/5000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (4649269/125000:ℝ) ≤ (71151650911717413/5:ℝ) :=
    pe_exp_check _ _ 4649269 125000 (by norm_num) 128 142303301823434826 10 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-87429291/10000000:ℝ))) ≤ (1420510955067793/1250000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 87429291 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 4), (10, 2), (8, 1), (2, 1)] (by decide) 128 11364087640542344 10000000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 134 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-22893139/12500000:ℝ) (-183144011/100000000:ℝ) (-7160749/5000000:ℝ) (-1790171/1250000:ℝ) (-87429291/10000000:ℝ) (4649269/125000:ℝ) (2866224353742027/200000000000000000000000:ℝ) (231022295404505699/250000000000000000:ℝ) (71151650911717413/5:ℝ) (1420510955067793/1250000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe0b_cell_135 : chPeCell chYb (chCaq 0 0) (chSp 0) 135 ≤ (159257795846997382077/20000000000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((135:ℕ):ℝ) / 10) - chPhibar (-8 + ((135:ℕ):ℝ) / 10 + 1 / 10) ≤ (16544216501459083/2000000000000000000000000:ℝ) :=
    pe_dn_check _ _ _ 55 10 (by norm_num) (by norm_num) (by norm_num) 100 10 (by norm_num) (by norm_num) 128 82721082507295415 10000000000000000000000000 (by norm_num) (by decide +kernel)
  have hL : (1515231085334301/31250000000000000:ℝ) ≤ chPhibar (16590501/10000000:ℝ) :=
    pe_lo_check _ _ 16590501 10000000 (by norm_num) (by norm_num) (by norm_num) [(10, 4), (8, 7), (5, 1), (4, 1), (2, 2)] (by decide) 128 48487394730697632 1000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (-16590501/10000000:ℝ) ≤ (29734768914665699/31250000000000000:ℝ) := by
    have := pe_phibar_neg (-((-16590501/10000000:ℝ)))
    rw [neg_neg] at this
    norm_num at this hL ⊢; linarith
  have hE : Real.exp (9713243/250000:ℝ) ≤ (747534686911621873/10:ℝ) :=
    pe_exp_check _ _ 9713243 250000 (by norm_num) 128 747534686911621873 10 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-((-44849143/5000000:ℝ))) ≤ (594302441117403/4000000000000000000000000000000000:ℝ) :=
    pe_up_check _ _ 89698286 10000000 (by norm_num) (by norm_num) (by norm_num) [(20, 4), (10, 2), (8, 1), (2, 1)] (by decide) 128 14857561027935075 100000000000000000000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe_cell_le 135 (965407/500000:ℝ) (30169/15625:ℝ) (15985157/12500000:ℝ) (127881637/100000000:ℝ) (-212161399/100000000:ℝ) (-106080139/50000000:ℝ) (-16590501/10000000:ℝ) (-16590363/10000000:ℝ) (-44849143/5000000:ℝ) (9713243/250000:ℝ) (16544216501459083/2000000000000000000000000:ℝ) (29734768914665699/31250000000000000:ℝ) (747534686911621873/10:ℝ) (594302441117403/4000000000000000000000000000000000:ℝ)
    (by norm_num) pe0b_t.1 pe0b_t.2 (by norm_num) pe0b_s.1 pe0b_s.2 (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem ch_num_pe_0_120 :
    chPeChunk chYb (chCaq 0 0) (chSp 0) 120 160 ≤ 508 / 10 ^ 8 := by
  have hsplit : chPeChunk chYb (chCaq 0 0) (chSp 0) 120 160 =
      ∑ k ∈ Finset.Ico 120 136, chPeCell chYb (chCaq 0 0) (chSp 0) k +
        chPeChunk chYb (chCaq 0 0) (chSp 0) 136 160 := by
    unfold chPeChunk
    rw [Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)]
  have h2 := pe_chunk_le_tail chYb (chCaq 0 0) (chSp 0) 136 160 (by norm_num)
  have h3 : chPhibar (-8 + ((136:ℕ):ℝ) / 10) ≤ (5362184303371573/500000000000000000000000:ℝ) :=
    pe_up_check _ _ 56 10 (by norm_num) (by norm_num) (by norm_num) [(20, 7), (10, 2), (8, 1), (5, 1), (2, 1)] (by decide) 128 10724368606743146 1000000000000000000000000 (by norm_num) (by decide +kernel)
  have h4 := pe_phibar_nonneg (-8 + ((160:ℕ):ℝ) / 10)
  have h1 : ∑ k ∈ Finset.Ico 120 136, chPeCell chYb (chCaq 0 0) (chSp 0) k ≤ (5066250128479927303261993/1000000000000000000000000000000:ℝ) := by
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add]
    linarith [pe0b_cell_120, pe0b_cell_121, pe0b_cell_122, pe0b_cell_123, pe0b_cell_124, pe0b_cell_125, pe0b_cell_126, pe0b_cell_127, pe0b_cell_128, pe0b_cell_129, pe0b_cell_130, pe0b_cell_131, pe0b_cell_132, pe0b_cell_133, pe0b_cell_134, pe0b_cell_135]
  rw [hsplit]
  norm_num at h1 h2 h3 h4 ⊢
  linarith

end GwPaper.Cr
