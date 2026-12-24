-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChNumCov
import GwPaper.ChEMG
import GwPaper.NvMain

/-!
# Ch: numeric leaf, tail cells `40 ≤ k < 80` of direction 2  [kernel]

`Σ_{k=40}^{79} chPeCell ȳ t s k ≤ 489 / 10 ^ 8` with `ȳ = 11.43372`, `t = chCaq 2 2`, `s = chSp 2`
(value 4.885e-6; U7's arb cell sums agree after the reflection `q ↦ -q`).

## Proof plan
Interval evaluation of 40 cells, each `(Φ̄(q₀) - Φ̄(q₁)) · min 1 (chEmg(cmin, s, ȳ/2))` with `q₀ = -8 + k/10`.
Enclosures of `t` and `s` from `ch_num_enclose` (`s = √(chCa - t²)`, `Real.sqrt_le_sqrt`, `Real.le_sqrt`); `cmin` is a
`min` of two quadratic expressions in `t` (monotone in `t` on each cell: linear). `chEmg` needs upper bounds of
`Φ̄(c/s)`, `exp(-μc + μ²s²/2)`, and `1 - Φ̄(c/s - μs)` (`Φ̄` is antitone: `chPhibar` is a measure of `Ioi`; use the
lower end of the argument interval); the cell probabilities need lower bounds of `Φ̄(q₁)` and upper bounds of `Φ̄(q₀)`.
Gaussian tail and exp enclosures: Nv toolkit (`NvGaussTail`, `NvGaussCdf`, `NvExpIv`; `Nv.Phi` relates to `chPhibar` by
`chPhibar z = 1 - Nv.Phi z`), `decide +kernel` on the integer interval arithmetic with the soundness lemma (GwQ5/Sound
pattern). If one compile exceeds the 6 GB cap, split the cell range into private lemmas proved in separate helper files
named `ChNumPE2b_1`, `ChNumPE2b_2` (and report it).

## Implementation notes
Cells `40 ≤ k < 63` are bounded one by one (`pe2b_cell_k`): mass of the cell by a tangent-line Riemann bound
(`pe2b_dn_check`, after the reflection `Φ̄(q₀) - Φ̄(q₁) = Φ̄(-q₁) - Φ̄(-q₀)`), EMG at `c ≥ cl` (antitone, `ch_emg_anti`) by
`Φ̄(wl) + E·Φ̄(-wh)` with certified upper bounds. All cells have `q ≤ 0`, `t < 0`, so the minimum in `chPeCell` is the
left end and `cl` is computed from the lower end `tlo` of `t`. Cells `63 ≤ k < 80` are bounded together
(`pe2b_tail`: mass sum ≤ 1 times the EMG bound at `cl` of cell 63). Helper names carry the prefix `pe2b_`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

lemma pe2b_phibar_eq (z : ℝ) : chPhibar z = 1 - Nv.Phi z := by
  unfold chPhibar
  rw [Nv.Phi_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic]
  simp

lemma pe2b_phi_nonneg (z : ℝ) : 0 ≤ Nv.Phi z := by
  unfold Nv.Phi; exact cdf_nonneg _ _

lemma pe2b_phi_le_one (z : ℝ) : Nv.Phi z ≤ 1 := by
  unfold Nv.Phi; exact cdf_le_one _ _

lemma pe2b_phibar_nonneg (z : ℝ) : 0 ≤ chPhibar z := by
  rw [pe2b_phibar_eq]; linarith [pe2b_phi_le_one z]

lemma pe2b_phibar_le_one (z : ℝ) : chPhibar z ≤ 1 := by
  rw [pe2b_phibar_eq]; linarith [pe2b_phi_nonneg z]

lemma pe2b_diff {z w : ℝ} (h : z ≤ w) :
    chPhibar z - chPhibar w = ∫ x in z..w, gaussianPDFReal 0 1 x := by
  rw [pe2b_phibar_eq, pe2b_phibar_eq]
  have := Nv.Phi_sub h
  linarith

lemma pe2b_phibar_anti {a b : ℝ} (h : a ≤ b) : chPhibar b ≤ chPhibar a := by
  have h0 : 0 ≤ ∫ x in a..b, gaussianPDFReal 0 1 x :=
    intervalIntegral.integral_nonneg h (fun x _ => gaussianPDFReal_nonneg _ _ _)
  linarith [pe2b_diff h]

lemma pe2b_phibar_neg (z : ℝ) : chPhibar (-z) = 1 - chPhibar z := by
  rw [pe2b_phibar_eq, pe2b_phibar_eq, Nv.Phi_neg]

lemma pe2b_mills {W : ℝ} (hW : 0 < W) :
    chPhibar W ≤ Real.exp (-(W ^ 2 / 2)) / W / Real.sqrt (2 * π) := by
  rw [pe2b_phibar_eq]
  have := Nv.one_sub_Phi_le_mills hW
  rw [Nv.gaussPdf_eq] at this
  calc 1 - Nv.Phi W ≤ _ := this
    _ = _ := by rw [div_right_comm]

lemma pe2b_exp_int (κ a δ : ℝ) (hκ : κ ≠ 0) :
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

def pe2b_exu (b δ : ℝ) : ℝ := Real.exp (-(b ^ 2 / 2)) * (1 - Real.exp (-(b * δ))) / b

lemma pe2b_cell_up {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    chPhibar a - chPhibar (a + δ) ≤ pe2b_exu a δ / Real.sqrt (2 * π) := by
  rw [pe2b_diff (show a ≤ a + δ by linarith)]
  have hs : 0 < Real.sqrt (2 * π) := by positivity
  have hint : ∫ x in a..a + δ, Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * Real.exp (-a * (x - a))
      = Real.exp (-(a ^ 2 / 2)) / Real.sqrt (2 * π) * ((1 - Real.exp (-a * δ)) / a) := by
    rw [intervalIntegral.integral_const_mul, pe2b_exp_int a a δ ha.ne']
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
    _ = pe2b_exu a δ / Real.sqrt (2 * π) := by
        rw [hint]; unfold pe2b_exu; ring_nf

def pe2b_runU (a : ℝ) (D N : ℕ) : ℝ := ∑ j ∈ Finset.range N, pe2b_exu (a + (j : ℝ) / D) (1 / D)

lemma pe2b_run_up {a : ℝ} (ha : 0 < a) {D : ℕ} (hD : 0 < D) (N : ℕ) :
    chPhibar a - chPhibar (a + (N : ℝ) / D) ≤ pe2b_runU a D N / Real.sqrt (2 * π) := by
  induction N with
  | zero => simp [pe2b_runU]
  | succ n ih =>
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    have hb : 0 < a + (n : ℝ) / D := by positivity
    have hc := pe2b_cell_up hb (show (0 : ℝ) < 1 / D by positivity)
    have e : a + ((n + 1 : ℕ) : ℝ) / D = a + (n : ℝ) / D + 1 / D := by push_cast; ring
    rw [e, pe2b_runU, Finset.sum_range_succ, add_div]
    rw [pe2b_runU] at ih
    linarith

def pe2b_segU : ℝ → List (ℕ × ℕ) → ℝ
  | _, [] => 0
  | a, r :: l => pe2b_runU a r.1 r.2 + pe2b_segU (a + (r.2 : ℝ) / r.1) l

def pe2b_segEnd : ℝ → List (ℕ × ℕ) → ℝ
  | a, [] => a
  | a, r :: l => pe2b_segEnd (a + (r.2 : ℝ) / r.1) l

lemma pe2b_segEnd_ge (l : List (ℕ × ℕ)) : ∀ a : ℝ, a ≤ pe2b_segEnd a l := by
  induction l with
  | nil => intro a; simp [pe2b_segEnd]
  | cons r l ih =>
    intro a
    simp only [pe2b_segEnd]
    have : (0 : ℝ) ≤ (r.2 : ℝ) / r.1 := by positivity
    linarith [ih (a + (r.2 : ℝ) / r.1)]

lemma pe2b_seg_up (l : List (ℕ × ℕ)) : ∀ {a : ℝ}, 0 < a → (∀ r ∈ l, 0 < r.1) →
    chPhibar a - chPhibar (pe2b_segEnd a l) ≤ pe2b_segU a l / Real.sqrt (2 * π) := by
  induction l with
  | nil => intro a _ _; simp [pe2b_segEnd, pe2b_segU]
  | cons r l ih =>
    intro a ha hl
    have hr : 0 < r.1 := hl r (List.mem_cons_self ..)
    have h1 := pe2b_run_up ha hr r.2
    have hpos : 0 < a + (r.2 : ℝ) / r.1 := by positivity
    have h2 := ih hpos (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [pe2b_segEnd, pe2b_segU, add_div]
    linarith

lemma pe2b_phibar_up (l : List (ℕ × ℕ)) {a : ℝ} (ha : 0 < a) (hl : ∀ r ∈ l, 0 < r.1) :
    chPhibar a ≤ (pe2b_segU a l + Real.exp (-(pe2b_segEnd a l ^ 2 / 2)) / pe2b_segEnd a l) /
      Real.sqrt (2 * π) := by
  have h1 := pe2b_seg_up l ha hl
  have hW : 0 < pe2b_segEnd a l := lt_of_lt_of_le ha (pe2b_segEnd_ge l a)
  have h2 := pe2b_mills hW
  rw [add_div, div_right_comm (Real.exp _) _ _]
  rw [div_right_comm] at h2
  linarith


lemma pe2b_emg_nonneg (c s μ : ℝ) : 0 ≤ chEmg c s μ := by
  unfold chEmg
  have h1 := pe2b_phibar_nonneg (c / s)
  have h2 := pe2b_phibar_le_one (c / s - μ * s)
  exact add_nonneg h1 (mul_nonneg (Real.exp_nonneg _) (by linarith))

lemma pe2b_emg_le {c s μ : ℝ} (cl ch slo shi wl ub wh xE P1 E Q : ℝ) (hμ : 0 ≤ μ)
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
  have h1 : chPhibar (c / s) ≤ P1 := le_trans (pe2b_phibar_anti hwl) hP1
  have hz : c / s - μ * s ≤ wh := by
    have : μ * slo ≤ μ * s := mul_le_mul_of_nonneg_left hsl hμ
    linarith
  have h3 : 1 - chPhibar (c / s - μ * s) ≤ Q := by
    rw [← pe2b_phibar_neg]
    exact le_trans (pe2b_phibar_anti (by linarith)) hQ
  have h2 : Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) ≤ E := by
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    have h4 : s ^ 2 ≤ shi ^ 2 := pow_le_pow_left₀ hs.le hsh 2
    have h5 : μ * cl ≤ μ * c := mul_le_mul_of_nonneg_left hcl hμ
    have h6 : μ ^ 2 * s ^ 2 ≤ μ ^ 2 * shi ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hE0 : 0 ≤ E := le_trans (Real.exp_nonneg _) h2
  have h7 : 0 ≤ 1 - chPhibar (c / s - μ * s) := by linarith [pe2b_phibar_le_one (c / s - μ * s)]
  unfold chEmg
  have := mul_le_mul h2 h3 h7 hE0
  linarith


lemma pe2b_cell_le_mass (yb t s : ℝ) (k : ℕ) :
    chPeCell yb t s k ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) := by
  simp only [chPeCell]
  have hd0 : 0 ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) := by
    linarith [pe2b_phibar_anti (show -8 + (k : ℝ) / 10 ≤ -8 + (k : ℝ) / 10 + 1 / 10 by linarith)]
  calc _ ≤ (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hd0
    _ = _ := mul_one _

lemma pe2b_tele (k0 m : ℕ) : ∑ k ∈ Finset.Ico k0 (k0 + m),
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
lemma pe2b_chunk_le_tail (yb t s : ℝ) (k0 k1 : ℕ) (h : k0 ≤ k1) :
    chPeChunk yb t s k0 k1 ≤ chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + (k1 : ℝ) / 10) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold chPeChunk
  rw [← pe2b_tele]
  exact Finset.sum_le_sum fun k _ => pe2b_cell_le_mass yb t s k



/-! ## Expression builders for the Gaussian tail bounds -/

section Expr
open GwPaper.Nv

def pe2b_exuE (b δ : NvExpr) : NvExpr :=
  .div (.mul (.exp (.neg (.div (.npow b 2) (.rat 2 1)))) (.sub (.rat 1 1) (.exp (.neg (.mul b δ))))) b

def pe2b_runUE (a : NvExpr) (D N : ℕ) : NvExpr :=
  sumE (fun j => pe2b_exuE (.add a (.rat (j : ℤ) D)) (.rat 1 D)) N
def pe2b_segUE : NvExpr → List (ℕ × ℕ) → NvExpr
  | _, [] => .rat 0 1
  | a, r :: l => .add (pe2b_runUE a r.1 r.2) (pe2b_segUE (.add a (.rat (r.2 : ℤ) r.1)) l)
def pe2b_segEndE : NvExpr → List (ℕ × ℕ) → NvExpr
  | a, [] => a
  | a, r :: l => pe2b_segEndE (.add a (.rat (r.2 : ℤ) r.1)) l

def pe2b_sqrt2pi : NvExpr := .sqrt (.mul (.rat 2 1) .pi)

/-- upper bound expression of the normal tail at `a`: segments plus Mills tail -/
def pe2b_upE (a : NvExpr) (l : List (ℕ × ℕ)) : NvExpr :=
  .div (.add (pe2b_segUE a l) (.div (.exp (.neg (.div (.npow (pe2b_segEndE a l) 2) (.rat 2 1)))) (pe2b_segEndE a l)))
    pe2b_sqrt2pi
/-- lower bound expression of the normal tail at `a` -/
def pe2b_dnE (a : NvExpr) (l : List (ℕ × ℕ)) : NvExpr := .div (pe2b_segUE a l) pe2b_sqrt2pi


lemma pe2b_eval_exuE (b δ : NvExpr) : (pe2b_exuE b δ).eval = pe2b_exu b.eval δ.eval := by
  simp [pe2b_exuE, NvExpr.eval, pe2b_exu]
lemma pe2b_eval_runUE (a : NvExpr) (D N : ℕ) : (pe2b_runUE a D N).eval = pe2b_runU a.eval D N := by
  unfold pe2b_runUE pe2b_runU
  rw [eval_sumE]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pe2b_eval_exuE]
  simp [NvExpr.eval]
lemma pe2b_eval_segUE (l : List (ℕ × ℕ)) : ∀ a : NvExpr, (pe2b_segUE a l).eval = pe2b_segU a.eval l := by
  induction l with
  | nil => intro a; simp [pe2b_segUE, pe2b_segU, NvExpr.eval]
  | cons r l ih =>
    intro a
    simp only [pe2b_segUE, pe2b_segU, NvExpr.eval, pe2b_eval_runUE, ih]
    simp [NvExpr.eval]
lemma pe2b_eval_segEndE (l : List (ℕ × ℕ)) : ∀ a : NvExpr, (pe2b_segEndE a l).eval = pe2b_segEnd a.eval l := by
  induction l with
  | nil => intro a; simp [pe2b_segEndE, pe2b_segEnd]
  | cons r l ih =>
    intro a
    simp only [pe2b_segEndE, pe2b_segEnd, ih]
    simp [NvExpr.eval]

lemma pe2b_eval_sqrt2pi : pe2b_sqrt2pi.eval = Real.sqrt (2 * π) := by
  simp [pe2b_sqrt2pi, NvExpr.eval]

lemma pe2b_eval_upE (a : NvExpr) (l : List (ℕ × ℕ)) :
    (pe2b_upE a l).eval = (pe2b_segU a.eval l + Real.exp (-(pe2b_segEnd a.eval l ^ 2 / 2)) / pe2b_segEnd a.eval l) /
      Real.sqrt (2 * π) := by
  simp [pe2b_upE, NvExpr.eval, pe2b_eval_segUE, pe2b_eval_segEndE, pe2b_eval_sqrt2pi]
lemma pe2b_eval_dnE (a : NvExpr) (l : List (ℕ × ℕ)) :
    (pe2b_dnE a l).eval = pe2b_segU a.eval l / Real.sqrt (2 * π) := by
  simp [pe2b_dnE, NvExpr.eval, pe2b_eval_segUE, pe2b_eval_sqrt2pi]

end Expr

/-! ## Checked bounds (kernel) -/

/-- upper bound of `Φ̄(w)`, `w = wn/wd > 0` -/
theorem pe2b_up_check (w B : ℝ) (wn : ℤ) (wd : ℕ) (hw : w = (wn : ℝ) / wd) (hwn : 0 < wn) (hwd : 0 < wd)
    (l : List (ℕ × ℕ)) (hl : ∀ r ∈ l, 0 < r.1) (p : ℕ) (n : ℤ) (d : ℕ) (hB : B = (n : ℝ) / d)
    (h : GwPaper.Nv.NvExpr.checkLe p (pe2b_upE (.rat wn wd) l) n d = true) : chPhibar w ≤ B := by
  rw [hB]
  have h1 := GwPaper.Nv.nv_le h
  rw [pe2b_eval_upE] at h1
  have hw0 : 0 < w := by rw [hw]; positivity
  have h2 := pe2b_phibar_up l (a := w) hw0 hl
  have e : (GwPaper.Nv.NvExpr.rat wn wd).eval = w := by simp [GwPaper.Nv.NvExpr.eval, hw]
  rw [e] at h1
  exact le_trans h2 h1

/-- mass of the cell `[q0, q1]` with `-q1 = wn/wd > 0` and `q1 - q0 = N/D` (single run) -/
theorem pe2b_dn_check (q0 q1 B : ℝ) (wn : ℤ) (wd : ℕ) (hq1 : q1 = -((wn : ℝ) / wd)) (hwn : 0 < wn) (hwd : 0 < wd)
    (D N : ℕ) (hD : 0 < D) (hq0 : q0 = q1 - (N : ℝ) / D) (p : ℕ) (n : ℤ) (d : ℕ) (hB : B = (n : ℝ) / d)
    (h : GwPaper.Nv.NvExpr.checkLe p (pe2b_dnE (.rat wn wd) [(D, N)]) n d = true) :
    chPhibar q0 - chPhibar q1 ≤ B := by
  rw [hB]
  have h1 := GwPaper.Nv.nv_le h
  rw [pe2b_eval_dnE] at h1
  have hw0 : 0 < -q1 := by rw [hq1]; simp only [neg_neg]; positivity
  have h2 := pe2b_seg_up [(D, N)] hw0 (by simpa using hD)
  have e : (GwPaper.Nv.NvExpr.rat wn wd).eval = -q1 := by simp [GwPaper.Nv.NvExpr.eval, hq1]
  rw [e] at h1
  have e2 : pe2b_segEnd (-q1) [(D, N)] = -q0 := by simp [pe2b_segEnd, hq0]; ring
  rw [e2] at h2
  have e3 : chPhibar q0 - chPhibar q1 = chPhibar (-q1) - chPhibar (-q0) := by
    have a1 := pe2b_phibar_neg q0
    have a2 := pe2b_phibar_neg q1
    linarith
  rw [e3]
  exact le_trans h2 h1

theorem pe2b_exp_check (x B : ℝ) (xn : ℤ) (xd : ℕ) (hx : x = (xn : ℝ) / xd) (p : ℕ) (n : ℤ) (d : ℕ)
    (hB : B = (n : ℝ) / d) (h : GwPaper.Nv.NvExpr.checkLe p (.exp (.rat xn xd)) n d = true) : Real.exp x ≤ B := by
  rw [hB, hx]
  have h1 := GwPaper.Nv.nv_le h
  simpa [GwPaper.Nv.NvExpr.eval] using h1

/-! ## One cell: monotonicity in `c`, then the box bound -/

lemma pe2b_c_ge {t : ℝ} (q q00 tlo cl : ℝ) (hq : q ≤ 0) (hq00 : q00 ≤ q) (htl : tlo ≤ t) (hth : t ≤ 0)
    (hcl : cl ≤ chYb - tlo * q00 - q00 ^ 2 / chYb) :
    cl ≤ chYb - t * q - q ^ 2 / chYb := by
  have hyb : (0 : ℝ) < chYb := by unfold chYb; norm_num
  have h1 : t * q ≤ tlo * q := by nlinarith
  have key : (chYb - tlo * q - q ^ 2 / chYb) - (chYb - tlo * q00 - q00 ^ 2 / chYb)
      = (q - q00) * (-tlo - (q + q00) / chYb) := by
    field_simp; ring
  have h2 : 0 ≤ (q - q00) * (-tlo - (q + q00) / chYb) := by
    apply mul_nonneg (by linarith)
    have : (q + q00) / chYb ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hyb.le
    linarith
  nlinarith

lemma pe2b_emg_cell {t s : ℝ} (q0 q00 tlo slo shi cl wl ub wh xE P1 E Q : ℝ)
    (hq1 : q0 + 1 / 10 ≤ 0) (hq00 : q00 ≤ q0) (htl : tlo ≤ t) (hth : t ≤ 0)
    (hcl : cl ≤ chYb - tlo * q00 - q00 ^ 2 / chYb)
    (hsl : slo ≤ s) (hsh : s ≤ shi) (hs0 : 0 < slo)
    (hwl1 : wl * shi ≤ cl) (hwl2 : wl * slo ≤ cl) (hub1 : cl ≤ ub * shi) (hub2 : cl ≤ ub * slo)
    (hwh : ub - chYb / 2 * slo ≤ wh) (hxE : -(chYb / 2) * cl + (chYb / 2) ^ 2 * shi ^ 2 / 2 ≤ xE)
    (hP1 : chPhibar wl ≤ P1) (hE : Real.exp xE ≤ E) (hQ : chPhibar (-wh) ≤ Q) :
    chEmg (min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb)) s (chYb / 2)
      ≤ P1 + E * Q := by
  have hs : 0 < s := lt_of_lt_of_le hs0 hsl
  have hc : cl ≤ min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb) :=
    le_min (pe2b_c_ge q0 q00 tlo cl (by linarith) hq00 htl hth hcl)
      (pe2b_c_ge (q0 + 1 / 10) q00 tlo cl hq1 (by linarith) htl hth hcl)
  have h1 := ch_emg_anti hs (show (0 : ℝ) < chYb / 2 by unfold chYb; norm_num) hc
  exact le_trans h1 (pe2b_emg_le cl cl slo shi wl ub wh xE P1 E Q (by unfold chYb; norm_num) le_rfl le_rfl hsl hsh hs0
    hwl1 hwl2 hub1 hub2 hwh hxE hP1 hE hQ)

theorem pe2b_cell_le {t s : ℝ} (k : ℕ) (hk : k ≤ 79) (tlo slo shi cl wl ub wh xE D P1 E Q : ℝ)
    (htl : tlo ≤ t) (hth : t ≤ 0) (hsl : slo ≤ s) (hsh : s ≤ shi) (hs0 : 0 < slo)
    (hcl : cl ≤ chYb - tlo * (-8 + (k : ℝ) / 10) - (-8 + (k : ℝ) / 10) ^ 2 / chYb)
    (hwl1 : wl * shi ≤ cl) (hwl2 : wl * slo ≤ cl) (hub1 : cl ≤ ub * shi) (hub2 : cl ≤ ub * slo)
    (hwh : ub - chYb / 2 * slo ≤ wh) (hxE : -(chYb / 2) * cl + (chYb / 2) ^ 2 * shi ^ 2 / 2 ≤ xE)
    (hD : chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) ≤ D)
    (hP1 : chPhibar wl ≤ P1) (hE : Real.exp xE ≤ E) (hQ : chPhibar (-wh) ≤ Q) :
    chPeCell chYb t s k ≤ D * min 1 (P1 + E * Q) := by
  have hkr : (k : ℝ) ≤ 79 := by exact_mod_cast hk
  simp only [chPeCell]
  generalize hq0 : -8 + (k : ℝ) / 10 = q0 at *
  have hq1 : q0 + 1 / 10 ≤ 0 := by linarith
  have hemg := pe2b_emg_cell (t := t) (s := s) q0 q0 tlo slo shi cl wl ub wh xE P1 E Q hq1 le_rfl htl hth hcl
    hsl hsh hs0 hwl1 hwl2 hub1 hub2 hwh hxE hP1 hE hQ
  have hd0 : 0 ≤ chPhibar q0 - chPhibar (q0 + 1 / 10) := by
    linarith [pe2b_phibar_anti (show q0 ≤ q0 + 1 / 10 by linarith)]
  have hm : min 1 (chEmg (min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb)) s (chYb / 2))
      ≤ min 1 (P1 + E * Q) := min_le_min_left _ hemg
  have hm0 : 0 ≤ min 1 (chEmg (min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * (q0 + 1 / 10) - (q0 + 1 / 10) ^ 2 / chYb)) s (chYb / 2)) :=
    le_min zero_le_one (pe2b_emg_nonneg _ _ _)
  calc _ ≤ (chPhibar q0 - chPhibar (q0 + 1 / 10)) * min 1 (P1 + E * Q) :=
        mul_le_mul_of_nonneg_left hm hd0
    _ ≤ D * min 1 (P1 + E * Q) := mul_le_mul_of_nonneg_right hD (le_trans hm0 hm)

/-- the tail cells `k0 ≤ k < 80`: each cell is at most its mass times the bound `B` of the EMG at `cl` -/
theorem pe2b_tail_le {t s : ℝ} (k0 : ℕ) (hk0 : k0 ≤ 80) (tlo slo shi cl wl ub wh xE P1 E Q B : ℝ)
    (htl : tlo ≤ t) (hth : t ≤ 0) (hsl : slo ≤ s) (hsh : s ≤ shi) (hs0 : 0 < slo)
    (hcl : cl ≤ chYb - tlo * (-8 + (k0 : ℝ) / 10) - (-8 + (k0 : ℝ) / 10) ^ 2 / chYb)
    (hwl1 : wl * shi ≤ cl) (hwl2 : wl * slo ≤ cl) (hub1 : cl ≤ ub * shi) (hub2 : cl ≤ ub * slo)
    (hwh : ub - chYb / 2 * slo ≤ wh) (hxE : -(chYb / 2) * cl + (chYb / 2) ^ 2 * shi ^ 2 / 2 ≤ xE)
    (hP1 : chPhibar wl ≤ P1) (hE : Real.exp xE ≤ E) (hQ : chPhibar (-wh) ≤ Q) (hB : P1 + E * Q ≤ B) (hB0 : 0 ≤ B) :
    chPeChunk chYb t s k0 80 ≤ B := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk0
  have hcell : ∀ k ∈ Finset.Ico k0 80, chPeCell chYb t s k ≤
      (chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10)) * B := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkr : (k : ℝ) ≤ 79 := by
      have : k ≤ 79 := by omega
      exact_mod_cast this
    have hkr0 : (k0 : ℝ) ≤ k := by exact_mod_cast hk.1
    simp only [chPeCell]
    have hq1 : -8 + (k : ℝ) / 10 + 1 / 10 ≤ 0 := by linarith
    have hemg := pe2b_emg_cell (t := t) (s := s) (-8 + (k : ℝ) / 10) (-8 + (k0 : ℝ) / 10) tlo slo shi cl wl ub wh xE P1 E Q
      hq1 (by linarith) htl hth hcl hsl hsh hs0 hwl1 hwl2 hub1 hub2 hwh hxE hP1 hE hQ
    have hd0 : 0 ≤ chPhibar (-8 + (k : ℝ) / 10) - chPhibar (-8 + (k : ℝ) / 10 + 1 / 10) := by
      linarith [pe2b_phibar_anti (show -8 + (k : ℝ) / 10 ≤ -8 + (k : ℝ) / 10 + 1 / 10 by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ hd0
    exact le_trans (min_le_right _ _) (le_trans hemg hB)
  unfold chPeChunk
  refine le_trans (Finset.sum_le_sum hcell) ?_
  rw [← Finset.sum_mul, hm, pe2b_tele]
  have h1 := pe2b_phibar_le_one (-8 + (k0 : ℝ) / 10)
  have h2 := pe2b_phibar_nonneg (-8 + ((k0 + m : ℕ) : ℝ) / 10)
  have : chPhibar (-8 + (k0 : ℝ) / 10) - chPhibar (-8 + ((k0 + m : ℕ) : ℝ) / 10) ≤ 1 := by linarith
  calc _ ≤ 1 * B := mul_le_mul_of_nonneg_right this hB0
    _ = B := one_mul B

/-! ## Enclosures of `t = chCaq 2 2` and `s = chSp 2` -/

theorem pe2b_t : (-1930778 / 10 ^ 6 : ℝ) ≤ chCaq 2 2 ∧ chCaq 2 2 ≤ 0 := by
  obtain ⟨-, -, -, -, -, h⟩ := ch_num_enclose
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem pe2b_s : (127870102 / 10 ^ 8 : ℝ) ≤ chSp 2 ∧ chSp 2 ≤ (127870483 / 10 ^ 8 : ℝ) := by
  obtain ⟨-, -, h0, -, -, h⟩ := ch_num_enclose
  rw [abs_le] at h h0
  have e1 : chCaq 2 2 ^ 2 ≤ ((1930778 / 10 ^ 6 : ℝ)) ^ 2 := by
    apply sq_le_sq'  <;> linarith [h.1, h.2]
  have e2 : ((1930776 / 10 ^ 6 : ℝ)) ^ 2 ≤ chCaq 2 2 ^ 2 := by
    nlinarith [h.1, h.2]
  unfold chSp
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [h0.1, h0.2]
  · apply Real.sqrt_le_iff.2
    constructor
    · norm_num
    · nlinarith [h0.1, h0.2]

theorem pe2b_cell_40 : chPeCell chYb (chCaq 2 2) (chSp 2) 40 ≤ (4030328715525179/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((40:ℕ):ℝ) / 10) - chPhibar (-8 + ((40:ℕ):ℝ) / 10 + 1 / 10) ≤ (2053139906679/125000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 39 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 2053139906679 125000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (180748391/100000000:ℝ) ≤ (8836222407831/250000000000000:ℝ) :=
    pe2b_up_check _ _ 180748391 100000000 (by norm_num) (by norm_num) (by norm_num) [(100, 88), (50, 12), (40, 17), (25, 5), (20, 10), (10, 2)] (by decide) 128 8836222407831 250000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (6753157/500000:ℝ) ≤ (73403647520373/100000000:ℝ) :=
    pe2b_exp_check _ _ (6753157) 500000 (by norm_num) 128 73403647520373 100000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-27513327/5000000:ℝ)) ≤ (1169074565189/62500000000000000000:ℝ) :=
    pe2b_up_check _ _ 27513327 5000000 (by norm_num) (by norm_num) (by norm_num) [(200, 30), (100, 35), (50, 6), (40, 8), (25, 3), (20, 4)] (by decide) 128 1169074565189 62500000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 40 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (462247683/200000000:ℝ) (180748391/100000000:ℝ) (180748931/100000000:ℝ) (-27513327/5000000:ℝ) (6753157/500000:ℝ) (2053139906679/125000000000000000:ℝ) (8836222407831/250000000000000:ℝ) (73403647520373/100000000:ℝ) (1169074565189/62500000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_41 : chPeCell chYb (chCaq 2 2) (chSp 2) 41 ≤ (7688472490257883/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((41:ℕ):ℝ) / 10) - chPhibar (-8 + ((41:ℕ):ℝ) / 10 + 1 / 10) ≤ (6062931277859/250000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 38 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 6062931277859 250000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (201251299/100000000:ℝ) ≤ (1380245997949/62500000000000:ℝ) :=
    pe2b_up_check _ _ 201251299 100000000 (by norm_num) (by norm_num) (by norm_num) [(100, 84), (50, 11), (40, 17), (25, 5), (20, 10), (10, 1)] (by decide) 128 1380245997949 62500000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (2401503/200000:ℝ) ≤ (16398250103381/100000000:ℝ) :=
    pe2b_exp_check _ _ (2401503) 200000 (by norm_num) 128 16398250103381 100000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-529763571/100000000:ℝ)) ≤ (29328891417177/500000000000000000000:ℝ) :=
    pe2b_up_check _ _ 529763571 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 30), (100, 36), (50, 6), (40, 9), (25, 3), (20, 4)] (by decide) 128 29328891417177 500000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 41 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (2573410089/1000000000:ℝ) (201251299/100000000:ℝ) (2012519/1000000:ℝ) (-529763571/100000000:ℝ) (2401503/200000:ℝ) (6062931277859/250000000000000000:ℝ) (1380245997949/62500000000000:ℝ) (16398250103381/100000000:ℝ) (29328891417177/500000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_42 : chPeCell chYb (chCaq 2 2) (chSp 2) 42 ≤ (7029227069088987/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((42:ℕ):ℝ) / 10) - chPhibar (-8 + ((42:ℕ):ℝ) / 10 + 1 / 10) ≤ (35451726398237/1000000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 37 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 35451726398237 1000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (221617411/100000000:ℝ) ≤ (13340371173943/1000000000000000:ℝ) :=
    pe2b_up_check _ _ 221617411 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 5), (100, 78), (50, 11), (40, 16), (25, 4), (20, 10), (10, 1)] (by decide) 128 13340371173943 1000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (10518717/1000000:ℝ) ≤ (37001620949031/1000000000:ℝ) :=
    pe2b_exp_check _ _ (10518717) 1000000 (by norm_num) 128 37001620949031 1000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-254698699/50000000:ℝ)) ≤ (1753228710939/10000000000000000000:ℝ) :=
    pe2b_up_check _ _ 254698699 50000000 (by norm_num) (by norm_num) (by norm_num) [(200, 29), (100, 38), (50, 6), (40, 9), (25, 3), (20, 5)] (by decide) 128 1753228710939 10000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 42 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (56676651/20000000:ℝ) (221617411/100000000:ℝ) (221618073/100000000:ℝ) (-254698699/50000000:ℝ) (10518717/1000000:ℝ) (35451726398237/1000000000000000000:ℝ) (13340371173943/1000000000000000:ℝ) (37001620949031/1000000000:ℝ) (1753228710939/10000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_43 : chPeCell chYb (chCaq 2 2) (chSp 2) 43 ≤ (6161751999667671/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((43:ℕ):ℝ) / 10) - chPhibar (-8 + ((43:ℕ):ℝ) / 10 + 1 / 10) ≤ (51308910010263/1000000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 36 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 51308910010263 1000000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (30230841/12500000:ℝ) ≤ (38966706026629/5000000000000000:ℝ) :=
    pe2b_up_check _ _ 30230841 12500000 (by norm_num) (by norm_num) (by norm_num) [(200, 10), (100, 73), (50, 10), (40, 15), (25, 5), (20, 9), (10, 1)] (by decide) 128 38966706026629 5000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (4519959/500000:ℝ) ≤ (2108271378871/250000000:ℝ) :=
    pe2b_exp_check _ _ (4519959) 500000 (by norm_num) 128 2108271378871 250000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-489168021/100000000:ℝ)) ≤ (49991020043967/100000000000000000000:ℝ) :=
    pe2b_up_check _ _ 489168021 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 29), (100, 39), (50, 6), (40, 10), (25, 3), (20, 5)] (by decide) 128 49991020043967 100000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 43 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (3092505799/1000000000:ℝ) (30230841/12500000:ℝ) (4836949/2000000:ℝ) (-489168021/100000000:ℝ) (4519959/500000:ℝ) (51308910010263/1000000000000000000:ℝ) (38966706026629/5000000000000000:ℝ) (2108271378871/250000000:ℝ) (49991020043967/100000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_44 : chPeCell chYb (chCaq 2 2) (chSp 2) 44 ≤ (5180777167163097/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((44:ℕ):ℝ) / 10) - chPhibar (-8 + ((44:ℕ):ℝ) / 10 + 1 / 10) ≤ (2940822611981/40000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 35 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 2940822611981 40000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (261939249/100000000:ℝ) ≤ (4404503725569/1000000000000000:ℝ) :=
    pe2b_up_check _ _ 261939249 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 14), (100, 68), (50, 10), (40, 14), (25, 4), (20, 9), (10, 1)] (by decide) 128 4404503725569 1000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (7571119/1000000:ℝ) ≤ (19413113942389/10000000000:ℝ) :=
    pe2b_exp_check _ _ (7571119) 1000000 (by norm_num) 128 19413113942389 10000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-5863443/1250000:ℝ)) ≤ (6805196300637/5000000000000000000:ℝ) :=
    pe2b_up_check _ _ 5863443 1250000 (by norm_num) (by norm_num) (by norm_num) [(200, 29), (100, 41), (50, 6), (40, 10), (25, 3), (20, 6)] (by decide) 128 6805196300637 5000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 44 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (837357459/250000000:ℝ) (261939249/100000000:ℝ) (261940031/100000000:ℝ) (-5863443/1250000:ℝ) (7571119/1000000:ℝ) (2940822611981/40000000000000000:ℝ) (4404503725569/1000000000000000:ℝ) (19413113942389/10000000000:ℝ) (6805196300637/5000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_45 : chPeCell chYb (chCaq 2 2) (chSp 2) 45 ≤ (167199106480221/400000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((45:ℕ):ℝ) / 10) - chPhibar (-8 + ((45:ℕ):ℝ) / 10 + 1 / 10) ≤ (10430029506391/100000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 34 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 10430029506391 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (11275799/4000000:ℝ) ≤ (12045696236403/5000000000000000:ℝ) :=
    pe2b_up_check _ _ 11275799 4000000 (by norm_num) (by norm_num) (by norm_num) [(200, 17), (100, 64), (50, 9), (40, 14), (25, 4), (20, 9), (10, 1)] (by decide) 128 12045696236403 5000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (19101/3125:ℝ) ≤ (45138471392129/100000000000:ℝ) :=
    pe2b_exp_check _ _ (19101) 3125 (by norm_num) 128 45138471392129 100000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-89823931/20000000:ℝ)) ≤ (35413210295983/10000000000000000000:ℝ) :=
    pe2b_up_check _ _ 89823931 20000000 (by norm_num) (by norm_num) (by norm_num) [(200, 28), (100, 43), (50, 6), (40, 11), (25, 3), (20, 6)] (by decide) 128 35413210295983 10000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 45 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (1802302331/500000000:ℝ) (11275799/4000000:ℝ) (35236977/12500000:ℝ) (-89823931/20000000:ℝ) (19101/3125:ℝ) (10430029506391/100000000000000000:ℝ) (12045696236403/5000000000000000:ℝ) (45138471392129/100000000000:ℝ) (35413210295983/10000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_46 : chPeCell chYb (chCaq 2 2) (chSp 2) 46 ≤ (1618951372760439/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((46:ℕ):ℝ) / 10) - chPhibar (-8 + ((46:ℕ):ℝ) / 10 + 1 / 10) ≤ (14649502900137/100000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 33 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 14649502900137 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (18857119/6250000:ℝ) ≤ (2551820569387/2000000000000000:ℝ) :=
    pe2b_up_check _ _ 18857119 6250000 (by norm_num) (by norm_num) (by norm_num) [(200, 20), (100, 60), (50, 9), (40, 13), (25, 4), (20, 8), (10, 1)] (by decide) 128 2551820569387 2000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (2331761/500000:ℝ) ≤ (10600878839903/100000000000:ℝ) :=
    pe2b_exp_check _ _ (2331761) 500000 (by norm_num) 128 10600878839903 100000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-429300667/100000000:ℝ)) ≤ (22034428684187/2500000000000000000:ℝ) :=
    pe2b_up_check _ _ 429300667 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 28), (100, 44), (50, 7), (40, 10), (25, 3), (20, 7)] (by decide) 128 22034428684187 2500000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 46 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (154321211/40000000:ℝ) (18857119/6250000:ℝ) (75428701/25000000:ℝ) (-429300667/100000000:ℝ) (2331761/500000:ℝ) (14649502900137/100000000000000000:ℝ) (2551820569387/2000000000000000:ℝ) (10600878839903/100000000000:ℝ) (22034428684187/2500000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_47 : chPeCell chYb (chCaq 2 2) (chSp 2) 47 ≤ (1204689057316389/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((47:ℕ):ℝ) / 10) - chPhibar (-8 + ((47:ℕ):ℝ) / 10 + 1 / 10) ≤ (4074280146479/20000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 32 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 4074280146479 20000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (321396039/100000000:ℝ) ≤ (65461016879313/100000000000000000:ℝ) :=
    pe2b_up_check _ _ 321396039 100000000 (by norm_num) (by norm_num) (by norm_num) [(200, 22), (100, 57), (50, 8), (40, 13), (25, 4), (20, 8), (10, 1)] (by decide) 128 65461016879313 100000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (3224723/1000000:ℝ) ≤ (3143325947901/125000000000:ℝ) :=
    pe2b_exp_check _ _ (3224723) 1000000 (by norm_num) 128 3143325947901 125000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-204809237/50000000:ℝ)) ≤ (5250366528717/250000000000000000:ℝ) :=
    pe2b_up_check _ _ 204809237 50000000 (by norm_num) (by norm_num) (by norm_num) [(200, 27), (100, 46), (50, 7), (40, 11), (25, 3), (20, 7)] (by decide) 128 5250366528717 250000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 47 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (1027426669/250000000:ℝ) (321396039/100000000:ℝ) (321396997/100000000:ℝ) (-204809237/50000000:ℝ) (3224723/1000000:ℝ) (4074280146479/20000000000000000:ℝ) (65461016879313/100000000000000000:ℝ) (3143325947901/125000000000:ℝ) (5250366528717/250000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_48 : chPeCell chYb (chCaq 2 2) (chSp 2) 48 ≤ (1723477166302081/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((48:ℕ):ℝ) / 10) - chPhibar (-8 + ((48:ℕ):ℝ) / 10 + 1 / 10) ≤ (701163917269/2500000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 31 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 701163917269 2500000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (340941377/100000000:ℝ) ≤ (16277832872241/50000000000000000:ℝ) :=
    pe2b_up_check _ _ 340941377 100000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 9), (40, 14), (25, 4), (20, 8), (10, 1)] (by decide) 128 16277832872241 50000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (448981/250000:ℝ) ≤ (60250392874859/10000000000000:ℝ) :=
    pe2b_exp_check _ _ (448981) 250000 (by norm_num) 128 60250392874859 10000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-390073077/100000000:ℝ)) ≤ (47958050623977/1000000000000000000:ℝ) :=
    pe2b_up_check _ _ 390073077 100000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 8), (40, 12), (25, 4), (20, 8)] (by decide) 128 47958050623977 1000000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 48 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (2179816933/500000000:ℝ) (340941377/100000000:ℝ) (170471197/50000000:ℝ) (-390073077/100000000:ℝ) (448981/250000:ℝ) (701163917269/2500000000000000:ℝ) (16277832872241/50000000000000000:ℝ) (60250392874859/10000000000000:ℝ) (47958050623977/1000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_49 : chPeCell chYb (chCaq 2 2) (chSp 2) 49 ≤ (1185621935278697/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((49:ℕ):ℝ) / 10) - chPhibar (-8 + ((49:ℕ):ℝ) / 10 + 1 / 10) ≤ (1911476079579/5000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 30 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 1911476079579 5000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (2252187/625000:ℝ) ≤ (3924980956991/25000000000000000:ℝ) :=
    pe2b_up_check _ _ 2252187 625000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 9), (40, 13), (25, 4), (20, 8), (10, 1)] (by decide) 128 3924980956991 25000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (3017/8000:ℝ) ≤ (14580865589461/10000000000000:ℝ) :=
    pe2b_exp_check _ _ (3017) 8000 (by norm_num) 128 14580865589461 10000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-92666119/25000000:ℝ)) ≤ (5251173860253/50000000000000000:ℝ) :=
    pe2b_up_check _ _ 92666119 25000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 8), (40, 13), (25, 4), (20, 8), (10, 1)] (by decide) 128 5251173860253 50000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 49 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (4607811843/1000000000:ℝ) (2252187/625000:ℝ) (72070199/20000000:ℝ) (-92666119/25000000:ℝ) (3017/8000:ℝ) (1911476079579/5000000000000000:ℝ) (3924980956991/25000000000000000:ℝ) (14580865589461/10000000000000:ℝ) (5251173860253/50000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_50 : chPeCell chYb (chCaq 2 2) (chSp 2) 50 ≤ (392516626763807/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((50:ℕ):ℝ) / 10) - chPhibar (-8 + ((50:ℕ):ℝ) / 10 + 1 / 10) ≤ (51591580522797/100000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 29 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 51591580522797 100000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (94905417/25000000:ℝ) ≤ (73469163460151/1000000000000000000:ℝ) :=
    pe2b_up_check _ _ 94905417 25000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 8), (40, 13), (25, 3), (20, 8), (10, 1)] (by decide) 128 73469163460151 1000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-1031673/1000000:ℝ) ≤ (17820509364991/50000000000000:ℝ) :=
    pe2b_exp_check _ _ (-1031673) 1000000 (by norm_num) 128 17820509364991 50000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-351392671/100000000:ℝ)) ≤ (22079585523323/100000000000000000:ℝ) :=
    pe2b_up_check _ _ 351392671 100000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 9), (40, 13), (25, 4), (20, 8), (10, 1)] (by decide) 128 22079585523323 100000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 50 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (151695019/31250000:ℝ) (94905417/25000000:ℝ) (949057/250000:ℝ) (-351392671/100000000:ℝ) (-1031673/1000000:ℝ) (51591580522797/100000000000000000:ℝ) (73469163460151/1000000000000000000:ℝ) (17820509364991/50000000000000:ℝ) (22079585523323/100000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_51 : chPeCell chYb (chCaq 2 2) (chSp 2) 51 ≤ (500642671987193/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((51:ℕ):ℝ) / 10) - chPhibar (-8 + ((51:ℕ):ℝ) / 10 + 1 / 10) ≤ (861647183593/1250000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 28 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 861647183593 1250000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (19937831/5000000:ℝ) ≤ (33382207513071/1000000000000000000:ℝ) :=
    pe2b_up_check _ _ 19937831 5000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 8), (40, 12), (25, 3), (20, 8)] (by decide) 128 33382207513071 1000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-303809/125000:ℝ) ≤ (70396231209/800000000000:ℝ) :=
    pe2b_exp_check _ _ (-303809) 125000 (by norm_num) 128 70396231209 800000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-166128831/50000000:ℝ)) ≤ (11150174969079/25000000000000000:ℝ) :=
    pe2b_up_check _ _ 166128831 50000000 (by norm_num) (by norm_num) (by norm_num) [(100, 24), (50, 9), (40, 14), (25, 4), (20, 9), (10, 1)] (by decide) 128 11150174969079 25000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 51 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (2549460081/500000000:ℝ) (19937831/5000000:ℝ) (398757809/100000000:ℝ) (-166128831/50000000:ℝ) (-303809/125000:ℝ) (861647183593/1250000000000000:ℝ) (33382207513071/1000000000000000000:ℝ) (70396231209/800000000000:ℝ) (11150174969079/25000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_52 : chPeCell chYb (chCaq 2 2) (chSp 2) 52 ≤ (154056044070639/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((52:ℕ):ℝ) / 10) - chPhibar (-8 + ((52:ℕ):ℝ) / 10 + 1 / 10) ≤ (22796110522773/25000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 27 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 22796110522773 25000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (52219347/12500000:ℝ) ≤ (14752247579937/1000000000000000000:ℝ) :=
    pe2b_up_check _ _ 52219347 12500000 (by norm_num) (by norm_num) (by norm_num) [(40, 4), (25, 4), (20, 8), (10, 1)] (by decide) 128 14752247579937 1000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-3819271/1000000:ℝ) ≤ (21943792091391/1000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-3819271) 1000000 (by norm_num) 128 21943792091391 1000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-313259449/100000000:ℝ)) ≤ (2711150720777/3125000000000000:ℝ) :=
    pe2b_up_check _ _ 313259449 100000000 (by norm_num) (by norm_num) (by norm_num) [(40, 2), (25, 5), (20, 11), (10, 2)] (by decide) 128 2711150720777 3125000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 52 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (5341850503/1000000000:ℝ) (52219347/12500000:ℝ) (208878011/50000000:ℝ) (-313259449/100000000:ℝ) (-3819271/1000000:ℝ) (22796110522773/25000000000000000:ℝ) (14752247579937/1000000000000000000:ℝ) (21943792091391/1000000000000000:ℝ) (2711150720777/3125000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_53 : chPeCell chYb (chCaq 2 2) (chSp 2) 53 ≤ (2855418123827/156250000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((53:ℕ):ℝ) / 10) - chPhibar (-8 + ((53:ℕ):ℝ) / 10 + 1 / 10) ≤ (186596166049/156250000000000:ℝ) :=
    pe2b_dn_check _ _ _ 26 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 186596166049 156250000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (436616137/100000000:ℝ) ≤ (63331046927209/10000000000000000000:ℝ) :=
    pe2b_up_check _ _ 436616137 100000000 (by norm_num) (by norm_num) (by norm_num) [(40, 4), (25, 4), (20, 8)] (by decide) 128 63331046927209 10000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-519807/100000:ℝ) ≤ (172725677237/31250000000000:ℝ) :=
    pe2b_exp_check _ _ (-519807) 100000 (by norm_num) 128 172725677237 31250000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-294398033/100000000:ℝ)) ≤ (1622796801577/1000000000000000:ℝ) :=
    pe2b_up_check _ _ 294398033 100000000 (by norm_num) (by norm_num) (by norm_num) [(40, 1), (25, 6), (20, 11), (10, 2)] (by decide) 128 1622796801577 1000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 53 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (5583031633/1000000000:ℝ) (436616137/100000000:ℝ) (218308719/50000000:ℝ) (-294398033/100000000:ℝ) (-519807/100000:ℝ) (186596166049/156250000000000:ℝ) (63331046927209/10000000000000000000:ℝ) (172725677237/31250000000000:ℝ) (1622796801577/1000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_54 : chPeCell chYb (chCaq 2 2) (chSp 2) 54 ≤ (52279057969867/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((54:ℕ):ℝ) / 10) - chPhibar (-8 + ((54:ℕ):ℝ) / 10 + 1 / 10) ≤ (15484789126429/10000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 25 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 15484789126429 10000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (227670351/50000000:ℝ) ≤ (3302657338603/1250000000000000000:ℝ) :=
    pe2b_up_check _ _ 227670351 50000000 (by norm_num) (by norm_num) (by norm_num) [(40, 4), (25, 3), (20, 8), (10, 1)] (by decide) 128 3302657338603 1250000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-1641717/250000:ℝ) ≤ (14061947243683/10000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-1641717) 250000 (by norm_num) 128 14061947243683 10000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-68918353/25000000:ℝ)) ≤ (14614566940133/5000000000000000:ℝ) :=
    pe2b_up_check _ _ 68918353 25000000 (by norm_num) (by norm_num) (by norm_num) [(40, 1), (25, 5), (20, 12), (10, 2), (8, 1)] (by decide) 128 14614566940133 5000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 54 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (116449271/20000000:ℝ) (227670351/50000000:ℝ) (455342059/100000000:ℝ) (-68918353/25000000:ℝ) (-1641717/250000:ℝ) (15484789126429/10000000000000000:ℝ) (3302657338603/1250000000000000000:ℝ) (14061947243683/10000000000000000:ℝ) (14614566940133/5000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_55 : chPeCell chYb (chCaq 2 2) (chSp 2) 55 ≤ (11566567546807/2000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((55:ℕ):ℝ) / 10) - chPhibar (-8 + ((55:ℕ):ℝ) / 10 + 1 / 10) ≤ (19878726665517/10000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 24 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 19878726665517 10000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (473928471/100000000:ℝ) ≤ (10739772046149/10000000000000000000:ℝ) :=
    pe2b_up_check _ _ 473928471 100000000 (by norm_num) (by norm_num) (by norm_num) [(40, 4), (25, 3), (20, 8)] (by decide) 128 10739772046149 10000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-7925667/1000000:ℝ) ≤ (2258429686577/6250000000000000:ℝ) :=
    pe2b_exp_check _ _ (-7925667) 1000000 (by norm_num) 128 2258429686577 6250000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-257085587/100000000:ℝ)) ≤ (25395211743507/5000000000000000:ℝ) :=
    pe2b_up_check _ _ 257085587 100000000 (by norm_num) (by norm_num) (by norm_num) [(25, 6), (20, 13), (10, 2), (8, 1)] (by decide) 128 25395211743507 5000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 55 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (378759141/62500000:ℝ) (473928471/100000000:ℝ) (118482471/25000000:ℝ) (-257085587/100000000:ℝ) (-7925667/1000000:ℝ) (19878726665517/10000000000000000:ℝ) (10739772046149/10000000000000000000:ℝ) (2258429686577/6250000000000000:ℝ) (25395211743507/5000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_56 : chPeCell chYb (chCaq 2 2) (chSp 2) 56 ≤ (15726092149789/5000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((56:ℕ):ℝ) / 10) - chPhibar (-8 + ((56:ℕ):ℝ) / 10 + 1 / 10) ≤ (6316441813303/2500000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 23 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 6316441813303 2500000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (98475889/20000000:ℝ) ≤ (43171823927041/100000000000000000000:ℝ) :=
    pe2b_up_check _ _ 98475889 20000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1), (10, 1)] (by decide) 128 43171823927041 100000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-4637233/500000:ℝ) ≤ (46894358365589/500000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-4637233) 500000 (by norm_num) 128 46894358365589 500000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-119317279/50000000:ℝ)) ≤ (86698646361593/10000000000000000:ℝ) :=
    pe2b_up_check _ _ 119317279 50000000 (by norm_num) (by norm_num) (by norm_num) [(10, 2), (8, 3)] (by decide) 128 86698646361593 10000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 56 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (6296079749/1000000000:ℝ) (98475889/20000000:ℝ) (492380913/100000000:ℝ) (-119317279/50000000:ℝ) (-4637233/500000:ℝ) (6316441813303/2500000000000000:ℝ) (43171823927041/100000000000000000000:ℝ) (46894358365589/500000000000000000:ℝ) (86698646361593/10000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_57 : chPeCell chYb (chCaq 2 2) (chSp 2) 57 ≤ (16314536131863/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((57:ℕ):ℝ) / 10) - chPhibar (-8 + ((57:ℕ):ℝ) / 10 + 1 / 10) ≤ (31793407993011/10000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 22 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 31793407993011 10000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (510693623/100000000:ℝ) ≤ (16628918385557/100000000000000000000:ℝ) :=
    pe2b_up_check _ _ 510693623 100000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1), (10, 1)] (by decide) 128 16628918385557 100000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-2122653/200000:ℝ) ≤ (24587681317477/1000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-2122653) 200000 (by norm_num) 128 24587681317477 1000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-8812813/4000000:ℝ)) ≤ (2821355224533/200000000000000:ℝ) :=
    pe2b_up_check _ _ 8812813 4000000 (by norm_num) (by norm_num) (by norm_num) [(10, 2), (8, 3)] (by decide) 128 2821355224533 200000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 57 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (6530264031/1000000000:ℝ) (510693623/100000000:ℝ) (255347573/50000000:ℝ) (-8812813/4000000:ℝ) (-2122653/200000:ℝ) (31793407993011/10000000000000000:ℝ) (16628918385557/100000000000000000000:ℝ) (24587681317477/1000000000000000000:ℝ) (2821355224533/200000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_58 : chPeCell chYb (chCaq 2 2) (chSp 2) 58 ≤ (8153007103763/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((58:ℕ):ℝ) / 10) - chPhibar (-8 + ((58:ℕ):ℝ) / 10 + 1 / 10) ≤ (19804885850963/5000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 21 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 19804885850963 5000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (264435503/50000000:ℝ) ≤ (31239953138381/500000000000000000000:ℝ) :=
    pe2b_up_check _ _ 264435503 50000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1), (10, 1)] (by decide) 128 31239953138381 500000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-11942063/1000000:ℝ) ≤ (2604281512417/400000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-11942063) 1000000 (by norm_num) 128 2604281512417 400000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-202142889/100000000:ℝ)) ≤ (11009049471281/500000000000000:ℝ) :=
    pe2b_up_check _ _ 202142889 100000000 (by norm_num) (by norm_num) (by norm_num) [(10, 2), (8, 4)] (by decide) 128 11009049471281 500000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 58 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (67626991/10000000:ℝ) (264435503/50000000:ℝ) (264436291/50000000:ℝ) (-202142889/100000000:ℝ) (-11942063/1000000:ℝ) (19804885850963/5000000000000000:ℝ) (31239953138381/500000000000000000000:ℝ) (2604281512417/400000000000000000:ℝ) (11009049471281/500000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_59 : chPeCell chYb (chCaq 2 2) (chSp 2) 59 ≤ (996460918829/2500000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((59:ℕ):ℝ) / 10) - chPhibar (-8 + ((59:ℕ):ℝ) / 10 + 1 / 10) ≤ (12214291171561/2500000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 20 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 12214291171561 2500000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (546911593/100000000:ℝ) ≤ (23143901285129/1000000000000000000000:ℝ) :=
    pe2b_up_check _ _ 546911593 100000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1)] (by decide) 128 23143901285129 1000000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-6630431/500000:ℝ) ≤ (17413289012247/10000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-6630431) 500000 (by norm_num) 128 17413289012247 10000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-23012781/12500000:ℝ)) ≤ (33559230487137/1000000000000000:ℝ) :=
    pe2b_up_check _ _ 23012781 12500000 (by norm_num) (by norm_num) (by norm_num) [(10, 2), (8, 4)] (by decide) 128 33559230487137 1000000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 59 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (3496692479/500000000:ℝ) (546911593/100000000:ℝ) (546913223/100000000:ℝ) (-23012781/12500000:ℝ) (-6630431/500000:ℝ) (12214291171561/2500000000000000:ℝ) (23143901285129/1000000000000000000000:ℝ) (17413289012247/10000000000000000000:ℝ) (33559230487137/1000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_60 : chPeCell chYb (chCaq 2 2) (chSp 2) 60 ≤ (235576719267/1250000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((60:ℕ):ℝ) / 10) - chPhibar (-8 + ((60:ℕ):ℝ) / 10 + 1 / 10) ≤ (14916085189717/2500000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 19 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 14916085189717 2500000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (70601923/12500000:ℝ) ≤ (4143133384403/500000000000000000000:ℝ) :=
    pe2b_up_check _ _ 70601923 12500000 (by norm_num) (by norm_num) (by norm_num) [(20, 1)] (by decide) 128 4143133384403 500000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-14569661/1000000:ℝ) ≤ (9408201714029/20000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-14569661) 1000000 (by norm_num) 128 9408201714029 20000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-166198403/100000000:ℝ)) ≤ (6191584381687/125000000000000:ℝ) :=
    pe2b_up_check _ _ 166198403 100000000 (by norm_num) (by norm_num) (by norm_num) [(10, 1), (8, 5)] (by decide) 128 6191584381687 125000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 60 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (7222321603/1000000000:ℝ) (70601923/12500000:ℝ) (141204267/25000000:ℝ) (-166198403/100000000:ℝ) (-14569661/1000000:ℝ) (14916085189717/2500000000000000:ℝ) (4143133384403/500000000000000000000:ℝ) (9408201714029/20000000000000000000:ℝ) (6191584381687/125000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_61 : chPeCell chYb (chCaq 2 2) (chSp 2) 61 ≤ (858433112369/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((61:ℕ):ℝ) / 10) - chPhibar (-8 + ((61:ℕ):ℝ) / 10 + 1 / 10) ≤ (9017208504131/1250000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 18 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 9017208504131 1250000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (29129119/5000000:ℝ) ≤ (14498453346781/5000000000000000000000:ℝ) :=
    pe2b_up_check _ _ 29129119 5000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1)] (by decide) 128 14498453346781 5000000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-793423/50000:ℝ) ≤ (12835576686031/100000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-793423) 50000 (by norm_num) 128 12835576686031 100000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-74215677/50000000:ℝ)) ≤ (140238936441/2000000000000:ℝ) :=
    pe2b_up_check _ _ 74215677 50000000 (by norm_num) (by norm_num) (by norm_num) [(10, 1), (8, 5), (5, 1)] (by decide) 128 140238936441 2000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 61 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (7449509037/1000000000:ℝ) (29129119/5000000:ℝ) (582584117/100000000:ℝ) (-74215677/50000000:ℝ) (-793423/50000:ℝ) (9017208504131/1250000000000000:ℝ) (14498453346781/5000000000000000000000:ℝ) (12835576686031/100000000000000000000:ℝ) (140238936441/2000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_cell_62 : chPeCell chYb (chCaq 2 2) (chSp 2) 62 ≤ (381894267681/10000000000000000000000:ℝ) := by
  have hD : chPhibar (-8 + ((62:ℕ):ℝ) / 10) - chPhibar (-8 + ((62:ℕ):ℝ) / 10 + 1 / 10) ≤ (17270305263203/2000000000000000:ℝ) :=
    pe2b_dn_check _ _ _ 17 10 (by norm_num) (by norm_num) (by norm_num) 400 40 (by norm_num) (by norm_num) 128 17270305263203 2000000000000000 (by norm_num) (by decide +kernel)
  have hP1 : chPhibar (30010629/5000000:ℝ) ≤ (99242314427579/100000000000000000000000:ℝ) :=
    pe2b_up_check _ _ 30010629 5000000 (by norm_num) (by norm_num) (by norm_num) [(20, 1)] (by decide) 128 99242314427579 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-8578629/500000:ℝ) ≤ (35375087768421/1000000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-8578629) 500000 (by norm_num) 128 35375087768421 1000000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-130801101/100000000:ℝ)) ≤ (48482291282093/500000000000000:ℝ) :=
    pe2b_up_check _ _ 130801101 100000000 (by norm_num) (by norm_num) (by norm_num) [(10, 1), (8, 6), (5, 1)] (by decide) 128 48482291282093 500000000000000 (by norm_num) (by decide +kernel)
  refine le_trans (pe2b_cell_le 62 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (7674947259/1000000000:ℝ) (30010629/5000000:ℝ) (60021437/10000000:ℝ) (-130801101/100000000:ℝ) (-8578629/500000:ℝ) (17270305263203/2000000000000000:ℝ) (99242314427579/100000000000000000000000:ℝ) (35375087768421/1000000000000000000000:ℝ) (48482291282093/500000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hD hP1 hE hQ) ?_
  rw [min_eq_right (by norm_num)]; norm_num

theorem pe2b_tail : chPeChunk chYb (chCaq 2 2) (chSp 2) 63 80 ≤ (16014006908527/10000000000000000000000:ℝ) := by
  have hP1 : chPhibar (123541197/20000000:ℝ) ≤ (32823409304587/100000000000000000000000:ℝ) :=
    pe2b_up_check _ _ 123541197 20000000 (by norm_num) (by norm_num) (by norm_num) [(25, 1), (20, 4)] (by decide) 128 32823409304587 100000000000000000000000 (by norm_num) (by decide +kernel)
  have hE : Real.exp (-18436057/1000000:ℝ) ≤ (98474135509839/10000000000000000000000:ℝ) :=
    pe2b_exp_check _ _ (-18436057) 1000000 (by norm_num) 128 98474135509839 10000000000000000000000 (by norm_num) (by decide +kernel)
  have hQ : chPhibar (-(-22661529/20000000:ℝ)) ≤ (6464472072057/50000000000000:ℝ) :=
    pe2b_up_check _ _ 22661529 20000000 (by norm_num) (by norm_num) (by norm_num) [(20, 13), (10, 3), (8, 4)] (by decide) 128 6464472072057 50000000000000 (by norm_num) (by decide +kernel)
  exact pe2b_tail_le 63 (by norm_num) (-1930778 / 10 ^ 6 : ℝ) (127870102 / 10 ^ 8 : ℝ) (127870483 / 10 ^ 8 : ℝ) (1974659067/250000000:ℝ) (123541197/20000000:ℝ) (308853913/50000000:ℝ) (-22661529/20000000:ℝ) (-18436057/1000000:ℝ) (32823409304587/100000000000000000000000:ℝ) (98474135509839/10000000000000000000000:ℝ) (6464472072057/50000000000000:ℝ) (16014006908527/10000000000000000000000:ℝ)
    pe2b_t.1 pe2b_t.2 pe2b_s.1 pe2b_s.2 (by norm_num) (by unfold chYb; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold chYb; norm_num) (by unfold chYb; norm_num) hP1 hE hQ (by norm_num) (by norm_num)

theorem ch_num_pe_2_40 :
    chPeChunk chYb (chCaq 2 2) (chSp 2) 40 80 ≤ 489 / 10 ^ 8 := by
  have hsplit : chPeChunk chYb (chCaq 2 2) (chSp 2) 40 80 =
      ∑ k ∈ Finset.Ico 40 63, chPeCell chYb (chCaq 2 2) (chSp 2) k +
        chPeChunk chYb (chCaq 2 2) (chSp 2) 63 80 := by
    unfold chPeChunk
    rw [Finset.sum_Ico_consecutive _ (by norm_num) (by norm_num)]
  have h1 : ∑ k ∈ Finset.Ico 40 63, chPeCell chYb (chCaq 2 2) (chSp 2) k ≤ (48859200020567443/10000000000000000000000:ℝ) := by
    simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, zero_add]
    linarith [pe2b_cell_40, pe2b_cell_41, pe2b_cell_42, pe2b_cell_43, pe2b_cell_44, pe2b_cell_45, pe2b_cell_46, pe2b_cell_47, pe2b_cell_48, pe2b_cell_49, pe2b_cell_50, pe2b_cell_51, pe2b_cell_52, pe2b_cell_53, pe2b_cell_54, pe2b_cell_55, pe2b_cell_56, pe2b_cell_57, pe2b_cell_58, pe2b_cell_59, pe2b_cell_60, pe2b_cell_61, pe2b_cell_62]
  rw [hsplit]
  have h2 := pe2b_tail
  norm_num at h1 h2 ⊢
  linarith

end GwPaper.Cr
