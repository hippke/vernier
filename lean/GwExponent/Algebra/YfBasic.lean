-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfDefs
import GwExponent.Algebra.YtPhiInt

/-!
# Part Yf, package `YfBasic`: elementary facts about the signed synthesis functions, phasors and constants

Source: definitions only (`YfDefs.lean`); uses Yt's `YtBasic`/`YtPhiInt` (proofs pending in part Yt).

Statements and plans.
* `norm_yfPh`: `unfold yfPh; split_ifs` then `norm_ytPhase` resp. `RCLike.norm_conj` + `norm_ytPhase`.
* `continuous_yfPh`, `yfPsi_continuous`: `unfold; split_ifs`; `continuous_ytPhase lam`, `ytPhi_continuous B τ`,
  and `Complex.continuous_conj.comp _`.
* `norm_yfPsi`: `unfold yfPsi; split_ifs <;> simp [RCLike.norm_conj]` (or `Complex.norm_conj`).
* `yfPsi_integrable`: `split_ifs`; `ytPhi_integrable hB τ` resp. `(ytPhi_integrable hB τ).conj`
  (`MeasureTheory.Integrable.conj`; or `Integrable.mono` with equal norms and `Complex.continuous_conj`).
* `yfPsi_mul_integrable`: `cases b`; `simp only [yfPsi, yfPh, ite_true, Bool.false_eq_true, ite_false]` and
  `(ytPhase_mul_integrable hB τ lam).1` resp. `.2` (exactly the two integrands of Yt's lemma).
* `yfAmp_true`: `unfold yfAmp yfPsi yfPh ytAmp; simp`.
* `yfAmp_false`: `unfold yfAmp yfPsi yfPh ytAmp; simp only [...]; rw [← integral_conj]; simp [map_mul]`
  (`integral_conj : ∫ conj (f x) = conj (∫ f x)`).
* `measurableSet_yeBox`: `measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)`.
* `mem_yeBox`: `yeBox_eq_ytBox ▸ mem_ytBox` (Yt) or unfold + `abs_le`.
* `volume_yeBox`: `yeBox_eq_ytBox L ▸ volume_ytBox hL`.
* `measurableSet_yeCube`: `MeasurableSet.univ_pi (fun _ => measurableSet_Icc)`.
* `isClosed_yeCube` (not needed later, omitted).
* `yfDel1_nonneg`, `yfC2_nonneg`, `yfC3_nonneg`, `yfCf_nonneg`: `ytMom_nonneg`, `Real.pi_pos.le`, `Real.exp_pos`,
  `positivity` (for `yfCf`: `Real.rpow_nonneg` for the two rpow factors, `0 ≤ L` gives `0 ≤ L ^ 3`).
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem norm_yfPh (b : Bool) (lam : ℝ × ℝ × ℝ) (t : ℝ) : ‖yfPh b lam t‖ = 1 := by
  cases b
  · simp only [yfPh, Bool.false_eq_true, ite_false]
    rw [Complex.norm_conj]
    exact norm_ytPhase lam t
  · simp only [yfPh, ite_true]
    exact norm_ytPhase lam t

theorem continuous_yfPh (b : Bool) (lam : ℝ × ℝ × ℝ) : Continuous (yfPh b lam) := by
  cases b
  · exact Complex.continuous_conj.comp (continuous_ytPhase lam)
  · exact continuous_ytPhase lam

theorem yfPsi_continuous (b : Bool) (B τ : ℝ) : Continuous (yfPsi b B τ) := by
  cases b
  · exact Complex.continuous_conj.comp (ytPhi_continuous B τ)
  · exact ytPhi_continuous B τ

theorem norm_yfPsi (b : Bool) (B τ t : ℝ) : ‖yfPsi b B τ t‖ = ‖ytPhi B τ t‖ := by
  cases b
  · exact Complex.norm_conj _
  · rfl

theorem yfPsi_integrable (b : Bool) {B : ℝ} (hB : 0 < B) (τ : ℝ) : Integrable (yfPsi b B τ) := by
  cases b
  · refine Integrable.mono' (ytPhi_integrable hB τ).norm
      (Complex.continuous_conj.comp (ytPhi_continuous B τ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Complex.norm_conj _).le)
  · exact ytPhi_integrable hB τ

theorem yfPsi_mul_integrable (b : Bool) {B : ℝ} (hB : 0 < B) (τ : ℝ) (lam : ℝ × ℝ × ℝ) :
    Integrable (fun t => yfPsi b B τ t * yfPh b lam t) := by
  cases b
  · exact (ytPhase_mul_integrable hB τ lam).2
  · exact (ytPhase_mul_integrable hB τ lam).1

theorem yfAmp_true (B τ : ℝ) (lam : ℝ × ℝ × ℝ) : yfAmp true B τ lam = ytAmp B τ lam := by
  unfold yfAmp yfPsi yfPh ytAmp
  simp

theorem yfAmp_false (B τ : ℝ) (lam : ℝ × ℝ × ℝ) :
    yfAmp false B τ lam = (starRingEnd ℂ) (ytAmp B τ lam) := by
  unfold yfAmp yfPsi yfPh ytAmp
  simp only [Bool.false_eq_true, ite_false]
  rw [← integral_conj]
  simp [map_mul]

theorem measurableSet_yeBox (L : ℝ) : MeasurableSet (yeBox L) := by
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem mem_yeBox {L : ℝ} {lam : ℝ × ℝ × ℝ} :
    lam ∈ yeBox L ↔ |lam.1| ≤ L ∧ |lam.2.1| ≤ L ∧ |lam.2.2| ≤ L := by
  simp only [yeBox, Set.mem_prod, Set.mem_Icc, abs_le]

theorem volume_yeBox {L : ℝ} (hL : 0 ≤ L) : volume (yeBox L) = ENNReal.ofReal (8 * L ^ 3) := by
  rw [yeBox_eq_ytBox]
  exact volume_ytBox hL

theorem measurableSet_yeCube (k : ℕ) (T : ℝ) : MeasurableSet (yeCube k T) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem yfDel1_nonneg : 0 ≤ yfDel1 := by
  unfold yfDel1
  exact div_nonneg (mul_nonneg Real.pi_pos.le (add_nonneg (ytMom_nonneg 2) (ytMom_nonneg 3)))
    (by norm_num)

theorem yfC2_nonneg (k : ℕ) : 0 ≤ yfC2 k := by
  unfold yfC2
  have h0 := ytMom_nonneg 0
  have h2 := ytMom_nonneg 2
  have h3 := ytMom_nonneg 3
  have hs : 0 ≤ ytMom 2 + ytMom 3 := add_nonneg h2 h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine add_nonneg (mul_nonneg (mul_nonneg hk (Real.exp_pos _).le) ?_)
    (mul_nonneg (mul_nonneg hk (pow_nonneg h0 _)) h2)
  exact mul_nonneg (by positivity) hs

theorem yfC3_nonneg (k : ℕ) : 0 ≤ yfC3 k := by
  unfold yfC3
  exact div_nonneg (yfC2_nonneg k) (by norm_num)

theorem yfCf_nonneg (k : ℕ) {L : ℝ} (hL : 0 ≤ L) (a : ℕ) : 0 ≤ yfCf k L a := by
  unfold yfCf
  refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg (by positivity) ?_)
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL 3))
    (Real.rpow_nonneg (yfC3_nonneg k) _)

end GwExponent.Algebra
