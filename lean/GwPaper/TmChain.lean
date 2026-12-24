-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmDefs

/-!
# Tm: crossing index of a chain, and the population quantile bound

* `exists_crossing`: a real sequence on `Fin (K+1)` that starts below `N` and ends at or above `N` crosses `N` in some
  step. Proof: let `k` be the least index with `N ≤ v k` (`Nat.find` on `fun i => ∃ h : i ≤ K, N ≤ v ⟨i, _⟩`);
  `k ≠ 0` by `h0`; take the step `k − 1 → k`.
* `popMean_le`: if `g ≤ 1` on [0,1] and `g ≤ B` on [0, cq] (with `0 ≤ B`, `0 ≤ cq ≤ 1`) then
  popMean g ≤ (1 − cq) + cq B. Proof: split `Icc 0 1 = Icc 0 cq ∪ Ioc cq 1` (`MeasureTheory.lintegral_union`,
  disjoint, measurable), `setLIntegral_mono'`-type bounds by the constants `ofReal B` and `1`
  (`ENNReal.ofReal_le_ofReal`), `setLIntegral_const`, `Real.volume_Icc`, `Real.volume_Ioc`; then `ENNReal.toReal_le_of_le_ofReal`
  / `ENNReal.toReal_mono` and `ENNReal.toReal_add`, `ENNReal.toReal_ofReal`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace GwPaper.Tm

theorem exists_crossing {K : ℕ} (v : Fin (K + 1) → ℝ) (N : ℝ) (h0 : v 0 < N) (hK : N ≤ v (Fin.last K)) :
    ∃ k : Fin K, v k.castSucc < N ∧ N ≤ v k.succ := by
  classical
  have hex : ∃ i : ℕ, ∃ h : i < K + 1, N ≤ v ⟨i, h⟩ := ⟨K, by omega, hK⟩
  set m := Nat.find hex with hm
  obtain ⟨hmlt, hmv⟩ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0'
    have : (⟨m, hmlt⟩ : Fin (K + 1)) = 0 := Fin.ext h0'
    rw [this] at hmv
    linarith
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hjK : j < K := by omega
  refine ⟨⟨j, hjK⟩, ?_, ?_⟩
  · have := Nat.find_min hex (show j < m by omega)
    by_contra hc
    exact this ⟨by omega, not_lt.1 hc⟩
  · have : (⟨m, hmlt⟩ : Fin (K + 1)) = (⟨j, hjK⟩ : Fin K).succ := Fin.ext (by simp [hj])
    rw [← this]; exact hmv

theorem popMean_le (g : ℝ → ℝ) (cq B : ℝ) (hcq0 : 0 ≤ cq) (hcq1 : cq ≤ 1) (hB : 0 ≤ B)
    (hg1 : ∀ c ∈ Set.Icc (0 : ℝ) 1, g c ≤ 1) (hgB : ∀ c ∈ Set.Icc (0 : ℝ) cq, g c ≤ B) :
    popMean g ≤ (1 - cq) + cq * B := by
  have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc 0 cq ∪ Set.Ioc cq 1 := (Set.Icc_union_Ioc_eq_Icc hcq0 hcq1).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) cq) (Set.Ioc cq 1) :=
    Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have h1 : ∫⁻ c in Set.Icc (0 : ℝ) cq, ENNReal.ofReal (g c) ≤ ∫⁻ c in Set.Icc (0 : ℝ) cq, ENNReal.ofReal B :=
    setLIntegral_mono' measurableSet_Icc fun c hc => ENNReal.ofReal_le_ofReal (hgB c hc)
  have h2 : ∫⁻ c in Set.Ioc cq (1 : ℝ), ENNReal.ofReal (g c) ≤ ∫⁻ c in Set.Ioc cq (1 : ℝ), ENNReal.ofReal 1 :=
    setLIntegral_mono' measurableSet_Ioc fun c hc =>
      ENNReal.ofReal_le_ofReal (hg1 c ⟨hcq0.trans hc.1.le, hc.2⟩)
  rw [setLIntegral_const] at h1 h2
  rw [Real.volume_Icc] at h1
  rw [Real.volume_Ioc] at h2
  have hle : ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (g c) ≤
      ENNReal.ofReal (cq * B + (1 - cq)) := by
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add]
    · apply le_of_eq; congr 1; ring
    · exact mul_nonneg hB (by linarith)
    · linarith
  unfold popMean
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by nlinarith [mul_nonneg hcq0 hB])] at this
  linarith

end GwPaper.Tm
