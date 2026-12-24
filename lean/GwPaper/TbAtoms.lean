-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbAbel
import GwPaper.TbAtomsMeas

/-!
# Tb package `TbAtoms`: right-endpoint atoms with certified CDF lower bounds

Statement: `tb_atoms_aux` (= `tb_atoms_le` of `TbMain`): with `G_j := ρ{T ≤ tj j}` and certified lower bounds
`Fj j ≤ G_j` (`Fj` nondecreasing, `Fj 0 ≥ 0`, `Fj (n-1) = 1`, `T ≤ tj (n-1)`), for nondecreasing finite `m`:
`∫⁻ m(T) dρ ≤ Σ_{j<n} ofReal (Fj j - Fj (j-1)) · m(tj j)`.

Proof plan.
1. `tb_atoms_meas ρ T hT n hn tj htj hTn m hm` bounds the integral by `Σ (G_j - G_{j-1}) m(tj j)` (ENNReal).
2. Pass to reals: `g j := (ρ {ω | T ω ≤ tj j}).toReal`, `μ j := (m (tj j)).toReal`. Then `G_j = ofReal (g j)`
   (`ENNReal.ofReal_toReal (measure_ne_top _ _)`), `m (tj j) = ofReal (μ j)` (`ENNReal.ofReal_toReal (hmfin _)`),
   `g` is nondecreasing on all `j` (`measure_mono`, `htj`, `ENNReal.toReal_mono`), `0 ≤ g j`, `g (n-1) = 1`
   (`{T ≤ tj (n-1)} = univ` by `hTn`, `measure_univ`), and `μ` is nondecreasing (`hm`, `htj`, `ENNReal.toReal_mono`).
   For `j > 0`: `ofReal (g j) - ofReal (g (j-1)) = ofReal (g j - g (j-1))` (`ENNReal.ofReal_sub _ (g_nonneg)`).
   Both sides become `Σ ofReal (a_j) * ofReal (μ j) = ofReal (Σ a_j μ_j)` with `a_j ≥ 0` (`ENNReal.ofReal_mul`,
   `ENNReal.ofReal_sum_of_nonneg`); for the right side `a_j = Fj j - Fj (j-1) ≥ 0` by `hF`, and `Fj 0 ≥ 0` by `hF0`
   (`split_ifs` on `j = 0`).
3. `ENNReal.ofReal_le_ofReal` with `tb_abel n hn g Fj μ (by rw [g_last, hFn]) hle hμ`, where `hle j hj : Fj j ≤ g j`
   from `hcdf j hj` (`(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1`).
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_atoms_aux {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ] (T : Ω → ℝ)
    (hT : Measurable T) (n : ℕ) (hn : 1 ≤ n) (tj Fj : ℕ → ℝ) (htj : Monotone tj) (hF : Monotone Fj)
    (hF0 : 0 ≤ Fj 0) (hFn : Fj (n - 1) = 1)
    (hcdf : ∀ j < n, ENNReal.ofReal (Fj j) ≤ ρ {ω | T ω ≤ tj j}) (hTn : ∀ ω, T ω ≤ tj (n - 1))
    (m : ℝ → ℝ≥0∞) (hm : Monotone m) (hmfin : ∀ x, m x ≠ ⊤) :
    ∫⁻ ω, m (T ω) ∂ρ ≤
      ∑ j ∈ range n, ENNReal.ofReal (Fj j - (if j = 0 then 0 else Fj (j - 1))) * m (tj j) := by
  classical
  have hm1 := tb_atoms_meas ρ T hT n hn tj htj hTn m hm
  refine hm1.trans ?_
  set g : ℕ → ℝ := fun j => (ρ {ω | T ω ≤ tj j}).toReal with hg
  set μ : ℕ → ℝ := fun j => (m (tj j)).toReal with hμdef
  have hGg : ∀ j, ρ {ω | T ω ≤ tj j} = ENNReal.ofReal (g j) := fun j =>
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hMμ : ∀ j, m (tj j) = ENNReal.ofReal (μ j) := fun j =>
    (ENNReal.ofReal_toReal (hmfin _)).symm
  have hg0 : ∀ j, 0 ≤ g j := fun j => ENNReal.toReal_nonneg
  have hgmono : ∀ j, g j ≤ g (j + 1) := fun j =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun ω hω => le_trans hω (htj (Nat.le_succ j))))
  have hglast : g (n - 1) = 1 := by
    have : {ω | T ω ≤ tj (n - 1)} = Set.univ := by
      ext ω; simp [hTn ω]
    simp [hg, this]
  have hμmono : ∀ j, j + 1 < n → μ j ≤ μ (j + 1) := fun j _ =>
    ENNReal.toReal_mono (hmfin _) (hm (htj (Nat.le_succ j)))
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => ENNReal.toReal_nonneg
  have ha : ∀ j, 0 ≤ g j - (if j = 0 then 0 else g (j - 1)) := by
    intro j
    split_ifs with h
    · simpa using hg0 j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simpa using hgmono k
  have hb : ∀ j, 0 ≤ Fj j - (if j = 0 then 0 else Fj (j - 1)) := by
    intro j
    split_ifs with h
    · simpa using le_trans hF0 (hF (Nat.zero_le j))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simpa using hF (Nat.le_succ k)
  have hL : ∀ j, (ρ {ω | T ω ≤ tj j} - (if j = 0 then 0 else ρ {ω | T ω ≤ tj (j - 1)})) =
      ENNReal.ofReal (g j - (if j = 0 then 0 else g (j - 1))) := by
    intro j
    by_cases h : j = 0
    · simp [h, hGg]
    · simp only [h, ite_false]
      rw [hGg j, hGg (j - 1), ENNReal.ofReal_sub _ (hg0 _)]
  have hle : ∀ j < n, Fj j ≤ g j := fun j hj =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hcdf j hj)
  have key := tb_abel n hn g Fj μ (by rw [hglast, hFn]) hle hμmono
  calc ∑ j ∈ range n, (ρ {ω | T ω ≤ tj j} - (if j = 0 then 0 else ρ {ω | T ω ≤ tj (j - 1)})) * m (tj j)
      = ENNReal.ofReal (∑ j ∈ range n, (g j - (if j = 0 then 0 else g (j - 1))) * μ j) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (ha j) (hμ0 j))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hL j, hMμ j, ENNReal.ofReal_mul (ha j)]
    _ ≤ ENNReal.ofReal (∑ j ∈ range n, (Fj j - (if j = 0 then 0 else Fj (j - 1))) * μ j) :=
        ENNReal.ofReal_le_ofReal key
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hb j) (hμ0 j))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hMμ j, ENNReal.ofReal_mul (hb j)]

end GwPaper.Ct
