-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhDyadic
import GwExponent.Algebra.YaMain

/-!
# Yh package: the discarded piece `|H| ≤ 2^{-20 n}`

Source: EXTENSION.md sect. C: "Discard `|H| < T^{-20}` at input volume cost `O(T³ T^{-20})`." With `T ≤ 2^n`, `n ≥ 1`, the
slab `[-T, T]⁴ ∩ {|H| ≤ δ}` has volume `≤ (2T)³ 2δ ≤ 16 · 2^{3n} 2^{-20n} ≤ 1`, so `ya_box_trivial` gives
`∫_{yeBox L} |E f₀|³ ≤ (2L)³ ‖f₀‖₂³`.

* `yh_slab_measurable` is in `YhDyadic`.
* `yh_slab_volume`. Plan (about 80 lines): split off the last coordinate with the measure-preserving equivalence
  `MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 3` (`volume_preserving_piFinSuccAbove`), i.e. `x ↦ (x 3, (x 0, x 1, x 2))`;
  the set is contained in `{(t, y) : y ∈ [-T, T]³, |c(y) - t| ≤ δ}` with `c(y) = y₀ - y₁ + y₂`; by
  `Measure.prod_apply`/`lintegral_prod` (or `measure_prod_le`-style: `MeasureTheory.Measure.prod_apply_symm`), the `t`-section
  has measure `≤ 2δ` (`Real.volume_Icc`, it is `Icc (c - δ) (c + δ)`), integrated over `[-T, T]³` of volume `(2T)³`
  (`Real.volume_pi_Icc` / `volume_pi_pi`, `Fin.prod_univ_three`). Alternatively with `MeasureTheory.measurePreserving_piFinTwo`-
  style lemmas; any route giving the product bound works.
* `yh_discard`: `ya_box_trivial volume (yeF yeEps4) _ (yhPiece n f none) (yeCube 4 T ∩ yhSlab δ) _ _ hf2' L 3 hL (by norm_num)`
  with `δ = 2^{-20 n}`; the piece vanishes off that set (`yhPiece`, `Set.indicator_of_not_mem`, `hfS`); `MemLp` of the piece
  (`MemLp.indicator`); then `volume (...) ≤ 1` (`yh_slab_volume`; `T³ ≤ 2^{3n}`, `16 · 2^{3n} · 2^{-20n} ≤ 1` by `zpow` algebra:
  `zpow_neg`, `zpow_natCast`, `← pow_mul`, `pow_le_pow_right₀`), monotonicity (`ENNReal.rpow_le_rpow`, `one_mul`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_slab_volume (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ) :
    volume (yeCube 4 T ∩ yhSlab δ) ≤ ENNReal.ofReal ((2 * T) ^ 3 * (2 * δ)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3 with he
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have hex : ∀ x, e x = (x 3, fun j : Fin 3 => x (Fin.castSucc j)) := fun x => by
    refine Prod.ext rfl (funext fun j => ?_)
    show x ((3 : Fin 4).succAbove j) = _
    have : (3 : Fin 4) = Fin.last 3 := rfl
    rw [this, Fin.succAbove_last]
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-T) T)
  have hBm : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  let S : Set (ℝ × (Fin 3 → ℝ)) :=
    {p | p.2 ∈ B ∧ |p.2 0 - p.2 1 + p.2 2 - p.1| ≤ δ}
  have hsub : yeCube 4 T ∩ yhSlab δ ⊆ e ⁻¹' S := by
    intro x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · intro j _
      exact hx1 _ (Set.mem_univ _)
    · have := hx2
      simp only [yhSlab, yeH4, Set.mem_ofPred_eq] at this
      rw [hex]
      show |x 0 - x 1 + x 2 - x 3| ≤ δ
      convert this using 2
      ring
  have hSm : MeasurableSet S := by
    show MeasurableSet ({p : ℝ × (Fin 3 → ℝ) | p.2 ∈ B} ∩ {p | |p.2 0 - p.2 1 + p.2 2 - p.1| ≤ δ})
    refine MeasurableSet.inter ?_ ?_
    · exact (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage measurable_snd
    · exact measurableSet_le (by fun_prop) measurable_const
  have h1 : volume (e ⁻¹' S) = (volume.prod volume) S := hmp.measure_preimage_equiv S
  have h2 : (volume.prod volume) S ≤ ∫⁻ y : Fin 3 → ℝ, B.indicator (fun _ => ENNReal.ofReal (2 * δ)) y := by
    rw [Measure.prod_apply_symm hSm]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      calc volume ((fun t : ℝ => (t, y)) ⁻¹' S)
          ≤ volume (Set.Icc (y 0 - y 1 + y 2 - δ) (y 0 - y 1 + y 2 + δ)) := by
            apply measure_mono
            intro t ht
            have := ht.2
            simp only [abs_le] at this
            constructor <;> linarith [this.1, this.2]
        _ = ENNReal.ofReal (2 * δ) := by
            rw [Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hy]
      have : (fun t : ℝ => (t, y)) ⁻¹' S = ∅ := by
        ext t; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hy h.1
      rw [this]; simp
  have h3 : ∫⁻ y : Fin 3 → ℝ, B.indicator (fun _ => ENNReal.ofReal (2 * δ)) y
      = ENNReal.ofReal (2 * δ) * volume B := by
    rw [lintegral_indicator_const hBm, mul_comm]
  have h4 : volume B = ENNReal.ofReal ((2 * T) ^ 3) := by
    simp only [B, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by linarith)]; congr 2; ring
  calc volume (yeCube 4 T ∩ yhSlab δ) ≤ volume (e ⁻¹' S) := measure_mono hsub
    _ ≤ _ := by
      rw [h1]; refine h2.trans ?_
      rw [h3, h4, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
/-- `2^{-20 n}` is small enough that the slab has volume at most `1` inside the cube `[-T, T]⁴`. -/
private lemma yhDiscard_arith (T : ℝ) (hT : 2 ≤ T) (n : ℕ) (hn : 1 ≤ n) (hTn : T ≤ 2 ^ n) :
    (2 * T) ^ 3 * (2 * (2 : ℝ) ^ (-(20 * (n : ℤ)))) ≤ 1 := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have hz : (2 : ℝ) ^ (-(20 * (n : ℤ))) = ((2 : ℝ) ^ (20 * n))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hz]
  have hT0 : 0 ≤ T := by linarith
  have h1 : (2 * T) ^ 3 ≤ (2 * 2 ^ n) ^ 3 := by gcongr
  have h2 : (2 * (2 : ℝ) ^ n) ^ 3 * (2 * ((2 : ℝ) ^ (20 * n))⁻¹) = 16 * (2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ (20 * n))⁻¹ := by
    rw [mul_pow, ← pow_mul]; ring
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (20 * n))⁻¹ := by positivity
  calc (2 * T) ^ 3 * (2 * ((2 : ℝ) ^ (20 * n))⁻¹)
      ≤ (2 * (2 : ℝ) ^ n) ^ 3 * (2 * ((2 : ℝ) ^ (20 * n))⁻¹) := by gcongr
    _ = 16 * ((2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ (20 * n))⁻¹) := by rw [h2]; ring
    _ ≤ 1 := by
      have : (2 : ℝ) ^ (20 * n) = 2 ^ (3 * n) * 2 ^ (17 * n) := by rw [← pow_add]; congr 1; ring
      have hc : (2 : ℝ) ^ (3 * n) * (((2 : ℝ) ^ (3 * n) * 2 ^ (17 * n))⁻¹) = ((2 : ℝ) ^ (17 * n))⁻¹ := by
        field_simp
      rw [this, hc]
      have h17 : (16 : ℝ) ≤ 2 ^ (17 * n) := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (17 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 16 * ((2 : ℝ) ^ (17 * n))⁻¹ ≤ (2 : ℝ) ^ (17 * n) * ((2 : ℝ) ^ (17 * n))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (by positivity)

theorem yh_discard (f : (Fin 4 → ℝ) → ℂ) (hf2 : MemLp f 2) (L : ℝ) (hL : 0 ≤ L) (T : ℝ) (hT : 2 ≤ T) (n : ℕ)
    (hn : 1 ≤ n) (hTn : T ≤ 2 ^ n) (hfS : ∀ x, x ∉ yeCube 4 T → f x = 0) :
    ∫⁻ lam in yeBox L, ‖yeExt yeEps4 (yhPiece n f none) lam‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal ((2 * L) ^ 3) * (∫⁻ x, ‖yhPiece n f none x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by
  set δ : ℝ := (2 : ℝ) ^ (-(20 * (n : ℤ))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hcube : MeasurableSet (yeCube 4 T) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hSm : MeasurableSet (yeCube 4 T ∩ yhSlab δ) := hcube.inter (yh_slab_measurable δ)
  have hpiece : ∀ x, x ∉ yeCube 4 T ∩ yhSlab δ → yhPiece n f none x = 0 := by
    intro x hx
    simp only [yhPiece]
    by_cases h : x ∈ yhSlab δ
    · rw [Set.indicator_of_mem h]
      exact hfS x (fun hc => hx ⟨hc, h⟩)
    · exact Set.indicator_of_notMem h _
  have hvol : volume (yeCube 4 T ∩ yhSlab δ) ≤ 1 := by
    refine (yh_slab_volume T δ (by linarith) hδ0).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (yhDiscard_arith T hT n hn hTn)
  have h := ya_box_trivial volume (yeF yeEps4) (yh_yeF_continuous _).measurable (yhPiece n f none)
    (yeCube 4 T ∩ yhSlab δ) hSm hpiece (yh_piece_memLp n f hf2 none) L 3 hL (by norm_num)
  refine h.trans ?_
  gcongr
  calc volume (yeCube 4 T ∩ yhSlab δ) * ∫⁻ x, ‖yhPiece n f none x‖ₑ ^ 2
      ≤ 1 * ∫⁻ x, ‖yhPiece n f none x‖ₑ ^ 2 := by gcongr
    _ = _ := one_mul _

end GwExponent.Algebra
