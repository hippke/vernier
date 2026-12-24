-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvRiemann
import GwQ1.MaxTest

/-!
# Nv: orientation averages (`c = cos ι` uniform)

The paper's population average over the inclination is `∫_0^1 g(c) dc` (`GwQ1.popPower`, `GwQ9.popPower`;
the average over `c ∈ [-1, 1]` with density `1/2` equals it for even `g`). Certified Riemann brackets in the
two forms used in the project: the `ℝ≥0∞` lower integral `∫⁻ c in Icc 0 1, ofReal (g c)` (as in
`GwQ1.riemann_lower`, `GwQ9.riemann_upper`) and the interval integral.

Proof plan.
* `orient_ge_left_of_monotoneOn`: `GwQ1.riemann_lower (fun c => ENNReal.ofReal (b c)) b hb (fun _ _ => le_rfl) M hM`.
* `orient_le_right_of_monotoneOn`: `GwQ9.riemann_upper _ b hb hb0 (fun _ _ => le_rfl) M hM`.
* antitone versions: the same proof as GwQ1 `riemann_lower` with the right end point of each cell
  (copy its induction over `K`, `lintegral_union`, `setLIntegral_const`, `Real.volume_Ico`), or apply the
  monotone versions to `c ↦ b (1 - c)` (`MeasureTheory.Measure.map` of the reflection `c ↦ 1 - c`, which
  preserves Lebesgue measure on `Icc 0 1`: `Measure.IsAddLeftInvariant`, `lintegral_comp_...`) and reindex
  the sum `k ↦ M - 1 - k` (`Finset.sum_range_reflect`).
* `integral_symm_of_even`: `intervalIntegral.integral_add_adjacent_intervals` at `0`, and
  `∫_{-1}^0 g = ∫_0^1 g (-c) = ∫_0^1 g` (`intervalIntegral.integral_comp_neg`, `heven`); integrability on
  `[-1, 0]` from `hg` via `IntervalIntegrable.comp_neg` (`neg_zero`, `neg_neg`).
-/

open MeasureTheory Set Finset
open scoped ENNReal

namespace GwPaper.Nv

/-- Reflection `c ↦ 1 - c` preserves the lower integral over `Icc 0 1`. -/
private lemma orient_reflect (g : ℝ → ℝ≥0∞) :
    ∫⁻ c in Icc (0 : ℝ) 1, g (1 - c) = ∫⁻ c in Icc (0 : ℝ) 1, g c := by
  have h : ∀ c : ℝ, (Icc (0 : ℝ) 1).indicator (fun c => g (1 - c)) c =
      (Icc (0 : ℝ) 1).indicator g (1 - c) := by
    intro c
    by_cases hc : c ∈ Icc (0 : ℝ) 1
    · have h1 : 1 - c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [indicator_of_mem hc, indicator_of_mem h1]
    · have h1 : 1 - c ∉ Icc (0 : ℝ) 1 := fun h' => hc ⟨by linarith [h'.2], by linarith [h'.1]⟩
      rw [indicator_of_notMem hc, indicator_of_notMem h1]
  calc ∫⁻ c in Icc (0 : ℝ) 1, g (1 - c)
      = ∫⁻ c, (Icc (0 : ℝ) 1).indicator (fun c => g (1 - c)) c :=
        (lintegral_indicator measurableSet_Icc _).symm
    _ = ∫⁻ c, (Icc (0 : ℝ) 1).indicator g (1 - c) := lintegral_congr fun c => h c
    _ = ∫⁻ c, (Icc (0 : ℝ) 1).indicator g c :=
        lintegral_sub_left_eq_self ((Icc (0 : ℝ) 1).indicator g) 1
    _ = ∫⁻ c in Icc (0 : ℝ) 1, g c := lintegral_indicator measurableSet_Icc _

/-- `b` antitone on `[0,1]` implies `c ↦ b (1 - c)` monotone there. -/
private lemma orient_mono_refl {b : ℝ → ℝ} (hb : AntitoneOn b (Icc 0 1)) :
    MonotoneOn (fun c => b (1 - c)) (Icc 0 1) := by
  intro x hx y hy hxy
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  exact hb hy' hx' (by linarith)

/-- Reindexing `k ↦ M - 1 - k`: the reflected right sum equals the plain right sum. -/
private lemma orient_sum_refl (b : ℝ → ℝ) (M : ℕ) (hM : 0 < M) :
    ∑ k ∈ range M, b (1 - (k : ℝ) / M) = ∑ k ∈ range M, b (((k + 1 : ℕ) : ℝ) / M) := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc ∑ k ∈ range M, b (1 - (k : ℝ) / M)
      = ∑ k ∈ range M, b (((M - 1 - k + 1 : ℕ) : ℝ) / M) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < M := Finset.mem_range.mp hk
        congr 1
        rw [show M - 1 - k + 1 = M - k by omega, Nat.cast_sub hk'.le, sub_div, div_self hMne]
    _ = ∑ k ∈ range M, b (((k + 1 : ℕ) : ℝ) / M) :=
        Finset.sum_range_reflect (fun j => b (((j + 1 : ℕ) : ℝ) / M)) M

/-- Reindexing `k ↦ M - 1 - k`: the reflected sum of the right nodes equals the plain left sum. -/
private lemma orient_sum_refl' (b : ℝ → ℝ) (M : ℕ) (hM : 0 < M) :
    ∑ k ∈ range M, b (1 - ((k + 1 : ℕ) : ℝ) / M) = ∑ k ∈ range M, b ((k : ℝ) / M) := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc ∑ k ∈ range M, b (1 - ((k + 1 : ℕ) : ℝ) / M)
      = ∑ k ∈ range M, b (((M - 1 - k : ℕ) : ℝ) / M) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < M := Finset.mem_range.mp hk
        congr 1
        rw [show M - 1 - k = M - (k + 1) by omega, Nat.cast_sub (show k + 1 ≤ M by omega), sub_div,
          div_self hMne]
    _ = ∑ k ∈ range M, b ((k : ℝ) / M) :=
        Finset.sum_range_reflect (fun j => b ((j : ℝ) / M)) M

theorem orient_ge_left_of_monotoneOn (b : ℝ → ℝ) (hb : MonotoneOn b (Icc 0 1)) (M : ℕ) (hM : 0 < M) :
    ENNReal.ofReal ((∑ k ∈ range M, b ((k : ℕ) / M)) / M) ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) := by
  exact GwQ1.riemann_lower (fun c => ENNReal.ofReal (b c)) b hb (fun _ _ => le_rfl) M hM

theorem orient_le_right_of_monotoneOn (b : ℝ → ℝ) (hb : MonotoneOn b (Icc 0 1))
    (hb0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b c) (M : ℕ) (hM : 0 < M) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ≤ ENNReal.ofReal ((∑ k ∈ range M, b ((k + 1 : ℕ) / M)) / M) := by
  exact GwQ9.riemann_upper (fun c => ENNReal.ofReal (b c)) b hb hb0 (fun _ _ => le_rfl) M hM

theorem orient_ge_right_of_antitoneOn (b : ℝ → ℝ) (hb : AntitoneOn b (Icc 0 1)) (M : ℕ) (hM : 0 < M) :
    ENNReal.ofReal ((∑ k ∈ range M, b ((k + 1 : ℕ) / M)) / M) ≤
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) := by
  have hb' := orient_mono_refl hb
  have h1 : ENNReal.ofReal ((∑ k ∈ range M, b (1 - (k : ℝ) / M)) / M) ≤
      ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b (1 - c)) :=
    GwQ1.riemann_lower (fun c => ENNReal.ofReal (b (1 - c))) (fun c => b (1 - c)) hb' (fun _ _ => le_rfl) M hM
  calc ENNReal.ofReal ((∑ k ∈ range M, b ((k + 1 : ℕ) / M)) / M)
      = ENNReal.ofReal ((∑ k ∈ range M, b (1 - (k : ℝ) / M)) / M) := by
        rw [orient_sum_refl b M hM]
    _ ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b (1 - c)) := h1
    _ = ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) := orient_reflect (fun c => ENNReal.ofReal (b c))

theorem orient_le_left_of_antitoneOn (b : ℝ → ℝ) (hb : AntitoneOn b (Icc 0 1))
    (hb0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b c) (M : ℕ) (hM : 0 < M) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c) ≤ ENNReal.ofReal ((∑ k ∈ range M, b ((k : ℕ) / M)) / M) := by
  have hb' := orient_mono_refl hb
  have hb0' : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b (1 - c) := fun c hc =>
    hb0 (1 - c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h1 : ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b (1 - c)) ≤
      ENNReal.ofReal ((∑ k ∈ range M, b (1 - ((k + 1 : ℕ) : ℝ) / M)) / M) :=
    GwQ9.riemann_upper (fun c => ENNReal.ofReal (b (1 - c))) (fun c => b (1 - c)) hb' hb0'
      (fun _ _ => le_rfl) M hM
  calc ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b c)
      = ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (b (1 - c)) :=
        (orient_reflect (fun c => ENNReal.ofReal (b c))).symm
    _ ≤ ENNReal.ofReal ((∑ k ∈ range M, b (1 - ((k + 1 : ℕ) : ℝ) / M)) / M) := h1
    _ = ENNReal.ofReal ((∑ k ∈ range M, b ((k : ℕ) / M)) / M) := by
        rw [orient_sum_refl' b M hM]

theorem integral_symm_of_even (g : ℝ → ℝ) (heven : ∀ c, g (-c) = g c)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ c in (-1 : ℝ)..1, g c = 2 * ∫ c in (0 : ℝ)..1, g c := by
  have hfun : (fun x : ℝ => g (-x)) = g := funext heven
  have hI1 : IntervalIntegrable g volume (-1) 0 := by
    refine (IntervalIntegrable.iff_comp_neg (f := g) (a := -1) (b := 0)).mpr ?_
    rw [neg_neg, neg_zero, hfun]
    exact hg.symm
  have hsplit : (∫ c in (-1 : ℝ)..0, g c) + (∫ c in (0 : ℝ)..1, g c) = ∫ c in (-1 : ℝ)..1, g c :=
    intervalIntegral.integral_add_adjacent_intervals hI1 hg
  have hA : ∫ c in (-1 : ℝ)..0, g c = ∫ c in (0 : ℝ)..1, g c := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 1)
    simp only [heven, neg_zero] at h
    exact h.symm
  rw [← hsplit, hA]
  ring

end GwPaper.Nv
