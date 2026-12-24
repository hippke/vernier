-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmAvgPoly

/-!
# PmMismAvg: second-order expansion of the average of `e^{iεψ}`

For continuous real `ψ` with `|ψ| ≤ M` on `[a, b]` (`a < b`) and `|ε| M ≤ 1`:
`|avg e^{iεψ} - (1 + iε avg ψ - ε²/2 avg ψ²)| ≤ |ε|³ M³`.

Proof plan:
* Pointwise: for real `y` with `|y| ≤ 1`, `‖exp(i y) - (1 + i y - y²/2)‖ ≤ |y|³` from `Complex.exp_bound` with `n = 3`
  (`‖x‖ ≤ 1 → ‖exp x - Σ_{m<3} x^m/m!‖ ≤ ‖x‖^3 * (4 / (6 * 3))`; `Finset.sum_range_succ`, `(i y)² = -y²`, `‖i y‖ = |y|`),
  and `4/18 ≤ 1`. Apply with `y = ε ψ(t)`: `|ε ψ(t)| ≤ |ε| M ≤ 1`.
* Integrate: `(b-a)·(avg e^{iεψ} - (1 + iεA - ε²B/2)) = ∫_a^b (e^{iεψ} - (1 + iεψ - ε²ψ²/2))` with `A = avg ψ`, `B = avg ψ²`
  (`intervalIntegral.integral_sub`, `integral_add`, `integral_const`, `intervalIntegral.integral_ofReal`, `integral_const_mul`;
  integrability from continuity: `Continuous.intervalIntegrable`).
* `intervalIntegral.norm_integral_le_of_norm_le_const` gives `≤ |ε|³M³ |b - a|`; divide by `b - a > 0`.

Helper lemmas: `private` or prefix `pmMismAvg_`.
-/

open Real MeasureTheory

noncomputable section

namespace GwPaper.Pm

private lemma pmMismAvg_pt (y : ℝ) (hy : |y| ≤ 1) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - (1 + Complex.I * (y : ℂ) - (y : ℂ) ^ 2 / 2)‖ ≤ |y| ^ 3 := by
  have hx : ‖Complex.I * (y : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real] using hy
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, (Complex.I * (y : ℂ)) ^ m / (m.factorial : ℂ)
      = 1 + Complex.I * (y : ℂ) - (y : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
    ring
  rw [hs] at h
  have hn : ‖Complex.I * (y : ℂ)‖ = |y| := by simp [Complex.norm_real]
  rw [hn] at h
  have h0 : (0:ℝ) ≤ |y| ^ 3 := by positivity
  calc _ ≤ |y| ^ 3 * ((3:ℕ).succ / ((Nat.factorial 3) * (3:ℕ))) := h
    _ ≤ |y| ^ 3 * 1 := by
        apply mul_le_mul_of_nonneg_left _ h0
        norm_num [Nat.factorial]
    _ = |y| ^ 3 := by ring

theorem avg_cexp_taylor {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc a b, |ψ t| ≤ M) {ε : ℝ} (hεM : |ε| * M ≤ 1) :
    ‖(∫ t in a..b, Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ))) / ((b - a : ℝ) : ℂ)
        - (1 + Complex.I * (ε : ℂ) * (avg a b ψ : ℂ) - (ε : ℂ) ^ 2 / 2 * (avg a b (fun t => ψ t ^ 2) : ℂ))‖
      ≤ |ε| ^ 3 * M ^ 3 := by
  have hba : (0:ℝ) < b - a := sub_pos.mpr hab
  have hbaC : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hba.ne'
  set g : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ))
    - (1 + Complex.I * ((ε * ψ t : ℝ) : ℂ) - ((ε * ψ t : ℝ) : ℂ) ^ 2 / 2) with hg
  have hc1 : Continuous fun t => Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ)) := by fun_prop
  have hc2 : Continuous fun t => ((ψ t : ℝ) : ℂ) := by fun_prop
  have hc3 : Continuous fun t => (((ψ t) ^ 2 : ℝ) : ℂ) := by fun_prop
  have hi1 := hc1.intervalIntegrable (μ := volume) a b
  have hi2 := hc2.intervalIntegrable (μ := volume) a b
  have hi3 := hc3.intervalIntegrable (μ := volume) a b
  have hi0 : IntervalIntegrable (fun _ : ℝ => (1:ℂ)) volume a b := intervalIntegrable_const
  have hIg : ∫ t in a..b, g t = (∫ t in a..b, Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ)))
      - (((b - a : ℝ) : ℂ) + Complex.I * (ε : ℂ) * ((∫ t in a..b, ψ t : ℝ) : ℂ)
        - (ε : ℂ) ^ 2 / 2 * ((∫ t in a..b, (ψ t) ^ 2 : ℝ) : ℂ)) := by
    have e : ∀ t, g t = Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ))
        - (1 + (Complex.I * (ε : ℂ)) * ((ψ t : ℝ) : ℂ) - ((ε : ℂ) ^ 2 / 2) * (((ψ t) ^ 2 : ℝ) : ℂ)) := by
      intro t; simp only [hg]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub hi1, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    · simp
    · exact hi0
    · exact hi2.const_mul _
    · exact hi0.add (hi2.const_mul _)
    · exact hi3.const_mul _
    · exact (hi0.add (hi2.const_mul _)).sub (hi3.const_mul _)
  have hE : (∫ t in a..b, Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ))) / ((b - a : ℝ) : ℂ)
        - (1 + Complex.I * (ε : ℂ) * (avg a b ψ : ℂ) - (ε : ℂ) ^ 2 / 2 * (avg a b (fun t => ψ t ^ 2) : ℂ))
      = (∫ t in a..b, g t) / ((b - a : ℝ) : ℂ) := by
    rw [hIg]
    simp only [avg]
    push_cast
    have hbaC' : (b : ℂ) - (a : ℂ) ≠ 0 := by simpa using hbaC
    field_simp
  rw [hE, norm_div, Complex.norm_real, Real.norm_of_nonneg hba.le, div_le_iff₀ hba]
  have hb : ∀ t ∈ Set.uIoc a b, ‖g t‖ ≤ |ε| ^ 3 * M ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le hab.le] at ht
    have hψt := hM t ⟨ht.1.le, ht.2⟩
    have hy : |ε * ψ t| ≤ 1 := by
      rw [abs_mul]
      calc |ε| * |ψ t| ≤ |ε| * M := mul_le_mul_of_nonneg_left hψt (abs_nonneg _)
        _ ≤ 1 := hεM
    have := pmMismAvg_pt _ hy
    have e2 : ((ε * ψ t : ℝ) : ℂ) ^ 2 / 2 = ((ε * ψ t : ℝ) : ℂ) ^ 2 / 2 := rfl
    refine le_trans this ?_
    rw [abs_mul, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg _) hψt 3
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_pos hba] at this
  linarith

end GwPaper.Pm
