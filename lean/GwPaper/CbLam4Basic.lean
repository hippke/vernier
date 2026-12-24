-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CrDefs
import GwQ4.Density

/-!
# Cb: the radial likelihood ratio `Λ₄`

`Lam4 λ y = e^{-λ/2} Σ_j (λ/2)^j (y/2)^j/(j!(j+1)!)` (CrDefs). Facts:
* it is Q4's density ratio `GwQ1.ncx2LR λ = d ncx2_4(λ) / d chi2_4` on `y ≥ 0`
  (so `GwQ1.ncx2_eq_withDensity_chi2` applies);
* non-negative on `y ≥ 0`, jointly continuous in `(λ, y)`;
* `Lam4 λ y ≤ exp(√(λ y))` for `λ, y ≥ 0` (domination in `CbRadialPt`).

## Proof plan
* `cbLam4_summable`: `|term_j| ≤ (|λ y|/4)^j / j!` (since `j!(j+1)! ≥ j!`), `Real.summable_pow_div_factorial`,
  `Summable.of_norm_bounded`.
* `cbLam4_eq_ncx2LR`: unfold `Lam4`, `GwQ1.ncx2LR`, `GwQ1.poisW`; `max y 0 = y`; `Real.coe_toNNReal _ hlam`;
  `← tsum_mul_left`; `tsum_congr`; `field_simp; ring` (`(λ/2)^j (y/2)^j = (λ/2)^j · (y/2)^j`, `exp(-(λ/2))`).
* `cbLam4_nonneg`: `mul_nonneg (exp_pos _).le (tsum_nonneg ...)` — for `λ < 0` the terms `(λ/2)^j` alternate,
  so the statement assumes `0 ≤ λ` as well.
* `cbLam4_continuous`: continuity at each point `p₀`: on the closed ball `‖p - p₀‖ ≤ 1` the terms are bounded by
  `((|λ₀|+1)(|y₀|+1)/4)^j/j!` (summable); `continuousOn_tsum` on that ball, then
  `ContinuousOn.continuousAt` with `Metric.closedBall_mem_nhds`; multiply by the continuous `exp(-(λ/2))`.
* `cbLam4_le_exp`: with `u = √(λ y)/2`, `(λ/2)^j (y/2)^j = u^{2j}`; `j!(j+1)! ≥ (j!)²` and
  `(2j)! ≤ 4^j (j!)²` (`Nat.choose (2j) j ≤ 4^j`: `Nat.choose_le_two_pow`-type bound and
  `Nat.choose_symm_half`/`Nat.centralBinom` API) give `u^{2j}/(j!(j+1)!) ≤ (2u)^{2j}/(2j)!`; sum over `j` is
  `≤ Σ_n (2u)^n/n! = exp(2u)` (`Real.exp_eq_tsum`-type lemma `NormedSpace.exp_eq_tsum_div` or
  `Real.summable_pow_div_factorial` + `tsum_le_tsum` over the injection `j ↦ 2j`,
  `tsum_comp_le_tsum_of_injective`); `exp(-(λ/2)) ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GwPaper.Cr

/-- Termwise bound for the series of `Lam4`. -/
private lemma cblam4_term_le (lam y : ℝ) (j : ℕ) :
    ‖(lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))‖
      ≤ (|lam * y| / 4) ^ j / (j.factorial : ℝ) := by
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hf1 : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  have h1 : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (mul_pos hf h1)]
  have : |lam / 2| ^ j * |y / 2| ^ j = (|lam * y| / 4) ^ j := by
    rw [← mul_pow, abs_div, abs_div, abs_mul, abs_two]; congr 1; ring
  rw [this]
  have hn : 0 ≤ (|lam * y| / 4) ^ j := by positivity
  rw [div_le_div_iff₀ (mul_pos hf h1) hf]
  have : (|lam * y| / 4) ^ j * (j.factorial : ℝ) ≤ (|lam * y| / 4) ^ j * (((j.factorial : ℝ)) * ((j + 1).factorial : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hn
    have h1' : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    nlinarith
  exact this

theorem cbLam4_summable (lam y : ℝ) :
    Summable fun j : ℕ =>
      (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (|lam * y| / 4))
    (fun j => cblam4_term_le lam y j)

theorem cbLam4_eq_ncx2LR {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) :
    Lam4 lam y = GwQ1.ncx2LR lam.toNNReal y := by
  unfold Lam4 GwQ1.ncx2LR
  rw [← tsum_mul_left, Real.coe_toNNReal _ hlam, max_eq_left hy]
  refine tsum_congr fun j => ?_
  unfold GwQ1.poisW
  have h1 : ((j.factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have h2 : (((j + 1).factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

theorem cbLam4_nonneg {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) : 0 ≤ Lam4 lam y := by
  unfold Lam4
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun j => ?_)
  positivity

theorem cbLam4_continuous : Continuous fun p : ℝ × ℝ => Lam4 p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set R : ℝ := max |p₀.1| |p₀.2| + 1 with hR
  have hR1 : |p₀.1| < R := by have := le_max_left |p₀.1| |p₀.2|; linarith
  have hR2 : |p₀.2| < R := by have := le_max_right |p₀.1| |p₀.2|; linarith
  set U : Set (ℝ × ℝ) := {p | |p.1| < R ∧ |p.2| < R} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ | |p.1| < R} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have h2 : IsOpen {p : ℝ × ℝ | |p.2| < R} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    exact h1.inter h2
  have hmem : p₀ ∈ U := ⟨hR1, hR2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => ∑' j : ℕ,
      (p.1 / 2) ^ j * (p.2 / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) U := by
    refine continuousOn_tsum (u := fun j : ℕ => (R * R / 4) ^ j / (j.factorial : ℝ)) (fun j => ?_)
      (Real.summable_pow_div_factorial _) (fun j p hp => ?_)
    · fun_prop
    · refine (cblam4_term_le p.1 p.2 j).trans ?_
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      apply div_le_div_of_nonneg_right _ hf.le
      apply pow_le_pow_left₀ (by positivity)
      rw [abs_mul]
      have : |p.1| * |p.2| ≤ R * R :=
        mul_le_mul hp.1.le hp.2.le (abs_nonneg _) (by linarith [abs_nonneg p₀.1])
      linarith
  have hat := hcont.continuousAt (hUo.mem_nhds hmem)
  unfold Lam4
  exact ((Real.continuous_exp.comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(p.1 / 2))).continuousAt).mul hat

theorem cbLam4_le_exp {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 ≤ y) :
    Lam4 lam y ≤ Real.exp (Real.sqrt (lam * y)) := by
  set u : ℝ := Real.sqrt (lam * y) / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = lam * y / 4 := by
    rw [hu, div_pow, Real.sq_sqrt (mul_nonneg hlam hy)]; norm_num
  have hexp : Real.sqrt (lam * y) = 2 * u := by rw [hu]; ring
  have hterm : ∀ j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
      ≤ (2 * u) ^ (2 * j) / ((2 * j).factorial : ℝ) := by
    intro j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have h1 : (0 : ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hnat : (2 * j).factorial ≤ 4 ^ j * (j.factorial * (j + 1).factorial) := by
      have hc : (2 * j).factorial = Nat.centralBinom j * (j.factorial * j.factorial) := by
        have := Nat.add_choose_mul_factorial_mul_factorial j j
        rw [Nat.centralBinom_eq_two_mul_choose]
        rw [← two_mul] at this
        nlinarith [this]
      rw [hc]
      calc Nat.centralBinom j * (j.factorial * j.factorial)
          ≤ 4 ^ j * (j.factorial * j.factorial) :=
            Nat.mul_le_mul_right _ (Nat.centralBinom_le_four_pow j)
        _ ≤ 4 ^ j * (j.factorial * (j + 1).factorial) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_succ j))
    have hreal : ((2 * j).factorial : ℝ) ≤ 4 ^ j * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by
      exact_mod_cast hnat
    have hL : (lam / 2) ^ j * (y / 2) ^ j = (u ^ 2) ^ j := by
      rw [hu2, ← mul_pow]; congr 1; ring
    have hR : (2 * u) ^ (2 * j) = 4 ^ j * (u ^ 2) ^ j := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    rw [hL, hR, div_le_div_iff₀ (mul_pos hf h1) h2]
    have hp : 0 ≤ (u ^ 2) ^ j := by positivity
    calc (u ^ 2) ^ j * ((2 * j).factorial : ℝ)
        ≤ (u ^ 2) ^ j * (4 ^ j * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hreal hp
      _ = 4 ^ j * (u ^ 2) ^ j * ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) := by ring
  have hsumE : Summable fun n : ℕ => (2 * u) ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  have hexpS : Real.exp (2 * u) = ∑' n : ℕ, (2 * u) ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun a b h => by simpa using h
  have hsum1 : ∑' j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
      ≤ ∑' j : ℕ, (2 * u) ^ (2 * j) / ((2 * j).factorial : ℝ) :=
    Summable.tsum_le_tsum hterm (cbLam4_summable lam y) (hsumE.comp_injective hinj)
  have hsum2 : ∑' j : ℕ, (2 * u) ^ (2 * j) / ((2 * j).factorial : ℝ)
      ≤ ∑' n : ℕ, (2 * u) ^ n / (n.factorial : ℝ) :=
    (hsumE.comp_injective hinj).tsum_le_tsum_of_inj (fun j => 2 * j) hinj
      (fun n _ => by positivity) (fun _ => le_rfl) hsumE
  have hE : Real.exp (-(lam / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hnn : 0 ≤ ∑' j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) :=
    tsum_nonneg fun j => by positivity
  unfold Lam4
  rw [hexp, hexpS]
  calc Real.exp (-(lam / 2)) * ∑' j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
      ≤ 1 * ∑' j : ℕ, (lam / 2) ^ j * (y / 2) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hE hnn
    _ ≤ _ := by rw [one_mul]; exact hsum1.trans hsum2

end GwPaper.Cr
