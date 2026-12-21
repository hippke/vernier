-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q2 : the concrete model at D = 145.6 and the certified numbers.
`lamPop D` is the population likelihood ratio of one cell in Poisson-mixture form,
`chi4` the null law, `n = 41177·10^18`. The numerals below come from
`data/final_728_5_n23.json` (arb, outward-rounded decimals).
-/
import Mathlib
import GwQ2.Model
import GwQ2.Chi4

noncomputable section

namespace GwQ2

open MeasureTheory ProbabilityTheory Real Finset TauCeti

/-- Orientation factor `g(c) = ((1 + c²)²/4 + c²)/0.8` (mean 1 over `c ~ U(0,1)`). -/
def gOrient (c : ℝ) : ℝ := ((1 + c ^ 2) ^ 2 / 4 + c ^ 2) / (4 / 5)

/-- Mean noncentrality at depth `D`: `R(D) = 0.16·2·0.75·T/D²`, `T = 365·86400 s`. -/
def Rdepth (D : ℝ) : ℝ := 6 / 25 * 31536000 / D ^ 2

/-- Population Poisson weights `w_j = ∫₀¹ Pois(j; R g(c)/2) dc`. -/
def wPois (D : ℝ) (j : ℕ) : ℝ :=
  ∫ c in (0 : ℝ)..1, exp (-(Rdepth D * gOrient c / 2)) * (Rdepth D * gOrient c / 2) ^ j /
    (j.factorial : ℝ)

/-- Population likelihood ratio of one cell, `Λ(y) = ∑_j w_j (y/2)^j/(j+1)!` (for `y ≥ 0`; the
value at `y < 0` is irrelevant since `chi4` has no mass there). -/
def lamPop (D : ℝ) (y : ℝ) : ℝ :=
  ∑' j : ℕ, wPois D j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)

lemma wPois_nonneg (D : ℝ) (j : ℕ) : 0 ≤ wPois D j := by
  unfold wPois
  refine intervalIntegral.integral_nonneg (by norm_num) fun c _ => ?_
  have hg : 0 ≤ gOrient c := by unfold gOrient; positivity
  have hR : 0 ≤ Rdepth D := by unfold Rdepth; positivity
  have : 0 ≤ Rdepth D * gOrient c / 2 := by positivity
  positivity

lemma lamPop_nonneg (D y : ℝ) : 0 ≤ lamPop D y :=
  tsum_nonneg fun j => by
    have := wPois_nonneg D j
    have : 0 ≤ max y 0 := le_max_right _ _
    positivity

lemma wPois_le_one (D : ℝ) (j : ℕ) : wPois D j ≤ 1 := by
  have hcont : Continuous fun c : ℝ => exp (-(Rdepth D * gOrient c / 2)) *
      (Rdepth D * gOrient c / 2) ^ j / (j.factorial : ℝ) := by
    unfold gOrient; fun_prop
  have hR : 0 ≤ Rdepth D := by unfold Rdepth; positivity
  unfold wPois
  calc (∫ c in (0 : ℝ)..1, exp (-(Rdepth D * gOrient c / 2)) * (Rdepth D * gOrient c / 2) ^ j /
        (j.factorial : ℝ)) ≤ ∫ _c in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun c _ => ?_
        have hg : 0 ≤ gOrient c := by unfold gOrient; positivity
        have hμ : 0 ≤ Rdepth D * gOrient c / 2 := by positivity
        have h1 := Real.pow_div_factorial_le_exp _ hμ j
        calc exp (-(Rdepth D * gOrient c / 2)) * (Rdepth D * gOrient c / 2) ^ j /
              (j.factorial : ℝ)
            = exp (-(Rdepth D * gOrient c / 2)) *
                ((Rdepth D * gOrient c / 2) ^ j / (j.factorial : ℝ)) := by ring
          _ ≤ exp (-(Rdepth D * gOrient c / 2)) * exp (Rdepth D * gOrient c / 2) :=
              mul_le_mul_of_nonneg_left h1 (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
    _ = 1 := by simp

lemma lamPop_summable (D y : ℝ) :
    Summable fun j : ℕ => wPois D j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ) := by
  have ht : 0 ≤ max y 0 / 2 := by have := le_max_right y 0; positivity
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    (Real.summable_pow_div_factorial (max y 0 / 2))
  · have := wPois_nonneg D j; positivity
  · have hw := wPois_le_one D j
    have hw0 := wPois_nonneg D j
    have hf : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    have hfp : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hp : 0 ≤ (max y 0 / 2) ^ j := pow_nonneg ht j
    calc wPois D j * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ)
        ≤ 1 * (max y 0 / 2) ^ j / ((j + 1).factorial : ℝ) := by gcongr
      _ ≤ (max y 0 / 2) ^ j / (j.factorial : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_left hp hfp hf

/-- `Λ` is non-decreasing (positive series coefficients). -/
lemma lamPop_mono (D : ℝ) : Monotone (lamPop D) := by
  intro y y' hyy
  unfold lamPop
  refine (lamPop_summable D y).tsum_le_tsum (fun j => ?_) (lamPop_summable D y')
  have h0 : 0 ≤ max y 0 / 2 := by have := le_max_right y 0; positivity
  have h1 : max y 0 / 2 ≤ max y' 0 / 2 := by gcongr
  have := wPois_nonneg D j
  gcongr

lemma lamPop_measurable (D : ℝ) : Measurable (lamPop D) := (lamPop_mono D).measurable

/-- `exp t ≤ (1/2.7182818283)^k` whenever `t ≤ -k` (Mathlib's `exp 1 > 2.7182818283`). -/
lemma exp_le_of_le_neg {t : ℝ} {k : ℕ} (ht : t ≤ -(k : ℝ)) :
    exp t ≤ (1 / 2.7182818283) ^ k := by
  have h1 : exp (-1) ≤ 1 / 2.7182818283 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) exp_one_gt_d9.le
  calc exp t ≤ exp (-(k : ℝ)) := exp_le_exp.2 ht
    _ = exp (-1) ^ k := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ (1 / 2.7182818283) ^ k := pow_le_pow_left₀ (exp_pos _).le h1 k

/-- Number of independent cells, `N = 4.1177·10^22`. -/
abbrev nCells : ℕ := 41177 * 10 ^ 18

/-- **Q2: no test reaches D90 = 145.6.** In the independent-cell `χ²₄` model with `N = 4.1177·10^22`
cells and the population alternative at depth `D = 145.6` (uniform planted cell, orientation
prior `g`), every test of size at most `0.01` has population-averaged power below `0.9`.
The hypotheses are the certificate facts (arb, `data/final_728_5_n23.json`): analytic facts on `Λ`,
the rounding tables `Wlo`, `Wup`, the Chernoff log-MGF bounds, the compound-law tail values
`sLo`, `b k` and the planted survival bounds `SF k`, with the aggregated Abel sum. Lean checks the final
arithmetic, including the two Chernoff exponentials. -/
theorem q2_D145_6
    (hΛi : Integrable (lamPop (728 / 5)) chi4)
    (hΛ1 : ∫ y, lamPop (728 / 5) y ∂chi4 = 1)
    (ystar bΛ : ℝ) (hbΛ0 : 0 ≤ bΛ) (hbΛ : lamPop (728 / 5) ystar ≤ bΛ)
    (hElo : ∫ y, (exp (-(1325223 / 500000000000000000000000) * lowPart (lamPop (728 / 5)) ystar y)
        - 1 - (-(1325223 / 500000000000000000000000)) * lowPart (lamPop (728 / 5)) ystar y) ∂chi4
        ≤ 545223579053079 / 1000000000000000000000000000000000000)
    (hEup : ∫ y, (exp ((517221 / 200000000000000000000000) * lowPart (lamPop (728 / 5)) ystar y)
        - 1 - (517221 / 200000000000000000000000) * lowPart (lamPop (728 / 5)) ystar y) ∂chi4
        ≤ 544756700014871 / 1000000000000000000000000000000000000)
    (Wlo Wup : ℝ → ℝ) (hWlom : Measurable Wlo) (hWupm : Measurable Wup)
    (hWlo : ∀ y, 2 ^ 53 * Wlo y ≤ lamPop (728 / 5) y - lowPart (lamPop (728 / 5)) ystar y)
    (hWup0 : ∀ y, 0 ≤ 2 ^ 53 * Wup y)
    (hWup : ∀ y, lamPop (728 / 5) y - lowPart (lamPop (728 / 5)) ystar y ≤ 2 ^ 53 * Wup y ∨
      4147394 * 2 ^ 53 - 17567518210568421376 ≤ 2 ^ 53 * Wup y)
    (hsLo : 100000024830987 / 10000000000000000 ≤ (nullLaw nCells chi4).real
      {ω | 4147394 * 2 ^ 53 + 17355568217775734784 ≤ ∑ i, 2 ^ 53 * Wlo (ω i)})
    (yg Vup b SF : ℕ → ℝ) (hyg : Monotone yg) (hVup : Monotone Vup)
    (hΛV : ∀ k < 21528, lamPop (728 / 5) (yg (k + 1)) ≤ Vup k)
    (hb : ∀ u : Fin nCells, ∀ k < 21528, (nullLaw nCells chi4).real
      {ω | 4147394 * 2 ^ 53 - 17567518210568421376 - Vup k ≤ ∑ j ∈ univ.erase u, 2 ^ 53 * Wup (ω j)}
        ≤ b k)
    (hbK : b 21528 = 1) (hbm : ∀ i < 21528, b i ≤ b (i + 1))
    (hSF : ∀ i < 21528,
      ∫ y, (if yg (i + 1) ≤ y then (1 : ℝ) else 0) * lamPop (728 / 5) y ∂chi4 ≤ SF (i + 1))
    (hAB : b 0 + ∑ i ∈ range 21528, (b (i + 1) - b i) * SF (i + 1) ≤ 89879368411071 / 100000000000000) :
    ∀ ψ : (Fin nCells → ℝ) → ℝ, IsStatisticalTest ψ → ∫ ω, ψ ω ∂nullLaw nCells chi4 ≤ 1 / 100 →
      ∫ ω, ψ ω ∂altLaw nCells chi4 (chi4.withDensity fun y => ENNReal.ofReal (lamPop (728 / 5) y))
        < 9 / 10 := by
  have hexp_lo := exp_le_of_le_neg (k := 22)
    (t := -(1325223 / 500000000000000000000000) * 17355568217775734784 +
      ((nCells : ℕ) : ℝ) * (545223579053079 / 1000000000000000000000000000000000000))
    (by norm_num [nCells])
  have hk : ((1 : ℝ) / 2.7182818283) ^ 22 ≤ 3 / 10 ^ 10 := by norm_num
  have hmono := lamPop_mono (728 / 5)
  refine q2_product (n := nCells) (by norm_num [nCells]) chi4 (lamPop (728 / 5))
    (lamPop_measurable _) (lamPop_nonneg _) hΛi hΛ1 ystar bΛ hbΛ0
    (fun y hy => (hmono hy.le).trans hbΛ) _ _ _ _ (by norm_num) (by norm_num) hElo hEup
    (2 ^ 53) (4147394 * 2 ^ 53) 17355568217775734784 17567518210568421376 (by positivity)
    Wlo Wup hWlom hWupm hWlo hWup0 hWup _ hsLo 21528 yg Vup b SF hyg hVup
    (fun k hk y hy => (hmono hy.le).trans (hΛV k hk)) hb hbK hbm hSF
    (1 / 100) (9 / 10) ?_ ?_
  · have h1 := hexp_lo.trans hk
    have h2 : (1 : ℝ) / 100 ≤ 100000024830987 / 10000000000000000 - 3 / 10 ^ 10 := by norm_num
    linarith
  · generalize hS : b 0 + ∑ i ∈ range 21528, (b (i + 1) - b i) * SF (i + 1) = S at hAB ⊢
    refine lt_of_le_of_lt (add_le_add hAB (le_trans (exp_le_of_le_neg (k := 22) ?_) hk)) ?_
    · norm_num [nCells]
    · norm_num

/-- **Q2: no test reaches D90 = 145.43.** In the independent-cell `χ²₄` model with `N = 4.1177·10^22`
cells and the population alternative at depth `D = 145.43` (uniform planted cell, orientation
prior `g`), every test of size at most `0.01` has population-averaged power below `0.9`.
The hypotheses are the certificate facts (arb, `data/final_14543_100_n22.json`): analytic facts on `Λ`,
the rounding tables `Wlo`, `Wup`, the Chernoff log-MGF bounds, the compound-law tail values
`sLo`, `b k` and the planted survival bounds `SF k`, with the aggregated Abel sum. Lean checks the final
arithmetic, including the two Chernoff exponentials. -/
theorem q2_D145_43
    (hΛi : Integrable (lamPop (14543 / 100)) chi4)
    (hΛ1 : ∫ y, lamPop (14543 / 100) y ∂chi4 = 1)
    (ystar bΛ : ℝ) (hbΛ0 : 0 ≤ bΛ) (hbΛ : lamPop (14543 / 100) ystar ≤ bΛ)
    (hElo : ∫ y, (exp (-(2694771 / 1000000000000000000000000) * lowPart (lamPop (14543 / 100)) ystar y)
        - 1 - (-(2694771 / 1000000000000000000000000)) * lowPart (lamPop (14543 / 100)) ystar y) ∂chi4
        ≤ 17037731746897 / 31250000000000000000000000000000000)
    (hEup : ∫ y, (exp ((658271 / 250000000000000000000000) * lowPart (lamPop (14543 / 100)) ystar y)
        - 1 - (658271 / 250000000000000000000000) * lowPart (lamPop (14543 / 100)) ystar y) ∂chi4
        ≤ 546339167772477 / 1000000000000000000000000000000000000)
    (Wlo Wup : ℝ → ℝ) (hWlom : Measurable Wlo) (hWupm : Measurable Wup)
    (hWlo : ∀ y, 2 ^ 54 * Wlo y ≤ lamPop (14543 / 100) y - lowPart (lamPop (14543 / 100)) ystar y)
    (hWup0 : ∀ y, 0 ≤ 2 ^ 54 * Wup y)
    (hWup : ∀ y, lamPop (14543 / 100) y - lowPart (lamPop (14543 / 100)) ystar y ≤ 2 ^ 54 * Wup y ∨
      2063729 * 2 ^ 54 - 17278828915774124032 ≤ 2 ^ 54 * Wup y)
    (hsLo : 100000004201919 / 10000000000000000 ≤ (nullLaw nCells chi4).real
      {ω | 2063729 * 2 ^ 54 + 17070098449459924992 ≤ ∑ i, 2 ^ 54 * Wlo (ω i)})
    (yg Vup b SF : ℕ → ℝ) (hyg : Monotone yg) (hVup : Monotone Vup)
    (hΛV : ∀ k < 21528, lamPop (14543 / 100) (yg (k + 1)) ≤ Vup k)
    (hb : ∀ u : Fin nCells, ∀ k < 21528, (nullLaw nCells chi4).real
      {ω | 2063729 * 2 ^ 54 - 17278828915774124032 - Vup k ≤ ∑ j ∈ univ.erase u, 2 ^ 54 * Wup (ω j)}
        ≤ b k)
    (hbK : b 21528 = 1) (hbm : ∀ i < 21528, b i ≤ b (i + 1))
    (hSF : ∀ i < 21528,
      ∫ y, (if yg (i + 1) ≤ y then (1 : ℝ) else 0) * lamPop (14543 / 100) y ∂chi4 ≤ SF (i + 1))
    (hAB : b 0 + ∑ i ∈ range 21528, (b (i + 1) - b i) * SF (i + 1) ≤ 224986095358651 / 250000000000000) :
    ∀ ψ : (Fin nCells → ℝ) → ℝ, IsStatisticalTest ψ → ∫ ω, ψ ω ∂nullLaw nCells chi4 ≤ 1 / 100 →
      ∫ ω, ψ ω ∂altLaw nCells chi4 (chi4.withDensity fun y => ENNReal.ofReal (lamPop (14543 / 100) y))
        < 9 / 10 := by
  have hexp_lo := exp_le_of_le_neg (k := 22)
    (t := -(2694771 / 1000000000000000000000000) * 17070098449459924992 +
      ((nCells : ℕ) : ℝ) * (17037731746897 / 31250000000000000000000000000000000))
    (by norm_num [nCells])
  have hk : ((1 : ℝ) / 2.7182818283) ^ 22 ≤ 3 / 10 ^ 10 := by norm_num
  have hmono := lamPop_mono (14543 / 100)
  refine q2_product (n := nCells) (by norm_num [nCells]) chi4 (lamPop (14543 / 100))
    (lamPop_measurable _) (lamPop_nonneg _) hΛi hΛ1 ystar bΛ hbΛ0
    (fun y hy => (hmono hy.le).trans hbΛ) _ _ _ _ (by norm_num) (by norm_num) hElo hEup
    (2 ^ 54) (2063729 * 2 ^ 54) 17070098449459924992 17278828915774124032 (by positivity)
    Wlo Wup hWlom hWupm hWlo hWup0 hWup _ hsLo 21528 yg Vup b SF hyg hVup
    (fun k hk y hy => (hmono hy.le).trans (hΛV k hk)) hb hbK hbm hSF
    (1 / 100) (9 / 10) ?_ ?_
  · have h1 := hexp_lo.trans hk
    have h2 : (1 : ℝ) / 100 ≤ 100000004201919 / 10000000000000000 - 3 / 10 ^ 10 := by norm_num
    linarith
  · generalize hS : b 0 + ∑ i ∈ range 21528, (b (i + 1) - b i) * SF (i + 1) = S at hAB ⊢
    refine lt_of_le_of_lt (add_le_add hAB (le_trans (exp_le_of_le_neg (k := 22) ?_) hk)) ?_
    · norm_num [nCells]
    · norm_num

end GwQ2
