-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ6.Mono
import GwQ2.Numbers

/-!
# Q6 (a), corollary: `D90 < 145.43` in Q2's model

`q2_D145_43_quant` is Q2's `q2_D145_43` with a quantitative power bound (`< 0.89995`; the same
certificate gives power `≤ 0.899944381434604 + 3·10⁻¹⁰`) and with the hypotheses `hΛi`, `hΛ1`
discharged by Q4's `lamPop_integrable`, `lamPop_integral`. With the depth monotonicity of
`Mono.lean`: for every `D' ≥ 145.43`, every test of size `≤ 0.01` has population power
`< 0.89995 < 0.9`, and `bestPower nCells D' (1/100) ≤ 0.89995 < 0.9` (`q2_D90_lt`). The remaining
hypotheses are exactly Q2's arb certificate facts (generated verbatim from `q2_D145_43` by
`tools/mk_corollary.py`).
-/

open MeasureTheory ProbabilityTheory Real Finset TauCeti
open scoped ENNReal

noncomputable section

namespace GwQ2

/-- **Q2 at `D = 145.43`, quantitative.** Every test of size `≤ 0.01` has population power
`< 0.89995` (certificate hypotheses of `q2_D145_43`, minus `hΛi`, `hΛ1`). -/
theorem q2_D145_43_quant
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
        < 89995 / 100000 := by
  have hΛi := GwQ1.lamPop_integrable (14543 / 100)
  have hΛ1 := GwQ1.lamPop_integral (14543 / 100)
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
    (1 / 100) (89995 / 100000) ?_ ?_
  · have h1 := hexp_lo.trans hk
    have h2 : (1 : ℝ) / 100 ≤ 100000004201919 / 10000000000000000 - 3 / 10 ^ 10 := by norm_num
    linarith
  · generalize hS : b 0 + ∑ i ∈ range 21528, (b (i + 1) - b i) * SF (i + 1) = S at hAB ⊢
    refine lt_of_le_of_lt (add_le_add hAB (le_trans (exp_le_of_le_neg (k := 22) ?_) hk)) ?_
    · norm_num [nCells]
    · norm_num

end GwQ2

namespace GwQ6

open GwQ2

/-- **`D90 < 145.43`.** Under Q2's certificate hypotheses at `D = 145.43` (the arb facts of
`q2_D145_43`), for every depth `D' ≥ 145.43` every test of size `≤ 0.01` has population power
`< 0.9`, and the best population power at size `0.01` is `≤ 0.89995 < 0.9`. -/
theorem q2_D90_lt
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
    ∀ D' : ℝ, 14543 / 100 ≤ D' →
      (∀ ψ : (Fin nCells → ℝ) → ℝ, IsStatisticalTest ψ →
        ∫ ω, ψ ω ∂nullLaw nCells chi4 ≤ 1 / 100 →
        ∫ ω, ψ ω ∂altLaw nCells chi4 (Qpop D') < 9 / 10) ∧
      bestPower nCells D' (1 / 100) ≤ 89995 / 100000 := by
  intro D' hD'
  have hq := q2_D145_43_quant ystar bΛ hbΛ0 hbΛ hElo hEup Wlo Wup hWlom hWupm hWlo hWup0 hWup hsLo
    yg Vup b SF hyg hVup hΛV hb hbK hbm hSF hAB
  have hle : ∀ ψ : (Fin nCells → ℝ) → ℝ, IsStatisticalTest ψ →
      ∫ ω, ψ ω ∂nullLaw nCells chi4 ≤ 1 / 100 →
      ∫ ω, ψ ω ∂altLaw nCells chi4 (Qpop D') ≤ 89995 / 100000 :=
    power_bound_mono (by norm_num) hD' fun ψ hψ hs => (hq ψ hψ hs).le
  refine ⟨fun ψ hψ hs => lt_of_le_of_lt (hle ψ hψ hs) (by norm_num), ?_⟩
  apply csSup_le
  · refine ⟨_, fun _ => 0, IsStatisticalTest.const ⟨le_rfl, zero_le_one⟩, ?_, rfl⟩
    simp
  · rintro β ⟨ψ, hψ, hsize, rfl⟩
    exact hle ψ hψ hsize

end GwQ6
