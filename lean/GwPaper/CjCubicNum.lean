-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# CjCubicNum: the scalar inequality behind `c ≥ 9 ⇒ |G| ≤ 0.832` (package)

For `c ≥ 9` and every `σ ≥ 0` there are `d₁, d₂` with the hypotheses of `cj_cubic_neg` and `d₁ + min(σ, d₂) ≤ 43/50`.
Reduce to `c = 9` (the hypotheses are monotone in `c`). True maximum of the optimal `d₁ + min(σ, d₂)` at `c = 9`:
`0.8317` at `σ = 3^{1/3}/3 ≈ 0.4807` (where `σ = d₂`), i.e. the U6 constant `2(δ₁ + min(s, δ₂)) ≈ 4.99` divided by
`2(3c)^{1/3} = 6` (mpmath 50 digits, margin 3.3 %).
Plan: cells `σ ∈ [σ_i, σ_{i+1}]` (rational grid: width 1/100 on `[0, 1]`, 1/20 on `[1, 3]` (140 cells; with width 1/20 near `σ = 0.48` one cell gives 0.8605 > 0.86)
`(σ_i, d₁ᵢ, d₂ᵢ)`): take `d₁ = d₁ᵢ` with `9 d₁ᵢ²(d₁ᵢ + 3σ_i) ≥ 2` (valid for all `σ ≥ σ_i`) and `d₂ = d₂ᵢ` with
`d₂ᵢ ≤ σ_i`, `9 d₂ᵢ²(3σ_i - d₂ᵢ) ≥ 2` (valid for `σ ≥ σ_i`), or `d₂ = σ_{i+1}` (then `σ ≤ d₂`) on the cells
`σ_{i+1} ≤ 0.48`; each cell is one `norm_num` check `d₁ᵢ + min(σ_{i+1}, d₂ᵢ) ≤ 43/50`. For `σ ≥ 3`:
`d₁ = d₂ = 1/3` (`9·(1/9)(1/3 + 3σ) ≥ 2`, `9·(1/9)(3σ - 1/3) ≥ 2`),
sum `2/3`. Also `cj_cubic_num_pos`: `d₀ = 61/100`, `9·0.226981 ≥ 2`.
`interval_cases`-free: write the cell list as an explicit `Finset`/`List` and `decide`-free `norm_num` per cell
(`fin_cases` over `Fin 40`), or a monotone argument with 40 `rcases` branches.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cjcn_cell (c σ s s' d1 d2 : ℝ) (hc : 9 ≤ c) (hs : s ≤ σ) (hs' : σ ≤ s')
    (hd1 : 0 ≤ d1) (h1 : 2 ≤ 9 * (d1 ^ 2 * (d1 + 3 * s)))
    (h2 : s' ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ s ∧ 2 ≤ 9 * (d2 ^ 2 * (3 * s - d2))))
    (h3 : d1 + min s' d2 ≤ 43 / 50) (hσ : 0 ≤ σ) :
    ∃ d1 d2 : ℝ, 0 ≤ d1 ∧ 2 ≤ c * d1 ^ 2 * (d1 + 3 * σ) ∧
      (σ ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ σ ∧ 2 ≤ c * d2 ^ 2 * (3 * σ - d2))) ∧ d1 + min σ d2 ≤ 43 / 50 := by
  refine ⟨d1, d2, hd1, ?_, ?_, ?_⟩
  · have hsq : 0 ≤ d1 ^ 2 := sq_nonneg _
    have hA : d1 ^ 2 * (d1 + 3 * s) ≤ d1 ^ 2 * (d1 + 3 * σ) :=
      mul_le_mul_of_nonneg_left (by linarith) hsq
    have hB : 0 ≤ d1 ^ 2 * (d1 + 3 * σ) := mul_nonneg hsq (by linarith)
    nlinarith
  · rcases h2 with h | ⟨h0, hds, h4⟩
    · exact Or.inl (le_trans hs' h)
    · refine Or.inr ⟨h0, le_trans hds hs, ?_⟩
      have hsq : 0 ≤ d2 ^ 2 := sq_nonneg _
      have hA : d2 ^ 2 * (3 * s - d2) ≤ d2 ^ 2 * (3 * σ - d2) :=
        mul_le_mul_of_nonneg_left (by linarith) hsq
      have hB : 0 ≤ d2 ^ 2 * (3 * σ - d2) := mul_nonneg hsq (by linarith [le_trans hds hs])
      nlinarith
  · have : min σ d2 ≤ min s' d2 := min_le_min_right _ hs'
    linarith

private theorem cjcn_tail (c σ : ℝ) (hc : 9 ≤ c) (h : 3 ≤ σ) :
    ∃ d1 d2 : ℝ, 0 ≤ d1 ∧ 2 ≤ c * d1 ^ 2 * (d1 + 3 * σ) ∧
      (σ ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ σ ∧ 2 ≤ c * d2 ^ 2 * (3 * σ - d2))) ∧ d1 + min σ d2 ≤ 43 / 50 := by
  refine ⟨1 / 3, 1 / 3, by norm_num, ?_, Or.inr ⟨by norm_num, by linarith, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · have : min σ (1 / 3 : ℝ) ≤ 1 / 3 := min_le_right _ _
    linarith

theorem cj_cubic_num_neg (c σ : ℝ) (hc : 9 ≤ c) (hσ : 0 ≤ σ) :
    ∃ d1 d2 : ℝ, 0 ≤ d1 ∧ 2 ≤ c * d1 ^ 2 * (d1 + 3 * σ) ∧
      (σ ≤ d2 ∨ (0 ≤ d2 ∧ d2 ≤ σ ∧ 2 ≤ c * d2 ^ 2 * (3 * σ - d2))) ∧ d1 + min σ d2 ≤ 43 / 50 := by
  have h0 := hσ
  obtain h1 | h1 := lt_or_ge σ (1/100 : ℝ)
  · exact cjcn_cell c σ (0 : ℝ) (1/100 : ℝ) (60571/100000 : ℝ) (1/100 : ℝ) hc h0 h1.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h2 | h2 := lt_or_ge σ (1/50 : ℝ)
  · exact cjcn_cell c σ (1/100 : ℝ) (1/50 : ℝ) (14897/25000 : ℝ) (1/50 : ℝ) hc h1 h2.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h3 | h3 := lt_or_ge σ (3/100 : ℝ)
  · exact cjcn_cell c σ (1/50 : ℝ) (3/100 : ℝ) (14659/25000 : ℝ) (3/100 : ℝ) hc h2 h3.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h4 | h4 := lt_or_ge σ (1/25 : ℝ)
  · exact cjcn_cell c σ (3/100 : ℝ) (1/25 : ℝ) (11543/20000 : ℝ) (1/25 : ℝ) hc h3 h4.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h5 | h5 := lt_or_ge σ (1/20 : ℝ)
  · exact cjcn_cell c σ (1/25 : ℝ) (1/20 : ℝ) (7103/12500 : ℝ) (1/20 : ℝ) hc h4 h5.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h6 | h6 := lt_or_ge σ (3/50 : ℝ)
  · exact cjcn_cell c σ (1/20 : ℝ) (3/50 : ℝ) (55961/100000 : ℝ) (3/50 : ℝ) hc h5 h6.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h7 | h7 := lt_or_ge σ (7/100 : ℝ)
  · exact cjcn_cell c σ (3/50 : ℝ) (7/100 : ℝ) (55127/100000 : ℝ) (7/100 : ℝ) hc h6 h7.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h8 | h8 := lt_or_ge σ (2/25 : ℝ)
  · exact cjcn_cell c σ (7/100 : ℝ) (2/25 : ℝ) (54319/100000 : ℝ) (2/25 : ℝ) hc h7 h8.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h9 | h9 := lt_or_ge σ (9/100 : ℝ)
  · exact cjcn_cell c σ (2/25 : ℝ) (9/100 : ℝ) (1673/3125 : ℝ) (9/100 : ℝ) hc h8 h9.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h10 | h10 := lt_or_ge σ (1/10 : ℝ)
  · exact cjcn_cell c σ (9/100 : ℝ) (1/10 : ℝ) (26389/50000 : ℝ) (1/10 : ℝ) hc h9 h10.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h11 | h11 := lt_or_ge σ (11/100 : ℝ)
  · exact cjcn_cell c σ (1/10 : ℝ) (11/100 : ℝ) (13011/25000 : ℝ) (11/100 : ℝ) hc h10 h11.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h12 | h12 := lt_or_ge σ (3/25 : ℝ)
  · exact cjcn_cell c σ (11/100 : ℝ) (3/25 : ℝ) (51333/100000 : ℝ) (3/25 : ℝ) hc h11 h12.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h13 | h13 := lt_or_ge σ (13/100 : ℝ)
  · exact cjcn_cell c σ (3/25 : ℝ) (13/100 : ℝ) (12661/25000 : ℝ) (13/100 : ℝ) hc h12 h13.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h14 | h14 := lt_or_ge σ (7/50 : ℝ)
  · exact cjcn_cell c σ (13/100 : ℝ) (7/50 : ℝ) (6247/12500 : ℝ) (7/50 : ℝ) hc h13 h14.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h15 | h15 := lt_or_ge σ (3/20 : ℝ)
  · exact cjcn_cell c σ (7/50 : ℝ) (3/20 : ℝ) (3083/6250 : ℝ) (3/20 : ℝ) hc h14 h15.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h16 | h16 := lt_or_ge σ (4/25 : ℝ)
  · exact cjcn_cell c σ (3/20 : ℝ) (4/25 : ℝ) (487/1000 : ℝ) (4/25 : ℝ) hc h15 h16.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h17 | h17 := lt_or_ge σ (17/100 : ℝ)
  · exact cjcn_cell c σ (4/25 : ℝ) (17/100 : ℝ) (4809/10000 : ℝ) (17/100 : ℝ) hc h16 h17.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h18 | h18 := lt_or_ge σ (9/50 : ℝ)
  · exact cjcn_cell c σ (17/100 : ℝ) (9/50 : ℝ) (47499/100000 : ℝ) (9/50 : ℝ) hc h17 h18.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h19 | h19 := lt_or_ge σ (19/100 : ℝ)
  · exact cjcn_cell c σ (9/50 : ℝ) (19/100 : ℝ) (1877/4000 : ℝ) (19/100 : ℝ) hc h18 h19.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h20 | h20 := lt_or_ge σ (1/5 : ℝ)
  · exact cjcn_cell c σ (19/100 : ℝ) (1/5 : ℝ) (46367/100000 : ℝ) (1/5 : ℝ) hc h19 h20.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h21 | h21 := lt_or_ge σ (21/100 : ℝ)
  · exact cjcn_cell c σ (1/5 : ℝ) (21/100 : ℝ) (1833/4000 : ℝ) (21/100 : ℝ) hc h20 h21.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h22 | h22 := lt_or_ge σ (11/50 : ℝ)
  · exact cjcn_cell c σ (21/100 : ℝ) (11/50 : ℝ) (45299/100000 : ℝ) (11/50 : ℝ) hc h21 h22.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h23 | h23 := lt_or_ge σ (23/100 : ℝ)
  · exact cjcn_cell c σ (11/50 : ℝ) (23/100 : ℝ) (44787/100000 : ℝ) (23/100 : ℝ) hc h22 h23.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h24 | h24 := lt_or_ge σ (6/25 : ℝ)
  · exact cjcn_cell c σ (23/100 : ℝ) (6/25 : ℝ) (4429/10000 : ℝ) (6/25 : ℝ) hc h23 h24.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h25 | h25 := lt_or_ge σ (1/4 : ℝ)
  · exact cjcn_cell c σ (6/25 : ℝ) (1/4 : ℝ) (21903/50000 : ℝ) (1/4 : ℝ) hc h24 h25.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h26 | h26 := lt_or_ge σ (13/50 : ℝ)
  · exact cjcn_cell c σ (1/4 : ℝ) (13/50 : ℝ) (8667/20000 : ℝ) (13/50 : ℝ) hc h25 h26.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h27 | h27 := lt_or_ge σ (27/100 : ℝ)
  · exact cjcn_cell c σ (13/50 : ℝ) (27/100 : ℝ) (42877/100000 : ℝ) (27/100 : ℝ) hc h26 h27.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h28 | h28 := lt_or_ge σ (7/25 : ℝ)
  · exact cjcn_cell c σ (27/100 : ℝ) (7/25 : ℝ) (42431/100000 : ℝ) (7/25 : ℝ) hc h27 h28.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h29 | h29 := lt_or_ge σ (29/100 : ℝ)
  · exact cjcn_cell c σ (7/25 : ℝ) (29/100 : ℝ) (41997/100000 : ℝ) (29/100 : ℝ) hc h28 h29.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h30 | h30 := lt_or_ge σ (3/10 : ℝ)
  · exact cjcn_cell c σ (29/100 : ℝ) (3/10 : ℝ) (20787/50000 : ℝ) (3/10 : ℝ) hc h29 h30.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h31 | h31 := lt_or_ge σ (31/100 : ℝ)
  · exact cjcn_cell c σ (3/10 : ℝ) (31/100 : ℝ) (20581/50000 : ℝ) (31/100 : ℝ) hc h30 h31.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h32 | h32 := lt_or_ge σ (8/25 : ℝ)
  · exact cjcn_cell c σ (31/100 : ℝ) (8/25 : ℝ) (1019/2500 : ℝ) (8/25 : ℝ) hc h31 h32.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h33 | h33 := lt_or_ge σ (33/100 : ℝ)
  · exact cjcn_cell c σ (8/25 : ℝ) (33/100 : ℝ) (40369/100000 : ℝ) (33/100 : ℝ) hc h32 h33.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h34 | h34 := lt_or_ge σ (17/50 : ℝ)
  · exact cjcn_cell c σ (33/100 : ℝ) (17/50 : ℝ) (39987/100000 : ℝ) (17/50 : ℝ) hc h33 h34.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h35 | h35 := lt_or_ge σ (7/20 : ℝ)
  · exact cjcn_cell c σ (17/50 : ℝ) (7/20 : ℝ) (19807/50000 : ℝ) (7/20 : ℝ) hc h34 h35.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h36 | h36 := lt_or_ge σ (9/25 : ℝ)
  · exact cjcn_cell c σ (7/20 : ℝ) (9/25 : ℝ) (157/400 : ℝ) (9/25 : ℝ) hc h35 h36.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h37 | h37 := lt_or_ge σ (37/100 : ℝ)
  · exact cjcn_cell c σ (9/25 : ℝ) (37/100 : ℝ) (7779/20000 : ℝ) (37/100 : ℝ) hc h36 h37.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h38 | h38 := lt_or_ge σ (19/50 : ℝ)
  · exact cjcn_cell c σ (37/100 : ℝ) (19/50 : ℝ) (38549/100000 : ℝ) (19/50 : ℝ) hc h37 h38.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h39 | h39 := lt_or_ge σ (39/100 : ℝ)
  · exact cjcn_cell c σ (19/50 : ℝ) (39/100 : ℝ) (3821/10000 : ℝ) (39/100 : ℝ) hc h38 h39.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h40 | h40 := lt_or_ge σ (2/5 : ℝ)
  · exact cjcn_cell c σ (39/100 : ℝ) (2/5 : ℝ) (37879/100000 : ℝ) (2/5 : ℝ) hc h39 h40.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h41 | h41 := lt_or_ge σ (41/100 : ℝ)
  · exact cjcn_cell c σ (2/5 : ℝ) (41/100 : ℝ) (9389/25000 : ℝ) (41/100 : ℝ) hc h40 h41.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h42 | h42 := lt_or_ge σ (21/50 : ℝ)
  · exact cjcn_cell c σ (41/100 : ℝ) (21/50 : ℝ) (931/2500 : ℝ) (21/50 : ℝ) hc h41 h42.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h43 | h43 := lt_or_ge σ (43/100 : ℝ)
  · exact cjcn_cell c σ (21/50 : ℝ) (43/100 : ℝ) (9233/25000 : ℝ) (43/100 : ℝ) hc h42 h43.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h44 | h44 := lt_or_ge σ (11/25 : ℝ)
  · exact cjcn_cell c σ (43/100 : ℝ) (11/25 : ℝ) (3663/10000 : ℝ) (11/25 : ℝ) hc h43 h44.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h45 | h45 := lt_or_ge σ (9/20 : ℝ)
  · exact cjcn_cell c σ (11/25 : ℝ) (9/20 : ℝ) (18167/50000 : ℝ) (9/20 : ℝ) hc h44 h45.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h46 | h46 := lt_or_ge σ (23/50 : ℝ)
  · exact cjcn_cell c σ (9/20 : ℝ) (23/50 : ℝ) (7209/20000 : ℝ) (23/50 : ℝ) hc h45 h46.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h47 | h47 := lt_or_ge σ (47/100 : ℝ)
  · exact cjcn_cell c σ (23/50 : ℝ) (47/100 : ℝ) (17881/50000 : ℝ) (47/100 : ℝ) hc h46 h47.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h48 | h48 := lt_or_ge σ (12/25 : ℝ)
  · exact cjcn_cell c σ (47/100 : ℝ) (12/25 : ℝ) (7097/20000 : ℝ) (12/25 : ℝ) hc h47 h48.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h49 | h49 := lt_or_ge σ (49/100 : ℝ)
  · exact cjcn_cell c σ (12/25 : ℝ) (49/100 : ℝ) (17607/50000 : ℝ) (49/100 : ℝ) hc h48 h49.le (by norm_num) (by norm_num) (Or.inl le_rfl) (by norm_num [min_def]) hσ
  obtain h50 | h50 := lt_or_ge σ (1/2 : ℝ)
  · exact cjcn_cell c σ (49/100 : ℝ) (1/2 : ℝ) (8737/25000 : ℝ) (2949/6250 : ℝ) hc h49 h50.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h51 | h51 := lt_or_ge σ (51/100 : ℝ)
  · exact cjcn_cell c σ (1/2 : ℝ) (51/100 : ℝ) (1084/3125 : ℝ) (4629/10000 : ℝ) hc h50 h51.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h52 | h52 := lt_or_ge σ (13/25 : ℝ)
  · exact cjcn_cell c σ (51/100 : ℝ) (13/25 : ℝ) (34433/100000 : ℝ) (22729/50000 : ℝ) hc h51 h52.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h53 | h53 := lt_or_ge σ (53/100 : ℝ)
  · exact cjcn_cell c σ (13/25 : ℝ) (53/100 : ℝ) (34183/100000 : ℝ) (1117/2500 : ℝ) hc h52 h53.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h54 | h54 := lt_or_ge σ (27/50 : ℝ)
  · exact cjcn_cell c σ (53/100 : ℝ) (27/50 : ℝ) (16969/50000 : ℝ) (43949/100000 : ℝ) hc h53 h54.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h55 | h55 := lt_or_ge σ (11/20 : ℝ)
  · exact cjcn_cell c σ (27/50 : ℝ) (11/20 : ℝ) (16849/50000 : ℝ) (21631/50000 : ℝ) hc h54 h55.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h56 | h56 := lt_or_ge σ (14/25 : ℝ)
  · exact cjcn_cell c σ (11/20 : ℝ) (14/25 : ℝ) (33463/100000 : ℝ) (10653/25000 : ℝ) hc h55 h56.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h57 | h57 := lt_or_ge σ (57/100 : ℝ)
  · exact cjcn_cell c σ (14/25 : ℝ) (57/100 : ℝ) (2077/6250 : ℝ) (10499/25000 : ℝ) hc h56 h57.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h58 | h58 := lt_or_ge σ (29/50 : ℝ)
  · exact cjcn_cell c σ (57/100 : ℝ) (29/50 : ℝ) (6601/20000 : ℝ) (41411/100000 : ℝ) hc h57 h58.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h59 | h59 := lt_or_ge σ (59/100 : ℝ)
  · exact cjcn_cell c σ (29/50 : ℝ) (59/100 : ℝ) (32783/100000 : ℝ) (20427/50000 : ℝ) hc h58 h59.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h60 | h60 := lt_or_ge σ (3/5 : ℝ)
  · exact cjcn_cell c σ (59/100 : ℝ) (3/5 : ℝ) (8141/25000 : ℝ) (40323/100000 : ℝ) hc h59 h60.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h61 | h61 := lt_or_ge σ (61/100 : ℝ)
  · exact cjcn_cell c σ (3/5 : ℝ) (61/100 : ℝ) (647/2000 : ℝ) (7963/20000 : ℝ) hc h60 h61.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h62 | h62 := lt_or_ge σ (31/50 : ℝ)
  · exact cjcn_cell c σ (61/100 : ℝ) (31/50 : ℝ) (1607/5000 : ℝ) (39329/100000 : ℝ) hc h61 h62.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h63 | h63 := lt_or_ge σ (63/100 : ℝ)
  · exact cjcn_cell c σ (31/50 : ℝ) (63/100 : ℝ) (31933/100000 : ℝ) (38863/100000 : ℝ) hc h62 h63.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h64 | h64 := lt_or_ge σ (16/25 : ℝ)
  · exact cjcn_cell c σ (63/100 : ℝ) (16/25 : ℝ) (3173/10000 : ℝ) (2401/6250 : ℝ) hc h63 h64.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h65 | h65 := lt_or_ge σ (13/20 : ℝ)
  · exact cjcn_cell c σ (16/25 : ℝ) (13/20 : ℝ) (31531/100000 : ℝ) (18993/50000 : ℝ) hc h64 h65.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h66 | h66 := lt_or_ge σ (33/50 : ℝ)
  · exact cjcn_cell c σ (13/20 : ℝ) (33/50 : ℝ) (6267/20000 : ℝ) (37571/100000 : ℝ) hc h65 h66.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h67 | h67 := lt_or_ge σ (67/100 : ℝ)
  · exact cjcn_cell c σ (33/50 : ℝ) (67/100 : ℝ) (15571/50000 : ℝ) (9293/25000 : ℝ) hc h66 h67.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h68 | h68 := lt_or_ge σ (17/25 : ℝ)
  · exact cjcn_cell c σ (67/100 : ℝ) (17/25 : ℝ) (30953/100000 : ℝ) (36787/100000 : ℝ) hc h67 h68.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h69 | h69 := lt_or_ge σ (69/100 : ℝ)
  · exact cjcn_cell c σ (17/25 : ℝ) (69/100 : ℝ) (30767/100000 : ℝ) (7283/20000 : ℝ) hc h68 h69.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h70 | h70 := lt_or_ge σ (7/10 : ℝ)
  · exact cjcn_cell c σ (69/100 : ℝ) (7/10 : ℝ) (3823/12500 : ℝ) (4507/12500 : ℝ) hc h69 h70.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h71 | h71 := lt_or_ge σ (71/100 : ℝ)
  · exact cjcn_cell c σ (7/10 : ℝ) (71/100 : ℝ) (7601/25000 : ℝ) (8927/25000 : ℝ) hc h70 h71.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h72 | h72 := lt_or_ge σ (18/25 : ℝ)
  · exact cjcn_cell c σ (71/100 : ℝ) (18/25 : ℝ) (30227/100000 : ℝ) (35371/100000 : ℝ) hc h71 h72.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h73 | h73 := lt_or_ge σ (73/100 : ℝ)
  · exact cjcn_cell c σ (18/25 : ℝ) (73/100 : ℝ) (30053/100000 : ℝ) (8761/25000 : ℝ) hc h72 h73.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h74 | h74 := lt_or_ge σ (37/50 : ℝ)
  · exact cjcn_cell c σ (73/100 : ℝ) (37/50 : ℝ) (14941/50000 : ℝ) (34727/100000 : ℝ) hc h73 h74.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h75 | h75 := lt_or_ge σ (3/4 : ℝ)
  · exact cjcn_cell c σ (37/50 : ℝ) (3/4 : ℝ) (29713/100000 : ℝ) (1721/5000 : ℝ) hc h74 h75.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h76 | h76 := lt_or_ge σ (19/25 : ℝ)
  · exact cjcn_cell c σ (3/4 : ℝ) (19/25 : ℝ) (29547/100000 : ℝ) (34121/100000 : ℝ) hc h75 h76.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h77 | h77 := lt_or_ge σ (77/100 : ℝ)
  · exact cjcn_cell c σ (19/25 : ℝ) (77/100 : ℝ) (3673/12500 : ℝ) (33831/100000 : ℝ) hc h76 h77.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h78 | h78 := lt_or_ge σ (39/50 : ℝ)
  · exact cjcn_cell c σ (77/100 : ℝ) (39/50 : ℝ) (29223/100000 : ℝ) (8387/25000 : ℝ) hc h77 h78.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h79 | h79 := lt_or_ge σ (79/100 : ℝ)
  · exact cjcn_cell c σ (39/50 : ℝ) (79/100 : ℝ) (5813/20000 : ℝ) (33273/100000 : ℝ) hc h78 h79.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h80 | h80 := lt_or_ge σ (4/5 : ℝ)
  · exact cjcn_cell c σ (79/100 : ℝ) (4/5 : ℝ) (28909/100000 : ℝ) (16503/50000 : ℝ) hc h79 h80.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h81 | h81 := lt_or_ge σ (81/100 : ℝ)
  · exact cjcn_cell c σ (4/5 : ℝ) (81/100 : ℝ) (7189/25000 : ℝ) (6549/20000 : ℝ) hc h80 h81.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h82 | h82 := lt_or_ge σ (41/50 : ℝ)
  · exact cjcn_cell c σ (81/100 : ℝ) (41/50 : ℝ) (7151/25000 : ℝ) (32491/100000 : ℝ) hc h81 h82.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h83 | h83 := lt_or_ge σ (83/100 : ℝ)
  · exact cjcn_cell c σ (41/50 : ℝ) (83/100 : ℝ) (5691/20000 : ℝ) (32243/100000 : ℝ) hc h82 h83.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h84 | h84 := lt_or_ge σ (21/25 : ℝ)
  · exact cjcn_cell c σ (83/100 : ℝ) (21/25 : ℝ) (28309/100000 : ℝ) (16001/50000 : ℝ) hc h83 h84.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h85 | h85 := lt_or_ge σ (17/20 : ℝ)
  · exact cjcn_cell c σ (21/25 : ℝ) (17/20 : ℝ) (7041/25000 : ℝ) (15883/50000 : ℝ) hc h84 h85.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h86 | h86 := lt_or_ge σ (43/50 : ℝ)
  · exact cjcn_cell c σ (17/20 : ℝ) (43/50 : ℝ) (14011/50000 : ℝ) (6307/20000 : ℝ) hc h85 h86.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h87 | h87 := lt_or_ge σ (87/100 : ℝ)
  · exact cjcn_cell c σ (43/50 : ℝ) (87/100 : ℝ) (27881/100000 : ℝ) (3131/10000 : ℝ) hc h86 h87.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h88 | h88 := lt_or_ge σ (22/25 : ℝ)
  · exact cjcn_cell c σ (87/100 : ℝ) (22/25 : ℝ) (27743/100000 : ℝ) (3109/10000 : ℝ) hc h87 h88.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h89 | h89 := lt_or_ge σ (89/100 : ℝ)
  · exact cjcn_cell c σ (22/25 : ℝ) (89/100 : ℝ) (13803/50000 : ℝ) (247/800 : ℝ) hc h88 h89.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h90 | h90 := lt_or_ge σ (9/10 : ℝ)
  · exact cjcn_cell c σ (89/100 : ℝ) (9/10 : ℝ) (27471/100000 : ℝ) (3833/12500 : ℝ) hc h89 h90.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h91 | h91 := lt_or_ge σ (91/100 : ℝ)
  · exact cjcn_cell c σ (9/10 : ℝ) (91/100 : ℝ) (27339/100000 : ℝ) (30459/100000 : ℝ) hc h90 h91.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h92 | h92 := lt_or_ge σ (23/25 : ℝ)
  · exact cjcn_cell c σ (91/100 : ℝ) (23/25 : ℝ) (3401/12500 : ℝ) (30257/100000 : ℝ) hc h91 h92.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h93 | h93 := lt_or_ge σ (93/100 : ℝ)
  · exact cjcn_cell c σ (23/25 : ℝ) (93/100 : ℝ) (13539/50000 : ℝ) (1503/5000 : ℝ) hc h92 h93.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h94 | h94 := lt_or_ge σ (47/50 : ℝ)
  · exact cjcn_cell c σ (93/100 : ℝ) (47/50 : ℝ) (26951/100000 : ℝ) (29867/100000 : ℝ) hc h93 h94.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h95 | h95 := lt_or_ge σ (19/20 : ℝ)
  · exact cjcn_cell c σ (47/50 : ℝ) (19/20 : ℝ) (1073/4000 : ℝ) (29677/100000 : ℝ) hc h94 h95.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h96 | h96 := lt_or_ge σ (24/25 : ℝ)
  · exact cjcn_cell c σ (19/20 : ℝ) (24/25 : ℝ) (26701/100000 : ℝ) (7373/25000 : ℝ) hc h95 h96.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h97 | h97 := lt_or_ge σ (97/100 : ℝ)
  · exact cjcn_cell c σ (24/25 : ℝ) (97/100 : ℝ) (26579/100000 : ℝ) (2931/10000 : ℝ) hc h96 h97.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h98 | h98 := lt_or_ge σ (49/50 : ℝ)
  · exact cjcn_cell c σ (97/100 : ℝ) (49/50 : ℝ) (13229/50000 : ℝ) (29131/100000 : ℝ) hc h97 h98.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h99 | h99 := lt_or_ge σ (99/100 : ℝ)
  · exact cjcn_cell c σ (49/50 : ℝ) (99/100 : ℝ) (26339/100000 : ℝ) (7239/25000 : ℝ) hc h98 h99.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h100 | h100 := lt_or_ge σ (1 : ℝ)
  · exact cjcn_cell c σ (99/100 : ℝ) (1 : ℝ) (26221/100000 : ℝ) (5757/20000 : ℝ) hc h99 h100.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h101 | h101 := lt_or_ge σ (21/20 : ℝ)
  · exact cjcn_cell c σ (1 : ℝ) (21/20 : ℝ) (5221/20000 : ℝ) (3577/12500 : ℝ) hc h100 h101.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h102 | h102 := lt_or_ge σ (11/10 : ℝ)
  · exact cjcn_cell c σ (21/20 : ℝ) (11/10 : ℝ) (12773/50000 : ℝ) (13909/50000 : ℝ) hc h101 h102.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h103 | h103 := lt_or_ge σ (23/20 : ℝ)
  · exact cjcn_cell c σ (11/10 : ℝ) (23/20 : ℝ) (25019/100000 : ℝ) (13543/50000 : ℝ) hc h102 h103.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h104 | h104 := lt_or_ge σ (6/5 : ℝ)
  · exact cjcn_cell c σ (23/20 : ℝ) (6/5 : ℝ) (24523/100000 : ℝ) (26411/100000 : ℝ) hc h103 h104.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h105 | h105 := lt_or_ge σ (5/4 : ℝ)
  · exact cjcn_cell c σ (6/5 : ℝ) (5/4 : ℝ) (4811/20000 : ℝ) (12893/50000 : ℝ) hc h104 h105.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h106 | h106 := lt_or_ge σ (13/10 : ℝ)
  · exact cjcn_cell c σ (5/4 : ℝ) (13/10 : ℝ) (5903/25000 : ℝ) (12603/50000 : ℝ) hc h105 h106.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h107 | h107 := lt_or_ge σ (27/20 : ℝ)
  · exact cjcn_cell c σ (13/10 : ℝ) (27/20 : ℝ) (23191/100000 : ℝ) (3083/12500 : ℝ) hc h106 h107.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h108 | h108 := lt_or_ge σ (7/5 : ℝ)
  · exact cjcn_cell c σ (27/20 : ℝ) (7/5 : ℝ) (2849/12500 : ℝ) (6039/25000 : ℝ) hc h107 h108.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h109 | h109 := lt_or_ge σ (29/20 : ℝ)
  · exact cjcn_cell c σ (7/5 : ℝ) (29/20 : ℝ) (5603/25000 : ℝ) (148/625 : ℝ) hc h108 h109.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h110 | h110 := lt_or_ge σ (3/2 : ℝ)
  · exact cjcn_cell c σ (29/20 : ℝ) (3/2 : ℝ) (22051/100000 : ℝ) (23231/100000 : ℝ) hc h109 h110.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h111 | h111 := lt_or_ge σ (31/20 : ℝ)
  · exact cjcn_cell c σ (3/2 : ℝ) (31/20 : ℝ) (4341/20000 : ℝ) (2851/12500 : ℝ) hc h110 h111.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h112 | h112 := lt_or_ge σ (8/5 : ℝ)
  · exact cjcn_cell c σ (31/20 : ℝ) (8/5 : ℝ) (668/3125 : ℝ) (2801/12500 : ℝ) hc h111 h112.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h113 | h113 := lt_or_ge σ (33/20 : ℝ)
  · exact cjcn_cell c σ (8/5 : ℝ) (33/20 : ℝ) (1053/5000 : ℝ) (5507/25000 : ℝ) hc h112 h113.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h114 | h114 := lt_or_ge σ (17/10 : ℝ)
  · exact cjcn_cell c σ (33/20 : ℝ) (17/10 : ℝ) (10379/50000 : ℝ) (5417/25000 : ℝ) hc h113 h114.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h115 | h115 := lt_or_ge σ (7/4 : ℝ)
  · exact cjcn_cell c σ (17/10 : ℝ) (7/4 : ℝ) (5117/25000 : ℝ) (853/4000 : ℝ) hc h114 h115.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h116 | h116 := lt_or_ge σ (9/5 : ℝ)
  · exact cjcn_cell c σ (7/4 : ℝ) (9/5 : ℝ) (2019/10000 : ℝ) (10499/50000 : ℝ) hc h115 h116.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h117 | h117 := lt_or_ge σ (37/20 : ℝ)
  · exact cjcn_cell c σ (9/5 : ℝ) (37/20 : ℝ) (9961/50000 : ℝ) (20687/100000 : ℝ) hc h116 h117.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h118 | h118 := lt_or_ge σ (19/10 : ℝ)
  · exact cjcn_cell c σ (37/20 : ℝ) (19/10 : ℝ) (3933/20000 : ℝ) (5097/25000 : ℝ) hc h117 h118.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h119 | h119 := lt_or_ge σ (39/20 : ℝ)
  · exact cjcn_cell c σ (19/10 : ℝ) (39/20 : ℝ) (9709/50000 : ℝ) (20103/100000 : ℝ) hc h118 h119.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h120 | h120 := lt_or_ge σ (2 : ℝ)
  · exact cjcn_cell c σ (39/20 : ℝ) (2 : ℝ) (19179/100000 : ℝ) (1983/10000 : ℝ) hc h119 h120.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h121 | h121 := lt_or_ge σ (41/20 : ℝ)
  · exact cjcn_cell c σ (2 : ℝ) (41/20 : ℝ) (18949/100000 : ℝ) (19567/100000 : ℝ) hc h120 h121.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h122 | h122 := lt_or_ge σ (21/10 : ℝ)
  · exact cjcn_cell c σ (41/20 : ℝ) (21/10 : ℝ) (9363/50000 : ℝ) (3863/20000 : ℝ) hc h121 h122.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h123 | h123 := lt_or_ge σ (43/20 : ℝ)
  · exact cjcn_cell c σ (21/10 : ℝ) (43/20 : ℝ) (1157/6250 : ℝ) (19073/100000 : ℝ) hc h122 h123.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h124 | h124 := lt_or_ge σ (11/5 : ℝ)
  · exact cjcn_cell c σ (43/20 : ℝ) (11/5 : ℝ) (572/3125 : ℝ) (18839/100000 : ℝ) hc h123 h124.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h125 | h125 := lt_or_ge σ (9/4 : ℝ)
  · exact cjcn_cell c σ (11/5 : ℝ) (9/4 : ℝ) (18103/100000 : ℝ) (9307/50000 : ℝ) hc h124 h125.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h126 | h126 := lt_or_ge σ (23/10 : ℝ)
  · exact cjcn_cell c σ (9/4 : ℝ) (23/10 : ℝ) (17909/100000 : ℝ) (18397/100000 : ℝ) hc h125 h126.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h127 | h127 := lt_or_ge σ (47/20 : ℝ)
  · exact cjcn_cell c σ (23/10 : ℝ) (47/20 : ℝ) (443/2500 : ℝ) (4547/25000 : ℝ) hc h126 h127.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h128 | h128 := lt_or_ge σ (12/5 : ℝ)
  · exact cjcn_cell c σ (47/20 : ℝ) (12/5 : ℝ) (8769/50000 : ℝ) (8993/50000 : ℝ) hc h127 h128.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h129 | h129 := lt_or_ge σ (49/20 : ℝ)
  · exact cjcn_cell c σ (12/5 : ℝ) (49/20 : ℝ) (17361/100000 : ℝ) (1779/10000 : ℝ) hc h128 h129.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h130 | h130 := lt_or_ge σ (5/2 : ℝ)
  · exact cjcn_cell c σ (49/20 : ℝ) (5/2 : ℝ) (17189/100000 : ℝ) (17601/100000 : ℝ) hc h129 h130.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h131 | h131 := lt_or_ge σ (51/20 : ℝ)
  · exact cjcn_cell c σ (5/2 : ℝ) (51/20 : ℝ) (8511/50000 : ℝ) (17417/100000 : ℝ) hc h130 h131.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h132 | h132 := lt_or_ge σ (13/5 : ℝ)
  · exact cjcn_cell c σ (51/20 : ℝ) (13/5 : ℝ) (16859/100000 : ℝ) (431/2500 : ℝ) hc h131 h132.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h133 | h133 := lt_or_ge σ (53/20 : ℝ)
  · exact cjcn_cell c σ (13/5 : ℝ) (53/20 : ℝ) (8351/50000 : ℝ) (17067/100000 : ℝ) hc h132 h133.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h134 | h134 := lt_or_ge σ (27/10 : ℝ)
  · exact cjcn_cell c σ (53/20 : ℝ) (27/10 : ℝ) (4137/25000 : ℝ) (169/1000 : ℝ) hc h133 h134.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h135 | h135 := lt_or_ge σ (11/4 : ℝ)
  · exact cjcn_cell c σ (27/10 : ℝ) (11/4 : ℝ) (16399/100000 : ℝ) (8369/50000 : ℝ) hc h134 h135.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h136 | h136 := lt_or_ge σ (14/5 : ℝ)
  · exact cjcn_cell c σ (11/4 : ℝ) (14/5 : ℝ) (16253/100000 : ℝ) (829/5000 : ℝ) hc h135 h136.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h137 | h137 := lt_or_ge σ (57/20 : ℝ)
  · exact cjcn_cell c σ (14/5 : ℝ) (57/20 : ℝ) (1007/6250 : ℝ) (16427/100000 : ℝ) hc h136 h137.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h138 | h138 := lt_or_ge σ (29/10 : ℝ)
  · exact cjcn_cell c σ (57/20 : ℝ) (29/10 : ℝ) (7987/50000 : ℝ) (8139/50000 : ℝ) hc h137 h138.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h139 | h139 := lt_or_ge σ (59/20 : ℝ)
  · exact cjcn_cell c σ (29/10 : ℝ) (59/20 : ℝ) (15839/100000 : ℝ) (16133/100000 : ℝ) hc h138 h139.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  obtain h140 | h140 := lt_or_ge σ (3 : ℝ)
  · exact cjcn_cell c σ (59/20 : ℝ) (3 : ℝ) (3927/25000 : ℝ) (1999/12500 : ℝ) hc h139 h140.le (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num [min_def]) hσ
  exact cjcn_tail c σ hc h140

theorem cj_cubic_num_pos (c : ℝ) (hc : 9 ≤ c) : ∃ d0 : ℝ, 0 ≤ d0 ∧ 2 ≤ c * d0 ^ 3 ∧ d0 ≤ 43 / 50 := by
  refine ⟨61 / 100, by norm_num, ?_, by norm_num⟩
  nlinarith

end GwPaper.Cr
