-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmCert
import GwPaper.TmNumD100
import GwPaper.TmNumD135

/-!
# Tm: the evidence hypotheses at D = 100 and D = 135

Proof plan. Apply `hG_of_tops` with `r = rho2 D (1/5)` (`rho2_nonneg`), `smin = 1`, `σc = 1`, `σs = fun _ => 1`,
and the tops of `TmNumD100`/`TmNumD135`:
* D = 100: `mtop = 4`, `jtop n = if n = 128 then 2 else if n = 256 then 10 else if n = 512 then 42 else 1`;
* D = 135: `mtop = 7`, `jtop n = if n = 64 then 2 else if n = 128 then 8 else if n = 256 then 32 else if n = 512
  then 129 else 1`.
The `∀ n ∈ nList` hypotheses: `simp only [nList, Finset.mem_insert, Finset.mem_singleton]` and `rcases` into the nine
cases, `simp` the `if`s, then the leaves (`d100_semi_first n (by simp)`, `d100_s128_next`, …); casts
`((2 : ℕ) : ℝ) = 2` by `norm_num`.
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

/-- Family tops at D = 100 (largest `j` with fewer than `Nstar` cells, per `n ∈ nList`). -/
private def tmJ100 : ℕ → ℕ
  | 128 => 2
  | 256 => 10
  | 512 => 42
  | _ => 1

/-- Family tops at D = 135 (largest `j` with fewer than `Nstar` cells, per `n ∈ nList`). -/
private def tmJ135 : ℕ → ℕ
  | 64 => 2
  | 128 => 8
  | 256 => 32
  | 512 => 129
  | _ => 1

theorem hG_d100 : ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < 1.38e12 →
    ∃ σ, 1 ≤ σ ∧ (s.nb : ℝ) * blm σ (rho2 100 (1 / 5) * s.frac) ≤ -1.4 + σ * 4.9 := by
  refine hG_of_tops (rho2 100 (1 / 5)) (rho2_nonneg 100 (1 / 5)) 1.38e12 1.4 4.9 1 4 1 tmJ100 (fun _ => 1)
    le_rfl (fun _ _ => le_rfl) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro _
    exact d100_coh_next
  · intro _
    push_cast
    linarith [d100_coh_ev]
  · intro n hn
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tmJ100]
  · intro n hn hlt
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact d100_semi_first 2 (by simp)
    · exact d100_semi_first 4 (by simp)
    · exact d100_semi_first 8 (by simp)
    · exact d100_semi_first 16 (by simp)
    · exact d100_semi_first 32 (by simp)
    · exact d100_semi_first 64 (by simp)
    · exact d100_s128_next
    · exact d100_s256_next
    · exact d100_s512_next
  · intro n hn h2
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h2 (by simp [tmJ100])
    · exact absurd h2 (by simp [tmJ100])
    · exact absurd h2 (by simp [tmJ100])
    · exact absurd h2 (by simp [tmJ100])
    · exact absurd h2 (by simp [tmJ100])
    · exact absurd h2 (by simp [tmJ100])
    · simp only [tmJ100]
      push_cast
      linarith [d100_s128_ev]
    · simp only [tmJ100]
      push_cast
      linarith [d100_s256_ev]
    · simp only [tmJ100]
      push_cast
      linarith [d100_s512_ev]

theorem hG_d135 : ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < 3.8e13 →
    ∃ σ, 1 ≤ σ ∧ (s.nb : ℝ) * blm σ (rho2 135 (1 / 5) * s.frac) ≤ -1.35 + σ * 4.6 := by
  refine hG_of_tops (rho2 135 (1 / 5)) (rho2_nonneg 135 (1 / 5)) 3.8e13 1.35 4.6 1 7 1 tmJ135 (fun _ => 1)
    le_rfl (fun _ _ => le_rfl) (by norm_num) ?_ ?_ ?_ ?_ ?_
  · intro _
    exact d135_coh_next
  · intro _
    push_cast
    linarith [d135_coh_ev]
  · intro n hn
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tmJ135]
  · intro n hn hlt
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact d135_semi_first 2 (by simp)
    · exact d135_semi_first 4 (by simp)
    · exact d135_semi_first 8 (by simp)
    · exact d135_semi_first 16 (by simp)
    · exact d135_semi_first 32 (by simp)
    · exact d135_s64_next
    · exact d135_s128_next
    · exact d135_s256_next
    · exact d135_s512_next
  · intro n hn h2
    simp only [nList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h2 (by simp [tmJ135])
    · exact absurd h2 (by simp [tmJ135])
    · exact absurd h2 (by simp [tmJ135])
    · exact absurd h2 (by simp [tmJ135])
    · exact absurd h2 (by simp [tmJ135])
    · simp only [tmJ135]
      push_cast
      linarith [d135_s64_ev]
    · simp only [tmJ135]
      push_cast
      linarith [d135_s128_ev]
    · simp only [tmJ135]
      push_cast
      linarith [d135_s256_ev]
    · simp only [tmJ135]
      push_cast
      linarith [d135_s512_ev]

end GwPaper.Tm
