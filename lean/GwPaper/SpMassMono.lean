-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwQ9.UBnd
import GwPaper.SpMassSeries

/-!
# SpMassMono

The truncated mass bound is antitone in `λ` and below the full series.
Plan: Abel summation `GwQ9.abel_poisW` with `a j = spG j t` (decreasing in `j`: `sp_G_anti`) and
`chiSf_antitoneOn` (copy of `GwQ9.UBnd_monotoneOn`, signs reversed); truncation `sum_le_tsum` (nonnegative terms).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem sp_massBound_anti (J : ℕ) {t : ℝ} (ht : 0 ≤ t) : AntitoneOn (fun lam => spMassBound J lam t) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  set a : ℕ → ℝ := fun j => spG j t with ha
  have key : ∀ lam, spMassBound J lam t =
      ∑ j ∈ range (J + 1), chiSf j lam * (a j - a (j + 1)) + chiSf J lam * a (J + 1) := by
    intro lam
    unfold spMassBound
    rw [← GwQ9.abel_poisW a lam J]
  show spMassBound J y t ≤ spMassBound J x t
  rw [key, key]
  have hd : ∀ j, 0 ≤ a j - a (j + 1) := by
    intro j
    simp only [ha]
    linarith [sp_G_anti j ht]
  have ha0 : 0 ≤ a (J + 1) := sp_G_nonneg (J + 1) ht
  have hsum : ∑ j ∈ range (J + 1), chiSf j y * (a j - a (j + 1)) ≤
      ∑ j ∈ range (J + 1), chiSf j x * (a j - a (j + 1)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (chiSf_antitoneOn j hx' hy' hxy) (hd j)
  have hlast : chiSf J y * a (J + 1) ≤ chiSf J x * a (J + 1) :=
    mul_le_mul_of_nonneg_right (chiSf_antitoneOn J hx' hy' hxy) ha0
  linarith

theorem sp_massBound_le_tsum (J : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    spMassBound J lam t ≤ ∑' k : ℕ, poisW (lam / 2) k * spG k t := by
  have hμ : 0 ≤ lam / 2 := by positivity
  have hs : Summable (fun k : ℕ => poisW (lam / 2) k * spG k t) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (poisW_nonneg hμ k) (sp_G_nonneg k ht))
      (fun k => by
        calc poisW (lam / 2) k * spG k t ≤ poisW (lam / 2) k * 1 :=
              mul_le_mul_of_nonneg_left (sp_G_le_one k ht) (poisW_nonneg hμ k)
          _ = poisW (lam / 2) k := mul_one _)
      (summable_poisW (lam / 2))
  exact Summable.sum_le_tsum _ (fun k _ => mul_nonneg (poisW_nonneg hμ k) (sp_G_nonneg k ht)) hs

theorem sp_mass_ge {J : ℕ} {lam lamHi t : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ lamHi) (ht : 0 < t) :
    spMassBound J lamHi t ≤ spMassIdeal lam t := by
  have hanti := sp_massBound_anti J ht.le
  have hmem : lam ∈ Ici (0 : ℝ) := hlam
  have hmemHi : lamHi ∈ Ici (0 : ℝ) := le_trans hlam hle
  have h1 : spMassBound J lamHi t ≤ spMassBound J lam t := hanti hmem hmemHi hle
  rw [sp_massIdeal_eq hlam ht]
  exact h1.trans (sp_massBound_le_tsum J hlam ht.le)

end GwPaper.Sp
