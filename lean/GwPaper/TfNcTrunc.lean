-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfNcDefs
import GwPaper.TdMain

/-!
# Tf package `TfNcTrunc` (the non-central chi-square CDF is at most one minus a truncated series)

Statement: `ncCdf d λ x ≤ 1 - ncPart d J (λ/2) x` for `λ, x ≥ 0`, `d ≥ 1`.

Proof plan (~60 lines). `ncCdf d λ x = 1 - Σ' j, poisW(λ/2) j · chiSf (d-1+j) x`; the terms are `≥ 0`
(`GwQ1.poisW_nonneg`, `chiSf ≥ 0` for `x ≥ 0`: `exp > 0`, `tailPoly ≥ 0`) and `≤ poisW` (`chiSf ≤ 1`: GwQ1 lemma
`chiSf_le_one` or via `td_chi2_Ici` and `prob_le_one`), so summable (`Summable.of_nonneg_of_le` with
`(GwQ1.hasSum_poisW _).summable`); `sum_le_tsum (range J) (fun j _ => nonneg) summable` (`Summable.sum_le_tsum`), then
`sub_le_sub_left`.
-/

namespace GwPaper.Ct

theorem tf_ncCdf_le_trunc (d : ℕ) (hd : 1 ≤ d) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) (J : ℕ) :
    ncCdf d lam x ≤ 1 - ncPart d J (lam / 2) x := by
  have hμ : 0 ≤ lam / 2 := by positivity
  have hnn : ∀ j : ℕ, 0 ≤ GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x :=
    fun j => mul_nonneg (GwQ1.poisW_nonneg hμ j) (GwQ1.chiSf_nonneg _ hx)
  have hsum : Summable (fun j : ℕ => GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x) := by
    refine (GwQ1.summable_poisW (lam / 2)).of_nonneg_of_le hnn (fun j => ?_)
    have hS : GwQ1.chiSf (d - 1 + j) x ≤ 1 := by
      have := GwQ1.chiSf_antitoneOn (d - 1 + j) (Set.mem_Ici.2 le_rfl) (show x ∈ Set.Ici 0 from hx) hx
      rwa [GwQ1.chiSf_zero_right] at this
    calc GwQ1.poisW (lam / 2) j * GwQ1.chiSf (d - 1 + j) x ≤ GwQ1.poisW (lam / 2) j * 1 :=
          mul_le_mul_of_nonneg_left hS (GwQ1.poisW_nonneg hμ j)
      _ = GwQ1.poisW (lam / 2) j := mul_one _
  have h := hsum.sum_le_tsum (Finset.range J) (fun j _ => hnn j)
  unfold ncCdf ncPart
  linarith

end GwPaper.Ct
