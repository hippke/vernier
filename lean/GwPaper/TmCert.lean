-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmGeom
import GwPaper.TmBlm

/-!
# Tm: reduction of the evidence hypothesis of `node_work_ge` to one state per family

The surrogate grid has ten families: coherent prefixes `coh m` and, for each `n ∈ nList`, the semicoherent states
`semi n j`. Cell counts and evidence grow along each family, so it suffices to check the evidence at the largest member
with fewer than `Nstar` cells (`mtop`, `jtop n`) and that the next member has at least `Nstar` cells.
`jtop n = 1` encodes "no member of the family below `Nstar`" (then `Nstar ≤ cellsReal (semi n 2)`), `mtop = 0` likewise.

Proof plan (about 120 lines).
Given `s` valid, non-start, `cells s < Nstar`: `cellsReal s < Nstar` (`cellsReal_le_cells`).
* `s = coh m`: if `m > mtop` then `cellsReal (coh m) ≥ cellsReal (coh (mtop+1)) ≥ Nstar` (`cellsReal_coh_mono`,
  `hc_next`, needs `mtop < 256` from `m ≤ 256`), contradiction. So `1 ≤ m ≤ mtop`; take `σ = σc`; `nb = 1`;
  `blm σc (r m/256) ≤ blm σc (r mtop/256)` (`blm_mono`, `r ≥ 0`) `≤ −y0 + σc x2` (`hc_ev`).
* `s = semi n j`: as above `j ≤ jtop n` (`cellsReal_semi_mono`, `hs_next`), so `2 ≤ jtop n`; `σ = σs n`;
  `j · blm ≤ jtop n · blm` (`blm_nonneg`) `≤ −y0 + σ x2` (`hs_ev`).
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

theorem hG_of_tops (r : ℝ) (hr : 0 ≤ r) (Nstar y0 x2 smin : ℝ) (mtop : ℕ) (σc : ℝ) (jtop : ℕ → ℕ) (σs : ℕ → ℝ)
    (hσc : smin ≤ σc) (hσs : ∀ n ∈ nList, smin ≤ σs n) (hsmin : 0 ≤ smin)
    (hc_next : mtop < 256 → Nstar ≤ cellsReal (St.coh (mtop + 1)))
    (hc_ev : 1 ≤ mtop → blm σc (r * ((mtop : ℝ) / 256)) ≤ -y0 + σc * x2)
    (hj1 : ∀ n ∈ nList, 1 ≤ jtop n)
    (hs_next : ∀ n ∈ nList, jtop n < n → Nstar ≤ cellsReal (St.semi n (jtop n + 1)))
    (hs_ev : ∀ n ∈ nList, 2 ≤ jtop n → (jtop n : ℝ) * blm (σs n) (r * (1 / (n : ℝ))) ≤ -y0 + σs n * x2) :
    ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < Nstar →
      ∃ σ, smin ≤ σ ∧ (s.nb : ℝ) * blm σ (r * s.frac) ≤ -y0 + σ * x2 := by
  intro s hv hs hlt
  have hcr : cellsReal s < Nstar := lt_of_le_of_lt (cellsReal_le_cells s) hlt
  cases s with
  | start => exact absurd rfl hs
  | coh m =>
    obtain ⟨hm1, hm256⟩ := hv
    have hmtop : m ≤ mtop := by
      by_contra hcon
      have h256 : mtop < 256 := by omega
      have hnext := hc_next h256
      have hmono : cellsReal (St.coh (mtop + 1)) ≤ cellsReal (St.coh m) :=
        cellsReal_coh_mono (by omega)
      linarith
    have hev := hc_ev (by omega)
    have hm' : (m : ℝ) ≤ (mtop : ℝ) := by exact_mod_cast hmtop
    have hlam0 : 0 ≤ r * ((m : ℝ) / 256) := mul_nonneg hr (by positivity)
    have hle : r * ((m : ℝ) / 256) ≤ r * ((mtop : ℝ) / 256) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm' (by norm_num)) hr
    have hb := blm_mono σc (le_trans hsmin hσc) hlam0 hle
    refine ⟨σc, hσc, ?_⟩
    simp only [St.nb, St.frac, Nat.cast_one, one_mul]
    linarith
  | semi n j =>
    obtain ⟨hn, hj2, hjn⟩ := hv
    have h1 := hj1 n hn
    have hjt : j ≤ jtop n := by
      by_contra hcon
      have hnext := hs_next n hn (by omega)
      have hmono := cellsReal_semi_mono n (j := jtop n + 1) (j' := j) (by omega) (by omega)
      linarith
    have hev := hs_ev n hn (by omega)
    have hlam0 : 0 ≤ r * (1 / (n : ℝ)) := mul_nonneg hr (by positivity)
    have hnb : (j : ℝ) ≤ (jtop n : ℝ) := by exact_mod_cast hjt
    have hbnn := blm_nonneg (σs n) (r * (1 / (n : ℝ))) (le_trans hsmin (hσs n hn)) hlam0
    refine ⟨σs n, hσs n hn, ?_⟩
    simp only [St.nb, St.frac]
    have h3 : (j : ℝ) * blm (σs n) (r * (1 / (n : ℝ)))
        ≤ (jtop n : ℝ) * blm (σs n) (r * (1 / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hnb hbnn
    linarith

end GwPaper.Tm
