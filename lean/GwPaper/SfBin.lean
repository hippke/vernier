-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaMain

/-!
# Sf package `SfBin`: noncentrality range of an inclination bin

Part Sf. Used by `SfCap`, `SfAct`.

An edge of the certificate belongs to inclination bin `i : Fin M`, `c ∈ [i/M, (i+1)/M]`, and its
rational noncentrality range `[lamLo, lamHi]` brackets `lamGW mb D` at the two bin ends
(`S2CertAt`). Since `lamGW mb D` is monotone on `[0,1]` (`lamGW_monotoneOn`, Sa), every `c` of the
bin has `lamGW mb D c ∈ [lamLo, lamHi]`, which is where `EdgeValid` applies.

## Proof plan
* `sf_bin_unit`: from `hc : i/M ≤ c ≤ (i+1)/M`: `0 ≤ i/M` by `positivity`; `(i+1)/M ≤ 1` by
  `div_le_one_of_le₀` with `(i : ℝ) + 1 ≤ M` (cast of `i.isLt : i < M`, `Nat.cast_le`, `push_cast`)
  and `0 ≤ (M:ℝ)`. (`M > 0` follows from `i : Fin M` but is not needed for these two bounds.)
* `sf_lamGW_nonneg`: unfold `lamGW epsInst gOrient`; every factor is `≥ 0`: `positivity`
  (`epsInst = 2*(24/100)/2960`, `gOrient c = ((1+c²)²/4 + c²)/(8/10)`, `D^2 ≥ 0`, division).
* `sf_lam_in_range`: let `c₀ = i/M`, `c₁ = (i+1)/M`; both in `[0,1]` (`sf_bin_unit` applied to
  `c₀`, `c₁` with `le_refl` and `hc.1.trans hc.2`), `c ∈ [0,1]`; then
  `hlo.trans (lamGW_monotoneOn mb D h₀ hc' hc.1)` and `(lamGW_monotoneOn mb D hc' h₁ hc.2).trans hhi`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_bin_unit {M : ℕ} (i : Fin M) {c : ℝ}
    (hc : c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M)) : c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hc
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hlt : ((i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by
    have h : (i : ℕ) + 1 ≤ M := i.isLt
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / M := div_nonneg hi0 hM
  have h3 : (((i : ℕ) : ℝ) + 1) / M ≤ 1 := div_le_one_of_le₀ hlt hM
  exact ⟨h0.trans h1, h2.trans h3⟩

theorem sf_lamGW_nonneg (mb : ℕ) (D c : ℝ) : 0 ≤ lamGW mb D c := by
  unfold lamGW epsInst gOrient
  positivity

theorem sf_lam_in_range {M : ℕ} (i : Fin M) (mb : ℕ) (D : ℝ) {lo hi : ℝ}
    (hlo : lo ≤ lamGW mb D ((i : ℝ) / M))
    (hhi : lamGW mb D (((i : ℕ) + 1 : ℝ) / M) ≤ hi) {c : ℝ}
    (hc : c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M)) :
    lamGW mb D c ∈ Set.Icc lo hi := by
  have hc0 : c ∈ Set.Icc (0 : ℝ) 1 := sf_bin_unit i hc
  have hb0 : ((i : ℕ) : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 :=
    sf_bin_unit i ⟨le_refl _, hc.1.trans hc.2⟩
  have hb1 : (((i : ℕ) : ℝ) + 1) / M ∈ Set.Icc (0 : ℝ) 1 :=
    sf_bin_unit i ⟨hc.1.trans hc.2, le_refl _⟩
  constructor
  · exact hlo.trans (lamGW_monotoneOn mb D hb0 hc0 hc.1)
  · exact (lamGW_monotoneOn mb D hc0 hb1 hc.2).trans hhi

end GwPaper.Sg
