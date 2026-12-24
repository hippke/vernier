-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SfCap

/-!
# Sf package `SfAct`: one certificate edge gives the `hact` clause

Part Sf. Used by `SfTransfer`.

For an edge `e` of inclination bin `i : Fin M` at a checkpoint of `mb` instants, the clauses of
`S2CertAt` (`e.cF = 3 / mb`, the two bin inequalities, `EdgeValid e`) give the `hact` clause of
`GWCeiling.Q12.powerS2_lt_of_cert_region` for this edge, with prior `νGW`, amplitude map `Ack mb`,
frame constant `3 / mb` (real), tangent coefficients `e.u`, `e.sAct` (cast to `ℝ`), knot `p₀ = e.p0`.

## Proof plan (≈ 40 lines)
1. `intro c hc`; `have hlam := sf_lam_in_range i mb D hlo hhi hc` (so `lamGW mb D c ∈ [lamLo, lamHi]`).
2. `have hcFr : ((e.cF : ℚ) : ℝ) = 3 / (mb : ℝ) := by rw [hcF]; unfold lamCert; push_cast; ring`
   (`Rat.cast_div`, `Rat.cast_natCast`, `Rat.cast_ofNat`).
3. `rcases hval _ hlam with htriv | ⟨H0, E, hH0, hE, hp0, hp1, ht, hs, ht0, hst, hH0le, hEle, hb⟩`.
   * trivial branch: `exact Or.inl htriv`.
   * cap branch: `refine Or.inr ⟨H0, E, e.p0, hH0, hE, hp0, hp1,
       sf_cap_family mb hD c ht hs ht0 hst hH0le hEle, ?_⟩`;
     the remaining `let` block: `simp only [] at hb ⊢` (or `intro`/`dsimp only`), `rw [← hcFr]`,
     `exact hb` (the two blocks differ only in `σ = √(cF E)` with `cF` written as `3/mb` vs `↑e.cF`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sf_act_edge (e : EdgeQ) (mb : ℕ) {D : ℝ} (hD : 0 < D) {M : ℕ} (i : Fin M)
    (hcF : e.cF = lamCert / (mb : ℚ))
    (hlo : (e.lamLo : ℝ) ≤ lamGW mb D ((i : ℝ) / M))
    (hhi : lamGW mb D (((i : ℕ) + 1 : ℝ) / M) ≤ e.lamHi)
    (hval : EdgeValid e) :
    ∀ c ∈ Set.Icc ((i : ℝ) / M) (((i : ℕ) + 1 : ℝ) / M),
      ((e.u : ℝ) ≤ 0 ∧ (e.u : ℝ) + (e.sAct : ℝ) ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : (Fin 4 → ℝ) → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧
          (∀ y, h' y ≤ GWCeiling.Q11.Lmix ((GWCeiling.Q12.depthPrior νGW D c).map (Ack mb)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
          ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt (3 / (mb : ℝ) * E)
         (e.u : ℝ) ≤ (v₁ * p₀ - v₀) * σ ∧ (e.sAct : ℝ) ≤ H0 - v₁ * σ) := by
  intro c hc
  have hlam := sf_lam_in_range i mb D hlo hhi hc
  have hcFr : ((e.cF : ℚ) : ℝ) = 3 / (mb : ℝ) := by
    rw [hcF]; unfold lamCert; push_cast; ring
  rcases hval _ hlam with htriv | ⟨H0, E, hH0, hE, hp0, hp1, ht, hs, ht0, hst, hH0le, hEle, hb⟩
  · exact Or.inl htriv
  · refine Or.inr ⟨H0, E, e.p0, hH0, hE, hp0, hp1,
      sf_cap_family mb hD c ht hs ht0 hst hH0le hEle, ?_⟩
    simp only [] at hb ⊢
    rw [← hcFr]
    exact hb

end GwPaper.Sg
