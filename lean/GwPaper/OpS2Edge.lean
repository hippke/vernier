-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpS2Prior
import GwPaper.OpProdCapLe
import GwPaper.OpProdCapMass
import GwPaper.OpProdCapEnergy

/-!
# OpS2Edge: a valid physical edge gives the `hact` clause of Theorem S2

## Proof plan
* `op_lamRGW_mono`, `op_lamLGW_anti`: `aR2` is monotone on `[0, ∞)` (`(1+c)⁴`, `pow_le_pow_left₀`), `aL2` antitone on
  `[0, 1]` (`(1−c)⁴` with `0 ≤ 1 − c`); the prefactor `εInst mb / D² ≥ 0`.
* `op_edge_hact`: fix `c ∈ [cLo, cHi]`; `λR := lamRGW mb D c ∈ [lamRLo, lamRHi]` and `λL := lamLGW mb D c ∈ [lamLLo, lamLHi]` by the
  monotonicity lemmas and the four range hypotheses. Apply `hv λR _ λL _`. Trivial branch: `Or.inl`. Otherwise
  `Or.inr ⟨mR mL, eR sL + sR eL, p0, …⟩`; for every `δ > 0` take `h' = prodCap H1 H2` (independent of `δ`):
  `Reg` from `op_prodCap_reg`, nonnegativity `op_prodCap_nonneg`, `h' ≤ Lmix`: `op_lmix_physGW` and `Prof2.le_ell` (as in
  `op_prodCap_le_lmix`; the profiles are at `λR = lamRGW mb D c`, `λL = lamLGW mb D c`), mass:
  `op_prodCap_mass` and `mR mL ≤ mass2 H1 · mass2 H2` (`mul_le_mul` with `0 ≤ mR`, `0 ≤ mass2`), minus `δ`; energy:
  `op_prodCap_energy` and `en2 H1 sq2 H2 + sq2 H1 en2 H2 ≤ eR sL + sR eL` (`mul_le_mul`, nonnegativity lemmas of OpProdCapEnergy).
  The coefficient inequalities are copied from `EdgePhysValid`.
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped BigOperators ENNReal NNReal

namespace GwPaper.Op

theorem op_lamRGW_mono (mb : ℕ) (D : ℝ) : MonotoneOn (lamRGW mb D) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hε : 0 < Sg.epsInst := by unfold Sg.epsInst; norm_num
  have hk : 0 ≤ Sg.epsInst * (mb : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg mb)
  have h1 : aR2 a ≤ aR2 b := by
    unfold aR2
    have : (1 + a) ^ 4 ≤ (1 + b) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    exact div_le_div_of_nonneg_right this (by norm_num)
  unfold lamRGW
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk) (by positivity)

theorem op_lamLGW_anti (mb : ℕ) (D : ℝ) : AntitoneOn (lamLGW mb D) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hε : 0 < Sg.epsInst := by unfold Sg.epsInst; norm_num
  have hk : 0 ≤ Sg.epsInst * (mb : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg mb)
  have h1 : aL2 b ≤ aL2 a := by
    unfold aL2
    have : (1 - b) ^ 4 ≤ (1 - a) ^ 4 := pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) 4
    exact div_le_div_of_nonneg_right this (by norm_num)
  unfold lamLGW
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk) (by positivity)

theorem op_edge_hact {D : ℝ} (hD : 0 < D) (mb : ℕ) (e : EdgePhysQ) (hv : EdgePhysValid e) {cLo cHi : ℝ}
    (h0 : 0 ≤ cLo) (h1 : cHi ≤ 1)
    (hR1 : (e.lamRLo : ℝ) ≤ lamRGW mb D cLo) (hR2 : lamRGW mb D cHi ≤ e.lamRHi)
    (hL1 : (e.lamLLo : ℝ) ≤ lamLGW mb D cHi) (hL2 : lamLGW mb D cLo ≤ e.lamLHi) :
    ∀ c ∈ Set.Icc cLo cHi, ((e.u : ℝ) ≤ 0 ∧ (e.u : ℝ) + e.sAct ≤ 0) ∨
      ∃ (H0 E p₀ : ℝ), 0 ≤ H0 ∧ 0 ≤ E ∧ 0 < p₀ ∧ p₀ < 1 ∧
        (∀ δ > 0, ∃ (h' : V4 → ℝ) (Bh' Bd' : ℝ), GWCeiling.Q10.Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧
          (∀ y, h' y ≤ GWCeiling.Q11.Lmix ((priorPhysGW D c).map (Sg.Ack mb)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(GWCeiling.Q10.μn 4) ∧
          ∫ z, ∑ i, GWCeiling.Q10.grad h' z i ^ 2 ∂(GWCeiling.Q10.μn 4) ≤ E) ∧
        (let v₀ := Real.sqrt (p₀ * (1 - p₀))
         let v₁ := (1 / 2 - p₀) / v₀
         let σ := Real.sqrt ((e.cF : ℝ) * E)
         (e.u : ℝ) ≤ (v₁ * p₀ - v₀) * σ ∧ (e.sAct : ℝ) ≤ H0 - v₁ * σ) := by
  intro c hc
  have hc0 : 0 ≤ c := h0.trans hc.1
  have hc1 : c ≤ 1 := hc.2.trans h1
  have hRm : lamRGW mb D c ∈ Set.Icc (e.lamRLo : ℝ) e.lamRHi :=
    ⟨hR1.trans (op_lamRGW_mono mb D h0 hc0 hc.1), (op_lamRGW_mono mb D hc0 (hc0.trans hc.2) hc.2).trans hR2⟩
  have hLm : lamLGW mb D c ∈ Set.Icc (e.lamLLo : ℝ) e.lamLHi :=
    ⟨hL1.trans (op_lamLGW_anti mb D ⟨hc0, hc1⟩ ⟨hc0.trans hc.2, h1⟩ hc.2),
      (op_lamLGW_anti mb D ⟨h0, hc1.trans' (hc.1)⟩ ⟨hc0, hc1⟩ hc.1).trans hL2⟩
  rcases hv _ hRm _ hLm with hT | ⟨mR0, mL0, sR0, sL0, eR0, eL0, p0pos, p0lt, ⟨H1, H2, P1, P2, m1, m2, s1, s2, e1, e2⟩, hcoef⟩
  · exact Or.inl hT
  refine Or.inr ⟨(e.mR : ℝ) * e.mL, (e.eR : ℝ) * e.sL + (e.sR : ℝ) * e.eL, e.p0, mul_nonneg mR0 mL0,
    add_nonneg (mul_nonneg eR0 sL0) (mul_nonneg sR0 eL0), p0pos, p0lt, ?_, hcoef⟩
  intro δ hδ
  obtain ⟨Bh, Bd, hreg⟩ := op_prodCap_reg P1 P2
  refine ⟨prodCap H1 H2, Bh, Bd, hreg, op_prodCap_nonneg P1 P2, ?_, ?_, ?_⟩
  · intro y
    rw [op_lmix_physGW mb hD c y]
    have hR : 0 ≤ circR y := by unfold circR; positivity
    have hL : 0 ≤ circL y := by unfold circL; positivity
    have a1 := P1.le_ell _ hR
    have a2 := P2.le_ell _ hL
    have a3 := P2.le_ell _ hR
    have a4 := P1.le_ell _ hL
    have n1 := P1.nonneg (circR y)
    have n2 := P2.nonneg (circL y)
    have n3 := P2.nonneg (circR y)
    have n4 := P1.nonneg (circL y)
    unfold prodCap
    have b1 := mul_le_mul a1 a2 n2 (n1.trans a1)
    have b2 := mul_le_mul a3 a4 n4 (n3.trans a3)
    linarith
  · rw [op_prodCap_mass P1 P2]
    have := mul_le_mul m1 m2 mL0 (op_mass2_nonneg P1)
    linarith
  · refine (op_prodCap_energy P1 P2).trans ?_
    exact add_le_add (mul_le_mul e1 s2 (op_sq2_nonneg _) eR0) (mul_le_mul s1 e2 (op_en2_nonneg _) sR0)

end GwPaper.Op
