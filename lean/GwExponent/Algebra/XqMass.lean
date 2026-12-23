-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqMarkov
import GwExponent.Algebra.XqMassAux

/-!
# Part Xq: Thm CC (ii), the footprint mass from a pair-response moment (package `XqMass`)

Source: `CROSSCORR.md` Thm CC (ii), Step 4, with the analytic input replaced
(brief Xq item 2) by the gate footprint hypothesis of `exponent_twelve` at a generic order `j`:
`∀ g : Gate d, ∫⁻ ofReal (response g (s l) ^ j) dμ ≤ ofReal F` (PSD gates only). For `frob2 A = 1`,
`a0 > 0`, `t > 0`, `4 t a0 ≤ 1`, `ε > 0`, `s⋆ > 0`:
  `μ {l : s l ∈ footprint} ≤ F (1/(a0² s⋆^j) + (2t/ε)^j + (8 t² a0/ε)^j)`.
Counts: (a) union over the `≤ 1/a0²` big eigen-directions of `{s⋆ < ⟪uᵢ, s⟫²}` (rank-one gates `uᵢuᵢᵀ`);
(b) `φ > ε` forces `t sᵀA_s⁺s > ε/2` or `4t² sᵀA_s²s > ε/2` (`xq_phi_split`); `A_s⁺ = ∑_{small} aᵢ⁺ uᵢuᵢᵀ`
has `‖·‖_F ≤ 1`, `A_s² = ∑_{small} aᵢ² uᵢuᵢᵀ` has `‖·‖_F ≤ a0`; Markov for each (`xq_markov_psd`).
No PSD hypothesis on `A`: only PSD kernels are fed to the moment hypothesis.

Proof plan (`u := hA.eigenvectorBasis`, `a := hA.eigenvalues`, `∑ aᵢ² = 1` by `QuadMGF.frob2_eq_sum_eigenvalues`).
1. Set inclusion: `{l | xqFoot ..} ⊆ (⋃ i ∈ xqBig a a0, {s⋆ < qf (xqWMat u (Pi.single i 1)) (s l)})
   ∪ {ε/(2t) < qf (xqWMat u cpos) (s l)} ∪ {ε/(8t²) < qf (xqWMat u csq) (s l)}` with the weights of `XqMassAux`
   (`xq_wmat_qf`: `qf (xqWMat u (Pi.single i 1)) v = ⟪uᵢ,v⟫²` by `Finset.sum_pi_single'`; `xq_phi_split`;
   if `t q⁺ ≤ ε/2` and `4t² q₂ ≤ ε/2` then `φ ≤ ε`).
2. `measure_union_le`, `measure_biUnion_finset_le`; each piece by `xq_markov_psd` with `xq_wmat_psd`
   (weights `≥ 0`) and `xq_wmat_frob`: rank one `frob2 = 1` ⇒ `F / s⋆^j`; `cpos`: `√(∑ cpos²) ≤ 1`
   (`xq_wpos_sq`, `Real.sqrt_le_one`) ⇒ `≤ F (2t/ε)^j`; `csq`: `√(∑ csq²) ≤ a0` (`xq_wsq_sq`, `Real.sqrt_le_sqrt`,
   `Real.sqrt_sq`) ⇒ `≤ F (8t² a0/ε)^j` (monotonicity `pow_le_pow_left₀`, `div` algebra).
3. Big union: `∑_{big} F/s⋆^j = #big · F/s⋆^j ≤ F/(a0² s⋆^j)` (`xq_card_big`, `∑ aᵢ² = 1`).
4. Sum the three bounds in `ℝ≥0∞` (`ENNReal.ofReal_add`, nonnegativity) and `ENNReal.ofReal_le_ofReal`.
`xq_gate_mass`: unfold `XqGate.foot`; `xq_footprint_mass` with `hA := g.symm`, `g.frob`, `a0 = 1/(4t)` (`4 t a0 = 1`),
`s⋆ = xqSStar ε H Λ > 0`; then `1/(a0² s⋆^j) = 16 t² (HΛ/ε²)^j`, `8 t² a0/ε = 2t/ε` (`field_simp`, `div_pow`),
and monotonicity in `t ≤ Θ` (`pow_le_pow_left₀`, `t² ≤ Θ²`); `xqMass` unfolds to the bound.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {Λs : Type*} [MeasurableSpace Λs]

/-- Markov bound for a rank-one gate `uᵢuᵢᵀ`: `μ {c < ⟪uᵢ, s l⟫²} ≤ F / c^j`. -/
private lemma xq_mass_rank1 (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ}
    (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (i : Fin d) {c : ℝ} (hc : 0 < c) :
    μ {l | c < inner ℝ (u i) (s l) ^ 2} ≤ ENNReal.ofReal (F * (1 / c) ^ j) := by
  have h := xq_markov_psd μ s hs hF hfoot (xqWMat u (Pi.single i 1))
    (xq_wmat_psd u _ fun k => by by_cases h : k = i <;> simp [h]) hc
  have hq : ∀ v, qf (xqWMat u (Pi.single i 1)) v = inner ℝ (u i) v ^ 2 := fun v => by
    rw [xq_wmat_qf]
    simp [Pi.single_apply]
  have hf : frob2 (xqWMat u (Pi.single i 1)) = 1 := by
    rw [xq_wmat_frob]
    simp [Pi.single_apply]
  simp only [hq, hf, Real.sqrt_one] at h
  exact h

/-- Markov bound for a nonnegative weight vector with `∑ cᵢ² ≤ B²` (`B ≥ 0`). -/
private lemma xq_mass_weights (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ}
    (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (u : OrthonormalBasis (Fin d) ℝ (Sp d)) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) {B c : ℝ}
    (hB : 0 ≤ B) (hwB : ∑ i, w i ^ 2 ≤ B ^ 2) (hc : 0 < c) :
    μ {l | c < ∑ i, w i * inner ℝ (u i) (s l) ^ 2} ≤ ENNReal.ofReal (F * (B / c) ^ j) := by
  have h := xq_markov_psd μ s hs hF hfoot (xqWMat u w) (xq_wmat_psd u w hw) hc
  simp only [xq_wmat_qf, xq_wmat_frob] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hF))
  have hsq : Real.sqrt (∑ i, w i ^ 2) ≤ B := by
    calc Real.sqrt (∑ i, w i ^ 2) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hwB
      _ = B := Real.sqrt_sq hB
  exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hc.le)
    (div_le_div_of_nonneg_right hsq hc.le) j

theorem xq_footprint_mass (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hA1 : frob2 A = 1) {a0 t ε sStar : ℝ}
    (ha0 : 0 < a0) (ht : 0 < t) (hta : 4 * t * a0 ≤ 1) (hε : 0 < ε) (hsStar : 0 < sStar) :
    μ {l | xqFoot hA a0 t ε sStar (s l)} ≤
      ENNReal.ofReal (F * (1 / (a0 ^ 2 * sStar ^ j) + (2 * t / ε) ^ j + (8 * t ^ 2 * a0 / ε) ^ j)) := by
  classical
  set u := hA.eigenvectorBasis with hu
  set a := hA.eigenvalues with ha
  have hsum : ∑ i, a i ^ 2 = 1 := by
    rw [← QuadMGF.frob2_eq_sum_eigenvalues A hA, hA1]
  set cpos : Fin d → ℝ := fun i => if i ∈ xqSmall a a0 then max (a i) 0 else 0 with hcpos
  set csq : Fin d → ℝ := fun i => if i ∈ xqSmall a a0 then a i ^ 2 else 0 with hcsq
  have hcpos0 : ∀ i, 0 ≤ cpos i := fun i => by
    simp only [hcpos]; split_ifs <;> simp
  have hcsq0 : ∀ i, 0 ≤ csq i := fun i => by
    simp only [hcsq]; split_ifs <;> positivity
  have hc2 : 0 < ε / (2 * t) := by positivity
  have hc3 : 0 < ε / (8 * t ^ 2) := by positivity
  -- set inclusion
  have hsub : {l | xqFoot hA a0 t ε sStar (s l)} ⊆
      (⋃ i ∈ xqBig a a0, {l | sStar < inner ℝ (u i) (s l) ^ 2}) ∪
      {l | ε / (2 * t) < ∑ i, cpos i * inner ℝ (u i) (s l) ^ 2} ∪
      {l | ε / (8 * t ^ 2) < ∑ i, csq i * inner ℝ (u i) (s l) ^ 2} := by
    intro l hl
    rcases hl with ⟨i, hi, hlt⟩ | hφ
    · exact Or.inl (Or.inl (Set.mem_biUnion hi hlt))
    · by_contra hn
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_lt] at hn
      obtain ⟨⟨_, h2⟩, h3⟩ := hn
      have hsplit := xq_phi_split a (xqCoord hA (s l)) ht.le hta
      have hq1 : t * ∑ i, cpos i * xqCoord hA (s l) i ^ 2 ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left h2 ht.le
        calc _ ≤ t * (ε / (2 * t)) := this
          _ = ε / 2 := by field_simp
      have hq2 : 4 * t ^ 2 * ∑ i, csq i * xqCoord hA (s l) i ^ 2 ≤ ε / 2 := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 4 * t ^ 2)
        calc _ ≤ 4 * t ^ 2 * (ε / (8 * t ^ 2)) := this
          _ = ε / 2 := by field_simp; ring
      have hφle : xqPhi a a0 t (xqCoord hA (s l)) ≤ ε := by linarith
      exact absurd hφ (not_lt.2 hφle)
  have hbig : μ (⋃ i ∈ xqBig a a0, {l | sStar < inner ℝ (u i) (s l) ^ 2}) ≤
      ENNReal.ofReal (F * (1 / (a0 ^ 2 * sStar ^ j))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ i ∈ xqBig a a0, μ {l | sStar < inner ℝ (u i) (s l) ^ 2}
        ≤ ∑ _i ∈ xqBig a a0, ENNReal.ofReal (F * (1 / sStar) ^ j) :=
          Finset.sum_le_sum fun i _ => xq_mass_rank1 μ s hs hF hfoot u i hsStar
      _ = ENNReal.ofReal ((xqBig a a0).card * (F * (1 / sStar) ^ j)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard := xq_card_big a ha0
          rw [hsum] at hcard
          have : F * (1 / (a0 ^ 2 * sStar ^ j)) = 1 / a0 ^ 2 * (F * (1 / sStar) ^ j) := by
            rw [one_div_pow]; field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hpos : μ {l | ε / (2 * t) < ∑ i, cpos i * inner ℝ (u i) (s l) ^ 2} ≤
      ENNReal.ofReal (F * (2 * t / ε) ^ j) := by
    have h := xq_mass_weights μ s hs hF hfoot u cpos hcpos0 zero_le_one
      (by rw [one_pow]; exact (xq_wpos_sq a a0).trans hsum.le) hc2
    have e : 1 / (ε / (2 * t)) = 2 * t / ε := by field_simp
    simpa [e] using h
  have hsq : μ {l | ε / (8 * t ^ 2) < ∑ i, csq i * inner ℝ (u i) (s l) ^ 2} ≤
      ENNReal.ofReal (F * (8 * t ^ 2 * a0 / ε) ^ j) := by
    have h := xq_mass_weights μ s hs hF hfoot u csq hcsq0 ha0.le
      ((xq_wsq_sq a ha0.le).trans (by rw [hsum, mul_one])) hc3
    have e : a0 / (ε / (8 * t ^ 2)) = 8 * t ^ 2 * a0 / ε := by field_simp
    rw [e] at h
    exact h
  have hnn1 : 0 ≤ F * (1 / (a0 ^ 2 * sStar ^ j)) := by positivity
  have hnn2 : 0 ≤ F * (2 * t / ε) ^ j := by positivity
  have hnn3 : 0 ≤ F * (8 * t ^ 2 * a0 / ε) ^ j := by positivity
  calc μ {l | xqFoot hA a0 t ε sStar (s l)}
      ≤ μ ((⋃ i ∈ xqBig a a0, {l | sStar < inner ℝ (u i) (s l) ^ 2}) ∪
          {l | ε / (2 * t) < ∑ i, cpos i * inner ℝ (u i) (s l) ^ 2} ∪
          {l | ε / (8 * t ^ 2) < ∑ i, csq i * inner ℝ (u i) (s l) ^ 2}) := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add hbig hpos)) hsq)
    _ = ENNReal.ofReal (F * (1 / (a0 ^ 2 * sStar ^ j)) + F * (2 * t / ε) ^ j +
          F * (8 * t ^ 2 * a0 / ε) ^ j) := by
        rw [ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3, ENNReal.ofReal_add hnn1 hnn2]
    _ = _ := by congr 1; ring

/-- Gate form with `a0 = 1/(4t)` and `s⋆ = ε²/(HΛ)`, bounded by `xqMass F j Θ H Λ ε` for `t ≤ Θ`. -/
theorem xq_gate_mass (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (g : XqGate d) {t ε H Λ Θ : ℝ} (ht : 0 < t) (htΘ : t ≤ Θ) (hε : 0 < ε) (hH : 0 < H) (hΛ : 0 < Λ) :
    μ {l | g.foot t ε H Λ (s l)} ≤ ENNReal.ofReal (xqMass F j Θ H Λ ε) := by
  have hsS : 0 < xqSStar ε H Λ := by unfold xqSStar; positivity
  have ha0 : 0 < 1 / (4 * t) := by positivity
  have hmass := xq_footprint_mass μ s hs hF hfoot g.symm g.frob ha0 ht
    (le_of_eq (by field_simp)) hε hsS
  refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold xqMass
  have hΘ : 0 < Θ := lt_of_lt_of_le ht htΘ
  have e1 : 1 / ((1 / (4 * t)) ^ 2 * xqSStar ε H Λ ^ j) = 16 * t ^ 2 * (H * Λ / ε ^ 2) ^ j := by
    have hP : 0 < (H * Λ / ε ^ 2) ^ j := by positivity
    have : xqSStar ε H Λ ^ j = ((H * Λ / ε ^ 2) ^ j)⁻¹ := by
      unfold xqSStar; rw [← inv_pow, inv_div]
    rw [this]
    field_simp
    norm_num
  have e2 : 8 * t ^ 2 * (1 / (4 * t)) / ε = 2 * t / ε := by field_simp; ring
  rw [e1, e2]
  have h1 : 16 * t ^ 2 * (H * Λ / ε ^ 2) ^ j ≤ 16 * Θ ^ 2 * (H * Λ / ε ^ 2) ^ j := by
    have : t ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ ht.le htΘ 2
    have : 0 ≤ (H * Λ / ε ^ 2) ^ j := by positivity
    nlinarith
  have h2 : (2 * t / ε) ^ j ≤ (2 * Θ / ε) ^ j :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hε.le) j
  exact mul_le_mul_of_nonneg_left (by linarith) hF

end GwExponent.Algebra
