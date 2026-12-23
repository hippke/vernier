-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqSearchThm
import GwExponent.Algebra.QfMain

/-!
# Part Xq: the Gaussian twin of the Boolean chirp (package `XqChirp`)

Source: brief Xq item 2 (b); `CROSSCORR.md` Cor CC in the Boolean problem's Gaussian twin
`X = μ_θ + Z`, `μ_θ = chirpMean m h θ` (`n = m³` complex samples, `N = m⁶` labels, `‖μ_θ‖² = h²`).
The PSD-gate footprint hypothesis holds at order 8 with `F = 729 Cbox8 h¹⁶ / m⁶` (`qf_main_moment8_chirp`,
unconditional), so the search bound reads `E₀[cost] ≥ (1-α)(π - e^{5ε/2} α̂) m⁶ / (729 Cbox8 h¹⁶ · polylog)`,
i.e. `N / polylog` evaluated tests, for every symmetric search (any lag, any rank), with no hypothesis on the chirp.

* `xq_chirp_energy`: `‖xqChirpSig m h θ‖² = h²` (`m ≥ 1`).
* `xq_chirp_moment8`: the order-8 PSD-gate moment under the uniform label law.
* `xq_unif_prob`: `xqUnif Θ` is a probability measure (nonempty `Θ`).
* `xq_search_chirp`: `xq_search_bound` for the chirp twin.

Proof plan.
* `xq_chirp_energy`: `EuclideanSpace.norm_eq`, `Real.sq_sqrt`; reindex the sum by `Fintype.equivFin` (`Equiv.sum_comp`);
  `CIdx m = Fin (m³) × Fin 2` (`Fintype.sum_prod_type`, `Fin.sum_univ_two`), `cos² + sin² = 1`,
  `(h/√(m³))² = h²/m³` and `∑_{Fin (m³)} 1 = m³` (`Finset.card_fin`, `Nat.cast_pow`).
* `xq_chirp_moment8`: `xqUnif`: `lintegral_smul_measure`, `lintegral_count` (`tsum_fintype`), so the left side is
  `(card)⁻¹ ∑_θ ofReal (r θ ^ 8) = ofReal (eθ (fun θ => r θ ^ 8))` (`ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_div_of_pos`,
  `ENNReal.ofReal_natCast`). With `e := Fintype.equivFin (CIdx m)` and `A' j k := g.A (e j) (e k)`:
  `response g (xqChirpSig m h θ) = qfForm A' (chirpMean m h θ)` (`qf`, `qfForm`, `Fintype.sum_prod_type`,
  `Equiv.sum_comp e.symm`) and `qfFrob A' = frob2 g.A = 1`; then `qf_main_moment8_chirp m hm h A'`.
* `xq_search_chirp`: `haveI := xq_unif_prob (Label m)` (nonempty for `m ≥ 1`: `⟨(⟨0,_⟩, ⟨0,_⟩, ⟨0,_⟩)⟩`);
  `xq_search_bound` with `j = 8`, `F = 729 Cbox8 h¹⁶/m⁶ ≥ 0`, `H = h²` (`xq_chirp_energy`), `s` measurable
  (`measurable_of_finite`: `Label m` is finite with discrete measurable structure).
-/

open MeasureTheory Finset GwExponent.Streaming
open scoped ENNReal

namespace GwExponent.Algebra

theorem xq_chirp_energy (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) :
    ‖xqChirpSig m h θ‖ ^ 2 = h ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [xqChirpSig, Real.norm_eq_abs, sq_abs]
  rw [show (∑ k : Fin (Fintype.card (CIdx m)), (chirpMean m h θ ((Fintype.equivFin (CIdx m)).symm k)) ^ 2)
      = ∑ j : CIdx m, (chirpMean m h θ j) ^ 2 from
    Equiv.sum_comp (Fintype.equivFin (CIdx m)).symm (fun j => (chirpMean m h θ j) ^ 2)]
  rw [Fintype.sum_prod_type]
  have hpos : (0:ℝ) < (m:ℝ)^3 := by positivity
  have : ∀ l : Fin (m^3), ∑ q : Fin 2, (chirpMean m h θ (l, q)) ^ 2 = h^2 / (m:ℝ)^3 := by
    intro l
    rw [Fin.sum_univ_two]
    simp only [chirpMean]
    simp
    have hs := Real.sq_sqrt hpos.le
    have := Real.cos_sq_add_sin_sq (cphase m θ l)
    have hs0 : Real.sqrt ((m:ℝ)^3) ≠ 0 := by positivity
    field_simp
    rw [hs]
    linear_combination (h^2 * (m:ℝ)^3) * this
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem xq_unif_prob (Θ : Type*) [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] : IsProbabilityMeasure (xqUnif Θ) := by
  refine ⟨?_⟩
  have hc : (Fintype.card Θ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [xqUnif, smul_apply, smul_eq_mul]
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)

/-- The response of a gate to the chirp signal is the quadratic form of the reindexed matrix. -/
theorem xq_response_chirp (m : ℕ) (h : ℝ) (g : Gate (Fintype.card (CIdx m))) (θ : Label m) :
    response g (xqChirpSig m h θ) =
      qfForm (fun j k => g.A (Fintype.equivFin (CIdx m) j) (Fintype.equivFin (CIdx m) k))
        (chirpMean m h θ) := by
  set e := Fintype.equivFin (CIdx m)
  unfold response qf qfForm
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [xqChirpSig, e]
  ring

/-- The Frobenius norm is invariant under reindexing. -/
theorem xq_frob_reindex (m : ℕ) (g : Gate (Fintype.card (CIdx m))) :
    qfFrob (fun j k => g.A (Fintype.equivFin (CIdx m) j) (Fintype.equivFin (CIdx m) k)) = 1 := by
  set e := Fintype.equivFin (CIdx m)
  have := g.frob
  unfold frob2 at this
  unfold qfFrob
  rw [Fintype.sum_prod_type, ← this]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp e]

theorem xq_chirp_moment8 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (g : Gate (Fintype.card (CIdx m))) :
    ∫⁻ θ, ENNReal.ofReal (response g (xqChirpSig m h θ) ^ 8) ∂(xqUnif (Label m)) ≤
      ENNReal.ofReal (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) := by
  have : Nonempty (Label m) := ⟨(⟨0, hm⟩, ⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩
  have hcard : (0:ℝ) < Fintype.card (Label m) := by exact_mod_cast Fintype.card_pos
  have h1 : ∫⁻ θ, ENNReal.ofReal (response g (xqChirpSig m h θ) ^ 8) ∂(xqUnif (Label m)) =
      ENNReal.ofReal (eθ (fun θ => response g (xqChirpSig m h θ) ^ 8)) := by
    unfold xqUnif eθ
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_sum_of_nonneg
      (fun θ _ => by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  rw [h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have := qf_main_moment8_chirp m hm h
    (fun j k => g.A (Fintype.equivFin (CIdx m) j) (Fintype.equivFin (CIdx m) k))
  rw [xq_frob_reindex, one_pow, one_mul] at this
  simpa only [xq_response_chirp] using this

theorem xq_search_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : XqSearch (Fintype.card (CIdx m)) ι) (t : ι → ℝ) {Λ ε Θ α αh π : ℝ}
    (hε : 0 < ε) (hεh : 2 * ε ≤ h ^ 2) (hεΛ : ε < Λ) (hΘ : 0 ≤ Θ) (ht : ∀ i, 0 < t i ∧ t i ≤ Θ)
    (hΛ : ∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i))
    (hαh : ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA0 : γ _ (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α)
    (hpow : ENNReal.ofReal π ≤
      ∫⁻ θ, γ _ {x | S.alarm (x + xqChirpSig m h θ)} ∂(xqUnif (Label m))) :
    ENNReal.ofReal ((1 - α) * (π - Real.exp (5 * ε / 2) * αh) /
        xqMass (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) 8 Θ (h ^ 2) Λ ε) ≤
      ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ _) := by
  have : Nonempty (Label m) := ⟨(⟨0, hm⟩, ⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩
  have := xq_unif_prob (Label m)
  exact xq_search_bound S (xqUnif (Label m)) (xqChirpSig m h) (measurable_of_finite _) 8 t
    (F := 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) (H := h ^ 2) (by positivity)
    (fun g => xq_chirp_moment8 m hm h g) (fun θ => (xq_chirp_energy m hm h θ).le)
    hε hεh hεΛ hΘ ht hΛ hαh hα0 hα1 hA0 hpow

end GwExponent.Algebra
