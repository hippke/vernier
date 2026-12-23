-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqRank1

/-!
# Part Xq: Markov bounds from the pair-response moment hypothesis (package `XqMarkov`)

Source: brief Xq item 2 (the footprint input is the pair-response moment of `exponent_twelve`, generic order `j`):
`hfoot : ∀ g : Gate d, ∫⁻ ofReal (response g (s l) ^ j) dμ ≤ ofReal F`. Then for every gate and `c > 0`
  `μ {c < response g (s l)} ≤ F / c^j`,
and for every PSD `M` (any Frobenius norm)
  `μ {c < qf M (s l)} ≤ F (√(frob2 M) / c)^j`.

Proof plan.
* `xq_markov_gate`: `f l := ofReal (response g (s l) ^ j)` is measurable (`continuous_response g`, `hs`).
  `{c < r} ⊆ {ofReal (c^j) ≤ f}` (`pow_le_pow_left₀ hc.le h.le j`, `ENNReal.ofReal_le_ofReal`); `measure_mono`;
  `MeasureTheory.mul_meas_ge_le_lintegral₀ hf.aemeasurable (ofReal (c^j))` gives
  `ofReal (c^j) * μ {ofReal (c^j) ≤ f} ≤ ∫⁻ f ≤ ofReal F`; divide by `ofReal (c^j) ∈ (0, ∞)`
  (`ENNReal.le_div_iff_mul_le`, `mul_comm`) and `ENNReal.ofReal_div_of_pos (pow_pos hc j)`.
  (No hypothesis `j ≥ 1` is needed: for `j = 0` the bound is `μ univ ≤ F`.)
* `xq_markov_psd`: if `frob2 M = 0` then `M = 0` (`Finset.sum_eq_zero_iff_of_nonneg`, `pow_eq_zero_iff`), so
  `qf M = 0` and the set is empty. Otherwise `xq_gate_of_psd` gives `g` with `qf M v = √f · response g v`;
  `{c < qf M (s l)} = {c/√f < response g (s l)}` and `xq_markov_gate` with `c/√f`; `(c/√f)^j` algebra
  (`div_pow`, `div_div_eq_mul_div`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace GwExponent.Algebra

variable {d : ℕ} {Λs : Type*} [MeasurableSpace Λs]

theorem xq_markov_gate (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (g : Gate d) {c : ℝ} (hc : 0 < c) :
    μ {l | c < response g (s l)} ≤ ENNReal.ofReal (F / c ^ j) := by
  have hpow : 0 < c ^ j := pow_pos hc j
  have hf : Measurable fun l => ENNReal.ofReal (response g (s l) ^ j) :=
    ((((continuous_response g).measurable.comp hs).pow_const j)).ennreal_ofReal
  have hsub : {l | c < response g (s l)} ⊆
      {l | ENNReal.ofReal (c ^ j) ≤ ENNReal.ofReal (response g (s l) ^ j)} := by
    intro l hl
    have hl' : c < response g (s l) := hl
    show ENNReal.ofReal (c ^ j) ≤ ENNReal.ofReal (response g (s l) ^ j)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc.le hl'.le j)
  have hmk := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := μ) hf.aemeasurable
    (ENNReal.ofReal (c ^ j))
  have hle : ENNReal.ofReal (c ^ j) * μ {l | c < response g (s l)} ≤ ENNReal.ofReal F :=
    calc ENNReal.ofReal (c ^ j) * μ {l | c < response g (s l)}
        ≤ ENNReal.ofReal (c ^ j) *
            μ {l | ENNReal.ofReal (c ^ j) ≤ ENNReal.ofReal (response g (s l) ^ j)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ := hmk
      _ ≤ ENNReal.ofReal F := hfoot g
  rw [ENNReal.ofReal_div_of_pos hpow]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpow).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm] at hle)

theorem xq_markov_psd (μ : Measure Λs) (s : Λs → Sp d) (hs : Measurable s) {j : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (hfoot : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤ ENNReal.ofReal F)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef) {c : ℝ} (hc : 0 < c) :
    μ {l | c < qf M (s l)} ≤ ENNReal.ofReal (F * (Real.sqrt (frob2 M) / c) ^ j) := by
  have hf0 : 0 ≤ frob2 M :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg (M i k)
  rcases hf0.eq_or_lt with hz | hpos
  · -- zero Frobenius norm: `M = 0`, so the set is empty
    have hM0 : ∀ i k, M i k = 0 := by
      intro i k
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg (M i k))).1 hz.symm i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (M i k))).1 h1 k
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    have hq : ∀ l, qf M (s l) = 0 := fun l => by simp [qf, hM0]
    have hset : {l | c < qf M (s l)} = ∅ := by
      ext l
      simp [hq l, hc.le]
    rw [hset, measure_empty]
    exact zero_le
  · -- positive norm: rescale to a gate
    obtain ⟨g, hg⟩ := xq_gate_of_psd M hM hpos
    have hsq : 0 < Real.sqrt (frob2 M) := Real.sqrt_pos.2 hpos
    have hset : {l | c < qf M (s l)} = {l | c / Real.sqrt (frob2 M) < response g (s l)} := by
      ext l
      simp only [Set.mem_ofPred_eq, hg]
      rw [div_lt_div_iff_of_pos_right hsq]
    have hbound := xq_markov_gate μ s hs hF hfoot g (div_pos hc hsq)
    rw [hset]
    refine hbound.trans (le_of_eq ?_)
    congr 1
    have hinv : Real.sqrt (frob2 M) / c = (c / Real.sqrt (frob2 M))⁻¹ := (inv_div _ _).symm
    rw [hinv, inv_pow, div_eq_mul_inv]

end GwExponent.Algebra
