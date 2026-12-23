-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XqSearchThm

/-!
# Part Xq: asymptotic form, `E₀[cost] ≥ c D^{12-δ}` (package `XqAsymp`)

Source: `CROSSCORR.md` Cor CC ("n²/polylog"), in the format of `exponent_twelve`.
Fixed: moment order `j`, polylog exponent `c`, footprint constant `C₀`, slack `ε > 0`, null alarm level `α < 1`,
proxy budget `α̂` and power `π` with `e^{5ε/2} α̂ < π`, exponent loss `δ > 0`. Then for all `D ≥ D₀`, every
symmetric search facing a family with `∫ ν_g^j ≤ C₀ D^{-12}` (PSD gates), energy `H ≤ (log D)^c`, Chernoff
parameters `tᵢ ≤ (log D)^c` and rarity `Λ ≤ (log D)^c` has `E₀[cost] ≥ c_δ D^{12-δ}`.
Unlike `exponent_twelve` there is no bound on the number of gates or on the clause sizes (no stability step).

Proof plan. Put `L = log D` (`D ≥ e`, so `L ≥ 1`), `c' = |c|`, `Cw = max C₀ 1`. Apply `xq_search_bound` with
`F = Cw D^{-12}` (`hfoot` weakens: `C₀ ≤ Cw`), `Θ = L^c ≥ 0`. Bound
`xqMass F j L^c H Λ ε ≤ Cw K D^{-12} L^{c'(2+2j)}`, `K = 16/ε^{2j} + 2^{j+1}/ε^j`, using `L^c ≤ L^{c'}`,
`H, Λ ≤ L^{c'}`, `L^{c'·e} ≤ L^{c'(2+2j)}` for `e ≤ 2+2j` (`Real.rpow_le_rpow_of_exponent_le`, `L ≥ 1`),
monotonicity of `xqMass` in `Θ, H, Λ ≥ 0`. Eventually `L^{c'(2+2j)} ≤ D^δ`
(`(isLittleO_log_rpow_rpow_atTop _ hδ')`-type lemma: `Real.isLittleO_log_rpow_rpow_atTop`, or
`tendsto_log_div_rpow`-style, via `Filter.eventually_atTop`). Then
`(1-α)(π - e^{5ε/2}α̂)/xqMass ≥ c_δ D^{12-δ}` with `c_δ = (1-α)(π - e^{5ε/2}α̂)/(Cw K) > 0`
(`div_le_div_of_nonneg_left`, `Real.rpow_add`, `Real.rpow_neg`); `ENNReal.ofReal_le_ofReal` and `le_trans`.
`D₀ = max (Real.exp 1) D₁`.
-/

open MeasureTheory Finset Filter
open scoped ENNReal

namespace GwExponent.Algebra

/-- Mass bound with all parameters dominated by `M ≥ 1`: `xqMass F j Θ H Λ ε ≤ F K M^(2+2j)`. -/
private lemma xqMass_le_aux (j : ℕ) {F Θ H Λ ε M : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) (hΘ : 0 ≤ Θ)
    (hΘM : Θ ≤ M) (hH : 0 ≤ H) (hHM : H ≤ M) (hΛ : 0 ≤ Λ) (hΛM : Λ ≤ M) (hM : 1 ≤ M) :
    xqMass F j Θ H Λ ε ≤ F * ((16 / ε ^ (2 * j) + 2 ^ (j + 1) / ε ^ j) * M ^ (2 + 2 * j)) := by
  unfold xqMass
  have hM0 : 0 ≤ M := by linarith
  have h1 : (H * Λ / ε ^ 2) ^ j ≤ (M * M / ε ^ 2) ^ j :=
    pow_le_pow_left₀ (by positivity) (by gcongr) j
  have h2 : (2 * Θ / ε) ^ j ≤ (2 * M / ε) ^ j :=
    pow_le_pow_left₀ (by positivity) (by gcongr) j
  have hεj : 0 < ε ^ j := pow_pos hε j
  have hε2j : 0 < ε ^ (2 * j) := pow_pos hε _
  have e1 : (M * M / ε ^ 2) ^ j = M ^ (2 * j) / ε ^ (2 * j) := by
    rw [div_pow, ← pow_mul, ← sq, ← pow_mul, mul_comm 2 j]
  have e2 : (2 * M / ε) ^ j = 2 ^ j * M ^ j / ε ^ j := by rw [div_pow, mul_pow]
  have hMj : M ^ j ≤ M ^ (2 + 2 * j) := pow_le_pow_right₀ hM (by omega)
  have hM2 : M ^ 2 * M ^ (2 * j) = M ^ (2 + 2 * j) := by rw [← pow_add]
  have hΘ2 : Θ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hΘ hΘM 2
  have step : 16 * Θ ^ 2 * (H * Λ / ε ^ 2) ^ j + 2 * (2 * Θ / ε) ^ j ≤
      (16 / ε ^ (2 * j) + 2 ^ (j + 1) / ε ^ j) * M ^ (2 + 2 * j) := by
    calc 16 * Θ ^ 2 * (H * Λ / ε ^ 2) ^ j + 2 * (2 * Θ / ε) ^ j
        ≤ 16 * M ^ 2 * (M ^ (2 * j) / ε ^ (2 * j)) + 2 * (2 ^ j * M ^ j / ε ^ j) := by
          rw [← e1, ← e2]
          gcongr
      _ = 16 / ε ^ (2 * j) * (M ^ 2 * M ^ (2 * j)) + 2 ^ (j + 1) / ε ^ j * M ^ j := by
          rw [pow_succ]; field_simp; ring
      _ ≤ 16 / ε ^ (2 * j) * M ^ (2 + 2 * j) + 2 ^ (j + 1) / ε ^ j * M ^ (2 + 2 * j) := by
          rw [hM2]; gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left step hF

/-- For fixed `q` and `δ > 0`, `(log D)^q ≤ D^δ` for all large `D`. -/
private lemma log_rpow_le_eventually (q δ : ℝ) (hδ : 0 < δ) :
    ∃ D₁ : ℝ, ∀ D : ℝ, D₁ ≤ D → Real.log D ^ q ≤ D ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop q hδ).bound one_pos
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 h
  refine ⟨max D₁ 1, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_right _ _) hD
  have := hD₁ D (le_trans (le_max_left _ _) hD)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hD1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at this
  exact this

theorem xq_twelve (j : ℕ) (c C₀ : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch d ι)
        (Λs : Type) [MeasurableSpace Λs] (μ : Measure Λs) [IsProbabilityMeasure μ] (s : Λs → Sp d)
        (t : ι → ℝ) (H Λ : ℝ),
        Measurable s →
        (∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        (∀ l, ‖s l‖ ^ 2 ≤ H) → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ d (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  set Cw : ℝ := max C₀ 1 with hCw
  have hCw1 : 1 ≤ Cw := le_max_right _ _
  set K : ℝ := 16 / ε ^ (2 * j) + 2 ^ (j + 1) / ε ^ j with hK
  have hKpos : 0 < K := by positivity
  set x0 : ℝ := (1 - α) * (π - Real.exp (5 * ε / 2) * αh) with hx0
  have hx0pos : 0 < x0 := mul_pos (by linarith) (by linarith)
  obtain ⟨D₁, hD₁⟩ := log_rpow_le_eventually (|c| * (2 + 2 * j)) δ hδ
  refine ⟨max (Real.exp 1) D₁, x0 / (Cw * K), by positivity, ?_⟩
  intro D hD d ι _ _ S Λs _ μ _ s t H Λ hs hfoot hH hεH hHL hεΛ hΛL ht hΛ hαh hA0 hpow
  have hDe : Real.exp 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
  have hL1 : 1 ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hDe
  set L := Real.log D with hL
  set M : ℝ := L ^ |c| with hM
  have hM1 : 1 ≤ M := Real.one_le_rpow hL1 (abs_nonneg c)
  have hΘM : L ^ c ≤ M := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self c)
  have hΘ0 : 0 ≤ L ^ c := Real.rpow_nonneg (by linarith) _
  have hHM : H ≤ M := le_trans hHL hΘM
  have hΛM : Λ ≤ M := le_trans hΛL hΘM
  have hF0 : 0 ≤ Cw * D ^ (-12 : ℝ) := by positivity
  have hfoot' : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ j) ∂μ ≤
      ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) := fun g =>
    le_trans (hfoot g) (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hmass := xqMass_le_aux j (F := Cw * D ^ (-12 : ℝ)) (Θ := L ^ c) (H := H) (Λ := Λ) hF0 hε
    hΘ0 hΘM (by linarith) hHM (by linarith) hΛM hM1
  have hMpow : M ^ (2 + 2 * j) ≤ D ^ δ := by
    have : M ^ (2 + 2 * j) = L ^ (|c| * (2 + 2 * j)) := by
      rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      push_cast; rfl
    rw [this]
    exact hD₁ D (le_trans (le_max_right _ _) hD)
  have hmass_pos : 0 < xqMass (Cw * D ^ (-12 : ℝ)) j (L ^ c) H Λ ε := by
    unfold xqMass
    have hF : 0 < Cw * D ^ (-12 : ℝ) := by positivity
    have hHΛ : 0 < H * Λ / ε ^ 2 := by
      have : 0 < H := by linarith
      have : 0 < Λ := by linarith
      positivity
    have : 0 < 16 * (L ^ c) ^ 2 * (H * Λ / ε ^ 2) ^ j + 2 * (2 * L ^ c / ε) ^ j := by
      have h1 : 0 ≤ 16 * (L ^ c) ^ 2 * (H * Λ / ε ^ 2) ^ j := by positivity
      have h2 : 0 < 2 * (2 * L ^ c / ε) ^ j ∨ j = 0 := by
        rcases Nat.eq_zero_or_pos j with h | h
        · exact Or.inr h
        · left
          have : 0 < L ^ c := Real.rpow_pos_of_pos (by linarith) _
          positivity
      rcases h2 with h2 | h2
      · linarith
      · subst h2
        simp
        positivity
    exact mul_pos hF this
  have hbig : xqMass (Cw * D ^ (-12 : ℝ)) j (L ^ c) H Λ ε ≤ Cw * K * D ^ (δ - 12) := by
    refine le_trans hmass ?_
    have : Cw * D ^ (-12 : ℝ) * (K * M ^ (2 + 2 * j)) ≤ Cw * D ^ (-12 : ℝ) * (K * D ^ δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMpow hKpos.le) hF0
    refine le_trans this (le_of_eq ?_)
    rw [show δ - 12 = δ + (-12 : ℝ) by ring, Real.rpow_add hDpos]
    ring
  have hsb := xq_search_bound S μ s hs j t (F := Cw * D ^ (-12 : ℝ)) (Θ := L ^ c) (α := α)
    (αh := αh) (π := π) hF0 hfoot' hH hε hεH hεΛ hΘ0 ht hΛ hαh hα0 hα hA0 hpow
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsb
  have hden : 0 < Cw * K * D ^ (δ - 12) := by positivity
  calc x0 / (Cw * K) * D ^ (12 - δ) = x0 / (Cw * K * D ^ (δ - 12)) := by
        rw [Real.rpow_sub hDpos, Real.rpow_sub hDpos]
        field_simp
    _ ≤ x0 / xqMass (Cw * D ^ (-12 : ℝ)) j (L ^ c) H Λ ε :=
        div_le_div_of_nonneg_left hx0pos.le hmass_pos hbig

end GwExponent.Algebra
