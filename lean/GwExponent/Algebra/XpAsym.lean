-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpSegSearch

/-!
# Part Xp: asymptotic form `c_ε D^{12-ε}/R` (package `XpAsym`)

Source: `TREESHARED.md` Thm TS-thr and sect. 6 ("cost ≥ Δ^(12-o(1))"), in the style of `exponent_twelve`
(Theorems.lean): pair-response moments `∫ ν⁶ ≤ C₀ D^{-12}`, fail-path false-alarm budget `α`, power `π > α`, signal
energy `H` at most polylogarithmic in `D` (`1 ≤ H ≤ (log D)^b`), segment dimensions `≤ R`, flat envelope.
Conclusion: `E₀[cost] ≥ c_ε D^{12-ε}/R`, for every number and length of segments.

Plan (constants fixed before `D₀`): WLOG `α < 1` (else `π > 1`, contradicting `hπ` since the power is `≤ 1`:
`lintegral_mono` with `prob_le_one`, `lintegral_const`); choose `η ∈ (0, 1/2]` with `e^{3η/2} α ≤ (α + π)/2`
(continuity of `exp` at `0`: `Real.exp_le_exp`, e.g. `η := min (1/2) ((2/3) log((α+π)/(2α)))` for `α > 0`,
`η := 1/2` for `α = 0`). For `D ≥ D₀ ≥ e` put `L := 12 log D + 1` (so `η < L` and `e^{-L} = e^{-1} D^{-12}`).
Apply `xp_search_segments` with `ε := η`, `m = 6`, `F := max C₀ 0 · D^{-12}` (`hmom` weakened by
`ENNReal.ofReal_le_ofReal`), `2η ≤ 1 ≤ H`. The left side is `≥ ofReal(1-α) ofReal((π-α)/2)`. The factor on the right is
`R H F (H L/η²)^7 + e^{3η/2} e^{-1} D^{-12} ≤ R D^{-12} (max C₀ 0 · (log D)^{8b} (12 log D + 1)^7/η^14 + 2)` (using
`R ≥ 1`, `1 ≤ H ≤ (log D)^b`), and the bracket is `≤ D^ε` for `D ≥ D₀` because polylogarithms are `o(D^ε)`
(`isLittleO_log_rpow_rpow_atTop`, or the private `tendsto_poly_exp` pattern of Theorems.lean;
`Filter.eventually_atTop`). Divide (`ENNReal.div_le_iff`-style, as `ennreal_div_le` in Theorems.lean):
`c_ε := (1 - α)(π - α)/2`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

/-- The constant `η ∈ (0, 1/2]` with `e^{3η/2} α ≤ (α + π)/2` (continuity of `exp` at `0`). -/
private lemma xp_asym_eta {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ Real.exp (3 * η / 2) * α ≤ (α + π) / 2 := by
  rcases hα.eq_or_lt with h0 | hpos
  · refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    rw [← h0]; linarith
  · have hr : 1 < (α + π) / (2 * α) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hlog : 0 < Real.log ((α + π) / (2 * α)) := Real.log_pos hr
    refine ⟨min (1 / 2) ((2 / 3) * Real.log ((α + π) / (2 * α))), lt_min (by norm_num)
      (by positivity), min_le_left _ _, ?_⟩
    have h1 : 3 * min (1 / 2) ((2 / 3) * Real.log ((α + π) / (2 * α))) / 2 ≤
        Real.log ((α + π) / (2 * α)) := by
      have := min_le_right (1 / 2 : ℝ) ((2 / 3) * Real.log ((α + π) / (2 * α)))
      linarith
    calc Real.exp (3 * min (1 / 2) ((2 / 3) * Real.log ((α + π) / (2 * α))) / 2) * α
        ≤ Real.exp (Real.log ((α + π) / (2 * α))) * α :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) hα
      _ = (α + π) / 2 := by
          rw [Real.exp_log (by linarith)]; field_simp

/-- Polylogarithms are eventually below `D^ε`: the bracket of the cost bound. -/
private lemma xp_asym_poly (b M η ε : ℝ) (hM : 0 ≤ M) (hη : 0 < η) (hε : 0 < ε) :
    ∃ D₁ : ℝ, Real.exp 1 ≤ D₁ ∧ ∀ D : ℝ, D₁ ≤ D → ∀ H : ℝ, 1 ≤ H → H ≤ Real.log D ^ b →
      M * H ^ 8 * (12 * Real.log D + 1) ^ 7 / η ^ 14 + 1 ≤ D ^ ε := by
  set K : ℝ := M * 13 ^ 7 / η ^ 14 with hK
  have hK0 : 0 ≤ K := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (b * 8 + 7) hε).def
    (show (0 : ℝ) < 1 / (2 * (K + 1)) by positivity)
  have h2 : ∀ᶠ D : ℝ in Filter.atTop, 2 ≤ D ^ ε :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop 2
  have h3 : ∀ᶠ D : ℝ in Filter.atTop, Real.exp 1 ≤ D := Filter.eventually_ge_atTop _
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.1 (hlo.and (h2.and h3))
  refine ⟨D₁, (hD₁ D₁ le_rfl).2.2, fun D hD H hH1 hHb => ?_⟩
  obtain ⟨hl, h2D, hD3⟩ := hD₁ D hD
  have hlog1 : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hD3)]; exact hD3
  have hlog0 : 0 ≤ Real.log D := by linarith
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hD3
  have hDe : 0 ≤ D ^ ε := (Real.rpow_pos_of_pos hDpos ε).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_of_nonneg hDe] at hl
  -- bound `H^8 * L^7`
  have hH8 : H ^ 8 ≤ Real.log D ^ (b * 8) := by
    have e : (Real.log D ^ b) ^ 8 = Real.log D ^ (b * 8) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; norm_num
    rw [← e]; exact pow_le_pow_left₀ (by linarith) hHb 8
  have hL : (12 * Real.log D + 1) ^ 7 ≤ 13 ^ 7 * Real.log D ^ (7 : ℕ) := by
    have : (12 * Real.log D + 1) ^ 7 ≤ (13 * Real.log D) ^ 7 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 7
    rwa [mul_pow] at this
  have hprod : H ^ 8 * (12 * Real.log D + 1) ^ 7 ≤ 13 ^ 7 * Real.log D ^ (b * 8 + 7) := by
    have e : Real.log D ^ (b * 8 + 7) = Real.log D ^ (b * 8) * Real.log D ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; norm_num
    rw [e]
    calc H ^ 8 * (12 * Real.log D + 1) ^ 7
        ≤ Real.log D ^ (b * 8) * (13 ^ 7 * Real.log D ^ (7 : ℕ)) :=
          mul_le_mul hH8 hL (by positivity) (Real.rpow_nonneg hlog0 _)
      _ = _ := by ring
  have hη14 : 0 < η ^ 14 := by positivity
  have h1 : M * H ^ 8 * (12 * Real.log D + 1) ^ 7 / η ^ 14 ≤ K * Real.log D ^ (b * 8 + 7) := by
    rw [div_le_iff₀ hη14, hK, mul_assoc M, div_mul_eq_mul_div, div_mul_cancel₀ _ hη14.ne']
    calc M * (H ^ 8 * (12 * Real.log D + 1) ^ 7) ≤ M * (13 ^ 7 * Real.log D ^ (b * 8 + 7)) :=
          mul_le_mul_of_nonneg_left hprod hM
      _ = _ := by ring
  have h4 : K * Real.log D ^ (b * 8 + 7) ≤ D ^ ε / 2 := by
    calc K * Real.log D ^ (b * 8 + 7) ≤ K * (1 / (2 * (K + 1)) * D ^ ε) :=
          mul_le_mul_of_nonneg_left hl hK0
      _ = K / (K + 1) * (D ^ ε / 2) := by field_simp
      _ ≤ 1 * (D ^ ε / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = _ := one_mul _
  linarith

/-- Division by a positive constant in `ofReal` form (as `ennreal_div_le` in `Theorems.lean`). -/
private lemma xp_asym_div_le {u Vr : ℝ} {C : ℝ≥0∞} (hVr : 0 < Vr)
    (h : ENNReal.ofReal u ≤ ENNReal.ofReal Vr * C) : ENNReal.ofReal (u / Vr) ≤ C := by
  rw [ENNReal.ofReal_div_of_pos hVr]
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at h)

theorem xp_exponent_twelve (b C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        ∀ H R : ℝ, 1 ≤ H → H ≤ Real.log D ^ b → 1 ≤ R →
        (∀ l, ‖s l‖ ^ 2 ≤ H) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        (∀ j ∈ S.failSet, ∃ e : Fin (bank j).Q → ℝ,
          (∀ q l, ‖((bank j).V q).starProjection (s l)‖ ^ 2 ≤ e q) ∧ ∑ q, e q ≤ H) →
        (∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  by_cases hπ1 : π ≤ 1
  · obtain ⟨η, hη0, hη1, hηe⟩ := xp_asym_eta hα hαπ
    set M : ℝ := max C₀ 0 with hM
    obtain ⟨D₁, hD₁e, hD₁⟩ := xp_asym_poly b M η ε (le_max_right _ _) hη0 hε
    have hα1 : α < 1 := lt_of_lt_of_le hαπ hπ1
    refine ⟨D₁, (1 - α) * ((π - α) / 2), by nlinarith, ?_⟩
    intro D hD d ι bank S hpass Λ _ μ _ s hs H R hH1 hHb hR1 hen hdim henv hmom hα' hπ'
    have hDe : Real.exp 1 ≤ D := hD₁e.trans hD
    have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos 1) hDe
    have hlog1 : 1 ≤ Real.log D := by
      rw [Real.le_log_iff_exp_le hDpos]; exact hDe
    have hD12 : 0 ≤ D ^ (-12 : ℝ) := (Real.rpow_pos_of_pos hDpos _).le
    have hmom' : ∀ g : Gate d, ∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ ≤
        ENNReal.ofReal (M * D ^ (-12 : ℝ)) := fun g =>
      (hmom g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hD12))
    have key := xp_search_segments S bank hpass μ s hs (ε := η) (L := 12 * Real.log D + 1)
      (H := H) (R := R) (F := M * D ^ (-12 : ℝ)) (α := α) (π := π) 6 hη0 (by linarith)
      (by linarith) (by linarith) (mul_nonneg (le_max_right _ _) hD12) hen hdim henv hmom' hα hα' hπ'
    -- the coefficient bound
    have hA := hD₁ D hD H hH1 hHb
    have hmass : xpMass (R * H) (M * D ^ (-12 : ℝ)) η H (12 * Real.log D + 1) 6 =
        R * D ^ (-12 : ℝ) * (M * H ^ 8 * (12 * Real.log D + 1) ^ 7 / η ^ 14) := by
      unfold xpMass
      have hη' : η ≠ 0 := hη0.ne'
      rw [div_pow, show (6 + 1 : ℕ) = 7 from rfl, ← pow_mul]
      field_simp
    have hexp : Real.exp (3 * η / 2 - (12 * Real.log D + 1)) ≤ D ^ (-12 : ℝ) := by
      rw [Real.rpow_def_of_pos hDpos]
      apply Real.exp_le_exp.2
      linarith
    have hDeps : D ^ (ε - 12) = D ^ ε * D ^ (-12 : ℝ) := by
      rw [← Real.rpow_add hDpos]; ring_nf
    have hV : xpMass (R * H) (M * D ^ (-12 : ℝ)) η H (12 * Real.log D + 1) 6 +
        Real.exp (3 * η / 2 - (12 * Real.log D + 1)) ≤ R * D ^ (ε - 12) := by
      rw [hmass, hDeps]
      have h1 : D ^ (-12 : ℝ) ≤ R * D ^ (-12 : ℝ) := le_mul_of_one_le_left hD12 hR1
      have h2 : R * D ^ (-12 : ℝ) * (M * H ^ 8 * (12 * Real.log D + 1) ^ 7 / η ^ 14 + 1) ≤
          R * D ^ (-12 : ℝ) * D ^ ε :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (by linarith) hD12)
      nlinarith
    have hlow : ENNReal.ofReal ((1 - α) * ((π - α) / 2)) ≤
        ENNReal.ofReal (1 - α) * ENNReal.ofReal (π - Real.exp (3 * η / 2) * α) := by
      rw [ENNReal.ofReal_mul (by linarith)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
    have hfin : ENNReal.ofReal ((1 - α) * ((π - α) / 2)) ≤
        ENNReal.ofReal (R * D ^ (ε - 12)) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
      hlow.trans (key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hV) le_rfl))
    have hRD : 0 < R * D ^ (ε - 12) := mul_pos (by linarith) (Real.rpow_pos_of_pos hDpos _)
    have := xp_asym_div_le hRD hfin
    convert this using 2
    rw [show D ^ (ε - 12) = (D ^ (12 - ε))⁻¹ by
      rw [← Real.rpow_neg hDpos.le]; ring_nf]
    have : 0 < D ^ (12 - ε) := Real.rpow_pos_of_pos hDpos _
    field_simp
  · refine ⟨0, 1, one_pos, ?_⟩
    intro D _ d ι bank S _ Λ _ μ _ s _ H R _ _ _ _ _ _ _ _ hπ'
    exfalso
    have h1 : ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ ≤ 1 :=
      calc _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun l => prob_le_one
        _ = 1 := by simp
    have := ENNReal.ofReal_le_one.1 (hπ'.trans h1)
    exact hπ1 this

end GwExponent.Algebra
