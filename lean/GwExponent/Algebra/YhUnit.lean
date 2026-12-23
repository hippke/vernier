-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhRestr
import GwExponent.Algebra.YhUnitDens
import GwExponent.Algebra.YhUnitDual

/-!
# Yh package: the unit-scale estimate (`1 ≤ H ≤ 2`, `|s| ≤ M`)

Source: EXTENSION.md sect. C, third paragraph, at the scale `1 ≤ H ≤ 2` (after discarding, reflecting and rescaling).
Statement: there is an absolute `Cu` such that for every `M ≥ 2`, every box `yeBox L'` (`L' ≥ 1`), every `N` with
`16 L' M ≤ 4^N` and every `f ∈ L¹ ∩ L²(ℝ⁴)` supported in `{1 ≤ H ≤ 2, |s(F x)| ≤ M}`:
`∫_{yeBox L'} |E f|³ ≤ Cu (1 + log M)³ (1 + N)² ‖f‖₂³`.

Plan (about 150 lines). Take `Cw` from `yd_W_L2` and `Cu = 11000 * (max Cw 0 + 1)` (any `Cu ≥ 480^{3/2} (Cw⁺ + 1)` works).
Let `I = ∫⁻_{yeBox L'} ‖E f‖ₑ³` (finite: `‖E f‖ ≤ ‖f‖₁` by `yh_ext_norm_le`, finite box volume `yh_box_volume`),
`φ = yhTest f L'` (`yh_test_props`: measurable, bounded, supported in the box, integrable), `S` the support set of the
hypothesis (measurable: `yh_yeS_measurable`, `yh_yeF_continuous`).
1. `yh_unit_dual f hf1 S _ hfS L'`: `I ≤ ‖f‖ (∫⁻_S ‖kerFT φ ∘ F‖ₑ²)^{1/2}` (with `‖f‖ := (∫⁻ ‖f‖ₑ²)^{1/2}`).
2. `yh_unit_dens φ`: `∫⁻_S ... ≤ 32 ∫⁻_{[-M,M]} W u_φ`.
3. `yh_restr φ ... L' hL' ... M hM N hN`: `∫ W u_φ ≤ (1 + 15N) ‖W‖ (∫ ‖φ‖ₑ^{3/2})^{4/3}`, and `yh_test_norm`:
   `∫ ‖φ‖ₑ^{3/2} = I`.
4. `yd_W_L2` (with `M ≥ 2`): `‖W‖ = (∫⁻_{[-M,M]} W^{(2:ℝ)})^{1/2} ≤ (Cw (1 + log M)³)^{1/2}` (`ENNReal.rpow_two`,
   `ENNReal.rpow_le_rpow`).
5. Hence `I ≤ X · I^{2/3}` with `X = ‖f‖ (32 (1 + 15N) (Cw (1 + log M)³)^{1/2})^{1/2}` (`ENNReal.mul_rpow_of_nonneg`,
   `← ENNReal.rpow_mul`: `(I^{4/3})^{1/2} = I^{2/3}`), and `yh_absorb_twothirds`: `I ≤ X³`.
6. Constants: `X³ = ‖f‖³ (32 (1 + 15N))^{3/2} (Cw (1+log M)³)^{3/4}` and
   `(32 · 15 (1 + N))^{3/2} (Cw⁺ + 1) (1 + log M)^{9/4} ≤ Cu (1 + log M)³ (1 + N)²` (real arithmetic: `1 ≤ 1 + log M`
   since `log 2 > 0`, `Real.rpow_le_rpow_of_exponent_le`, `(1+N)^{3/2} ≤ (1+N)²`, `Cw^{3/4} ≤ Cw + 1`,
   `480^{3/2} ≤ 11000` (`Real.sqrt` bounds or `norm_num` after squaring)); `‖f‖³ = (∫⁻ ‖f‖ₑ²)^{3/2}` (`← ENNReal.rpow_mul`).
   Convert the real constants with `ENNReal.ofReal_mul`, `ENNReal.ofReal_rpow_of_nonneg`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

namespace YhUnitAux

/-- Real constant bound: with `a = 32 (1 + 15 N) (Cw + 1)` and `L = 1 + log M ≥ 1`,
`(a L²)^{3/2} ≤ 230400 (Cw + 1)² L³ (1 + N)²`. -/
theorem const_le (Cw : ℝ) (hCw : 0 ≤ Cw) (L : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    (32 * (1 + 15 * (N : ℝ)) * ((Cw + 1) * L ^ 2)) ^ ((3 : ℝ) / 2) ≤
      230400 * (Cw + 1) ^ 2 * L ^ 3 * (1 + (N : ℝ)) ^ 2 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set a : ℝ := 32 * (1 + 15 * (N : ℝ)) * (Cw + 1) with ha
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  have hsplit : 32 * (1 + 15 * (N : ℝ)) * ((Cw + 1) * L ^ 2) = a * L ^ 2 := by rw [ha]; ring
  rw [hsplit, Real.mul_rpow (by linarith) (by positivity)]
  have hL2 : (L ^ 2) ^ ((3 : ℝ) / 2) = L ^ 3 := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hL2]
  have ha2 : a ^ ((3 : ℝ) / 2) ≤ a ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le ha1 (show (3 : ℝ) / 2 ≤ ((2 : ℕ) : ℝ) by norm_num)
    rwa [Real.rpow_natCast] at this
  have ha2' : a ^ 2 ≤ 230400 * (Cw + 1) ^ 2 * (1 + (N : ℝ)) ^ 2 := by
    rw [ha]
    have h1 : 0 ≤ 32 * (1 + 15 * (N : ℝ)) := by positivity
    have h2 : 32 * (1 + 15 * (N : ℝ)) ≤ 480 * (1 + N) := by nlinarith
    have : (32 * (1 + 15 * (N : ℝ))) ^ 2 ≤ (480 * (1 + N)) ^ 2 := pow_le_pow_left₀ h1 h2 2
    nlinarith [sq_nonneg (Cw + 1)]
  have hL3 : 0 ≤ L ^ 3 := by positivity
  calc a ^ ((3 : ℝ) / 2) * L ^ 3 ≤ a ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right ha2 hL3
    _ ≤ 230400 * (Cw + 1) ^ 2 * (1 + (N : ℝ)) ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right ha2' hL3
    _ = _ := by ring

end YhUnitAux

theorem yh_unit : ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ M : ℝ, 2 ≤ M → ∀ L' : ℝ, 1 ≤ L' → ∀ N : ℕ, 16 * L' * M ≤ 4 ^ N →
    ∀ f : (Fin 4 → ℝ) → ℂ, Integrable f → MemLp f 2 →
      (∀ x, ¬ ((1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ M) → f x = 0) →
      ∫⁻ lam in yeBox L', ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
        ENNReal.ofReal (Cu * (1 + Real.log M) ^ 3 * (1 + (N : ℝ)) ^ 2) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨Cw, hCw0, hCw⟩ := yd_W_L2
  refine ⟨230400 * (Cw + 1) ^ 2, by positivity, ?_⟩
  intro M hM L' hL' N hN f hf1 _hf2 hfS
  have hL'0 : (0 : ℝ) ≤ L' := by linarith
  set S : Set (Fin 4 → ℝ) := {x | (1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ M} with hSdef
  have hH4 : Measurable yeH4 := by unfold yeH4; fun_prop
  have hSm : MeasurableSet S := by
    have h3 : Measurable fun x => |yeS (yeF yeEps4 x)| :=
      (yh_yeS_measurable.comp (yh_yeF_continuous yeEps4).measurable).abs
    exact ((measurableSet_le measurable_const hH4).inter (measurableSet_le hH4 measurable_const)).inter
      (measurableSet_le h3 measurable_const)
  have hfS' : ∀ x, x ∉ S → f x = 0 := fun x hx => hfS x hx
  set φ := yhTest f L' with hφ
  obtain ⟨hφm, hφK, hφB, hφ1⟩ := yh_test_props f hf1 L' hL'0
  set I := ∫⁻ lam in yeBox L', ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) with hI
  set A := ∫⁻ x, ‖f x‖ₑ ^ 2 with hA
  set L := 1 + Real.log M with hLdef
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    linarith
  -- finiteness of `I`
  have hItop : I ≠ ⊤ := by
    set K := ∫ x, ‖f x‖ with hK
    have hle : I ≤ ∫⁻ _lam in yeBox L', ENNReal.ofReal K ^ (3 : ℝ) := by
      refine lintegral_mono fun lam => ?_
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (yh_ext_norm_le _ _ _ _)
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_const, yh_box_volume L' hL'0]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  -- the chain
  have h1 := yh_unit_dual f hf1 S hSm hfS' L' hL'0
  have h2 := yh_unit_dens φ hφm hφ1 M
  have h3 := yh_restr φ hφm _ hφK L' hL' hφB M hM N hN
  rw [yh_test_norm f hf1 L'] at h3
  have hW : (∫⁻ s in Set.Icc (-M) M, yeW s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal ((Cw + 1) * L ^ 2) := by
    have hW2 : ∫⁻ s in Set.Icc (-M) M, yeW s ^ (2 : ℝ) ≤ ENNReal.ofReal (((Cw + 1) * L ^ 2) ^ 2) := by
      have : ∫⁻ s in Set.Icc (-M) M, yeW s ^ (2 : ℝ) = ∫⁻ s in Set.Icc (-M) M, yeW s ^ 2 :=
        lintegral_congr fun s => ENNReal.rpow_two _
      rw [this]
      refine (hCw M hM).trans (ENNReal.ofReal_le_ofReal ?_)
      have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
      have hC : Cw ≤ (Cw + 1) ^ 2 := by nlinarith
      calc Cw * L ^ 3 ≤ (Cw + 1) ^ 2 * L ^ 4 :=
            mul_le_mul hC hL3 (by positivity) (by positivity)
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal (((Cw + 1) * L ^ 2) ^ 2) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow hW2 (by norm_num)
      _ = _ := by
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  set c : ℝ := 32 * (1 + 15 * (N : ℝ)) * ((Cw + 1) * L ^ 2) with hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc0 : 0 ≤ c := by positivity
  have hQ : ∫⁻ x in S, ‖OneSided.kerFT φ (yeF yeEps4 x)‖ₑ ^ 2 ≤ ENNReal.ofReal c * I ^ ((4 : ℝ) / 3) := by
    refine h2.trans ?_
    calc 32 * ∫⁻ s in Set.Icc (-M) M, yeW s * yhProf φ s
        ≤ 32 * (ENNReal.ofReal (1 + 15 * (N : ℝ)) * ENNReal.ofReal ((Cw + 1) * L ^ 2) *
            I ^ ((4 : ℝ) / 3)) := by
          gcongr
          refine h3.trans ?_
          gcongr
      _ = ENNReal.ofReal c * I ^ ((4 : ℝ) / 3) := by
          rw [hc, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 32 * (1 + 15 * (N : ℝ)) by positivity),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 32 by norm_num), ENNReal.ofReal_ofNat]
          ring
  have hstep : I ≤ (A ^ ((1 : ℝ) / 2) * ENNReal.ofReal c ^ ((1 : ℝ) / 2)) * I ^ ((2 : ℝ) / 3) := by
    refine h1.trans ?_
    calc A ^ ((1 : ℝ) / 2) * (∫⁻ x in S, ‖OneSided.kerFT φ (yeF yeEps4 x)‖ₑ ^ 2) ^ ((1 : ℝ) / 2)
        ≤ A ^ ((1 : ℝ) / 2) * (ENNReal.ofReal c * I ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
          ring
  have hfin := yh_absorb_twothirds I _ hItop hstep
  refine hfin.trans ?_
  calc (A ^ ((1 : ℝ) / 2) * ENNReal.ofReal c ^ ((1 : ℝ) / 2)) ^ 3
      = ENNReal.ofReal (c ^ ((3 : ℝ) / 2)) * A ^ ((3 : ℝ) / 2) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg hc0 (by norm_num)]
        norm_num
        ring
    _ ≤ _ := by
        gcongr
        exact YhUnitAux.const_le Cw hCw0 L hL1 N

end GwExponent.Algebra
