-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YgDiscAll
import GwExponent.Algebra.YgPoint
import GwExponent.Algebra.YgBessel
import GwExponent.Algebra.YgConvex

/-!
# Yg assembly (proved by the designer, no sorry): the k-linear footprints of the GW family (proof of `yg_footprint_gw`)

Statement `yg_footprint_gw_pkg` (byte-identical to `yg_footprint_gw` in `YgMain.lean`), EXTENSION.md (2) for `gwSignal`:
`∫ |Tm(s,…,s)|^{12/l} dμ ≤ C (1 + log T)^a κ⁶ D^{-12} mfrob2(Tm)^{6/l}` for `1 ≤ l ≤ 5`, every real `l`-linear `Tm` on `ℝ^d`,
every isometry `U`, sample times in `yeRegime L T B`, and `μ ≤ Mμ · Leb|_{[-L,L]³}`.
Source:, plan item 4; EXTENSION.md sect. D. Proved from the package lemmas; the plan below is the proof.

Constants: `(Cd, a)` from `yg_disc_all_pkg L hL`; `C = 2^12 · Mμ · Cd`, same `a`.

Proof. Fix the data; `hB : 0 < B` from `yeRegime` (`B ≥ 8L(1+T)² > 0`, `nlinarith`/`positivity`), `q := 12/l`,
`hq : 1 ≤ q` (`l ≤ 5`, `le_div_iff₀`), `c := ygAmp B D κ`, `Aε := ygCoef U Tm ε`, `F := mfrob2 Tm ≥ 0`
(`Finset.sum_nonneg`, `sq_nonneg`).
`
∫⁻ ofReal(|Tm(s λ)|^q) dμ
  = ofReal(c^12) * ∫⁻ ‖∑_ε yeDisc ε t Aε λ‖ₑ^q dμ                       -- lintegral_congr (yg_pointwise), lintegral_const_mul'
  ≤ ofReal(c^12) * ((2^l)^(q-1) * ∑_ε ∫⁻ ‖yeDisc ε t Aε λ‖ₑ^q dμ)      -- yg_lintegral_sum_rpow (measurable: yg_disc_continuous),
                                                                        -- Finset.card_univ, Fintype.card_fun, Fintype.card_bool
  ≤ ofReal(c^12) * ((2^l)^(q-1) * ∑_ε ofReal Mμ * (ofReal(Cd (1+log T)^a B^6) * ofReal(F)^(6/l)))
        -- yg_lintegral_le_box, hdisc l hl1 hl5 ε n t T B hreg Aε, ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (yg_frob_coef_le …))
  = ofReal(c^12) * (2^l)^(q-1) * 2^l * ofReal Mμ * ofReal(Cd (1+log T)^a B^6) * ofReal(F)^(6/l)   -- Finset.sum_const, nsmul_eq_mul
  = ofReal(2^12 Mμ Cd (1+log T)^a κ^6 D^(-12)) * ofReal(F^(6/l))
`
Last step: `(2^l)^(q-1) · 2^l = (2^l)^q = 2^12` in `ℝ≥0∞` (`← ENNReal.rpow_add_one`/`ENNReal.rpow_add` with `2^l ≠ 0, ⊤`,
`← ENNReal.rpow_natCast`, `← ENNReal.rpow_mul`, `(l:ℝ) * (12/l) = 12`); `c^12 B^6 = κ^6 D^{-12}` (`yg_amp_pow`); merge with
`← ENNReal.ofReal_mul` (all factors nonnegative), `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_pow`, `ring_nf`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Package version of `yg_footprint_gw` (identical statement). -/
theorem yg_footprint_gw_pkg (L Mμ : ℝ) (hL : 1 ≤ L) (hM : 0 ≤ Mμ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d),
      (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) → ∀ (t : Fin n → ℝ) (T B D κ : ℝ), yeRegime L T B t → 0 < D → 0 ≤ κ →
      ∀ μ : Measure (ℝ × ℝ × ℝ), μ ≤ ENNReal.ofReal Mμ • volume.restrict (yeBox L) →
      ∀ l : ℕ, 1 ≤ l → l ≤ 5 → ∀ Tm : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
        ∫⁻ q, ENNReal.ofReal (|Tm (fun _ => gwSignal U t B D κ q)| ^ ((12 : ℝ) / l)) ∂μ ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ)) *
            ENNReal.ofReal (mfrob2 Tm ^ ((6 : ℝ) / l)) := by
  obtain ⟨Cd, hCd, a, hdisc⟩ := yg_disc_all_pkg L hL
  refine ⟨2 ^ 12 * Mμ * Cd, by positivity, a, ?_⟩
  intro n d U hU t T B D κ hreg hD hκ μ hμ l hl1 hl5 Tm
  have hT : 2 ≤ T := hreg.2.1
  have hB : 0 < B := by
    have h1 := hreg.2.2.1
    have : 0 < 8 * L * (1 + T) ^ 2 := by positivity
    linarith
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hq : 1 ≤ (12 : ℝ) / l := by
    rw [le_div_iff₀ hl0]; have : (l : ℝ) ≤ 5 := by exact_mod_cast hl5
    linarith
  obtain ⟨c, hc⟩ : ∃ c, c = ygAmp B D κ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = mfrob2 Tm := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; unfold mfrob2; positivity
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (12 : ℝ) / l := ⟨_, rfl⟩
  rw [← hqdef] at hq
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Cd * (1 + Real.log T) ^ a * B ^ 6 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; exact yg_amp_nonneg B κ hD
  rw [← hF, ← hqdef]
  have hcard : ((Finset.univ : Finset (Fin l → Bool)).card : ℝ≥0∞) = 2 ^ l := by
    simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  have hpow : ((2 : ℝ≥0∞) ^ l) ^ (q - 1) * 2 ^ l = 2 ^ 12 := by
    have h2 : ((2 : ℝ≥0∞) ^ l) ≠ 0 := by positivity
    have h2' : ((2 : ℝ≥0∞) ^ l) ≠ ⊤ := by simp
    calc ((2 : ℝ≥0∞) ^ l) ^ (q - 1) * 2 ^ l = ((2 : ℝ≥0∞) ^ l) ^ (q - 1) * ((2 : ℝ≥0∞) ^ l) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
      _ = ((2 : ℝ≥0∞) ^ l) ^ (q - 1 + 1) := (ENNReal.rpow_add _ _ h2 h2').symm
      _ = 2 ^ 12 := by
          rw [sub_add_cancel, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hqdef,
            show (l : ℝ) * (12 / l) = ((12 : ℕ) : ℝ) by field_simp; norm_num, ENNReal.rpow_natCast]
  have hstep : ∀ ε : Fin l → Bool, ∫⁻ x, ‖yeDisc ε t (ygCoef U Tm ε) x‖ₑ ^ q ∂μ ≤
      ENNReal.ofReal Mμ * (ENNReal.ofReal X * ENNReal.ofReal F ^ ((6 : ℝ) / l)) := by
    intro ε
    refine (yg_lintegral_le_box μ Mμ L hμ _).trans (mul_le_mul' le_rfl ?_)
    have h := hdisc l hl1 hl5 ε n t T B hreg (ygCoef U Tm ε)
    rw [← hqdef, ← hX] at h
    refine h.trans (mul_le_mul' le_rfl ?_)
    rw [hF]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (yg_frob_coef_le U hU Tm ε)) (by positivity)
  calc ∫⁻ x, ENNReal.ofReal (|Tm (fun _ => gwSignal U t B D κ x)| ^ q) ∂μ
      = ∫⁻ x, ENNReal.ofReal (c ^ 12) * ‖∑ ε : Fin l → Bool, yeDisc ε t (ygCoef U Tm ε) x‖ₑ ^ q ∂μ :=
        lintegral_congr fun x => by rw [hc, hqdef]; exact yg_pointwise hl1 U Tm t κ hD x
    _ = ENNReal.ofReal (c ^ 12) * ∫⁻ x, ‖∑ ε : Fin l → Bool, yeDisc ε t (ygCoef U Tm ε) x‖ₑ ^ q ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (c ^ 12) * ((2 ^ l) ^ (q - 1) *
          ∑ ε : Fin l → Bool, ∫⁻ x, ‖yeDisc ε t (ygCoef U Tm ε) x‖ₑ ^ q ∂μ) := by
        refine mul_le_mul' le_rfl ?_
        have := yg_lintegral_sum_rpow μ Finset.univ (fun ε => yeDisc ε t (ygCoef U Tm ε))
          (fun ε => (yg_disc_continuous ε t _).measurable) q hq
        rwa [hcard] at this
    _ ≤ ENNReal.ofReal (c ^ 12) * ((2 ^ l) ^ (q - 1) *
          ∑ _ε : Fin l → Bool, ENNReal.ofReal Mμ * (ENNReal.ofReal X * ENNReal.ofReal F ^ ((6 : ℝ) / l))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum fun ε _ => hstep ε))
    _ = ENNReal.ofReal (c ^ 12) * (((2 ^ l) ^ (q - 1) * 2 ^ l) *
          (ENNReal.ofReal Mμ * (ENNReal.ofReal X * ENNReal.ofReal F ^ ((6 : ℝ) / l)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ = ENNReal.ofReal (2 ^ 12 * Mμ * Cd * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ)) *
          ENNReal.ofReal (F ^ ((6 : ℝ) / l)) := by
        rw [hpow, ENNReal.ofReal_rpow_of_nonneg hF0 (by positivity)]
        have h212 : (2 : ℝ≥0∞) ^ 12 = ENNReal.ofReal (2 ^ 12) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp
        have hG0 : 0 ≤ F ^ ((6 : ℝ) / l) := by positivity
        have key : c ^ 12 * (2 ^ 12 * (Mμ * (X * F ^ ((6 : ℝ) / l)))) =
            (2 ^ 12 * Mμ * Cd * (1 + Real.log T) ^ a * κ ^ 6 * D ^ (-12 : ℝ)) * F ^ ((6 : ℝ) / l) := by
          have hk := yg_amp_pow hB hD hκ
          rw [← hc] at hk
          rw [hX]
          linear_combination (2 ^ 12 * Mμ * Cd * (1 + Real.log T) ^ a * F ^ ((6 : ℝ) / l)) * hk
        calc ENNReal.ofReal (c ^ 12) * (2 ^ 12 * (ENNReal.ofReal Mμ *
              (ENNReal.ofReal X * ENNReal.ofReal (F ^ ((6 : ℝ) / l)))))
            = ENNReal.ofReal (c ^ 12 * (2 ^ 12 * (Mμ * (X * F ^ ((6 : ℝ) / l))))) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul hM, ENNReal.ofReal_mul hX0, h212]
          _ = _ := by rw [key, ENNReal.ofReal_mul (by positivity)]

end GwExponent.Algebra
