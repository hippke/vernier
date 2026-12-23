-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YfBasic
import GwExponent.Algebra.YtAmpCV
import GwExponent.Algebra.YtFourier
import GwExponent.Algebra.YtTaylor

/-!
# Part Yf, package `YfAmpT`: the chirp pairing for sample times in `[-T, T]` (Yt's `ytAmp_approx`, translated)

Source: THEOREM.md sect. 2 / EXTENSION.md sect. D ("equals `B^{-1/2}` times the phasor at the center, up to an error
`O((1+T)B^{-2} + B^{-3})` ... retaining the exact linear phase").

Why not Yt's `ytAmp_approx` directly: it assumes `|τ| ≤ T/2` and `4 L (1 + T)² ≤ B`. Our regime has `|τ| ≤ T` and
`8 L (1 + T)² ≤ B`; applying Yt's lemma with `T₂ = 2T` would need `4 L (1 + 2T)² ≤ B`, which does NOT follow
(`(1+2T)² > 2(1+T)²` for `T > 1`). The proof is the same as Yt's, with the frequency bound `yf_freq_le` below instead of
`yt_freq_le`; the Taylor remainder bound `yt_rem_le` IS used with `T₂ = 2T` (it has no guard hypothesis), which gives the
error `ytDelta L (2T) B`.

Statements.
* `yf_freq_le`: on `yeBox L`, `|τ| ≤ T`: `|λ·p'(τ)| ≤ L (1 + T)²`.
* `yf_amp_true`: `λ ∈ yeBox L`, `|τ| ≤ T`, `B > 0`, `4 L (1+T)² ≤ B`:
  `ytAmp B τ λ = B^{-1/2} e(λ·p(τ)) (1 + r)` with `‖r‖ ≤ ytDelta L (2T) B`.

Plan.
* `yf_freq_le`: `mem_yeBox` gives `|λᵢ| ≤ L`; `0 ≤ T` from `(abs_nonneg τ).trans hτ`; unfold `ytFreq`;
  `abs_add` twice, `abs_mul`, `abs_div`, `abs_pow`/`sq_abs`; `|λ₂ τ| ≤ L T`, `|λ₃| τ²/2 ≤ L T²/2`
  (`mul_le_mul`, `sq_le_sq'`/`pow_le_pow_left₀`), then `L + L T + L T²/2 ≤ L (1 + T)²` by `nlinarith`.
* `yf_amp_true`: follow `YtAmpErr` (plan in its header) step by step with `T₂ = 2 T`:
  1. `ytAmp_eq hB`, `ytPhase_add lam τ (s / B)`; integrand `= e(λ·p(τ)) * (w s * E(f (s/B)) * E(r s))` with
     `f = ytFreq lam τ`, `r s = ytRem lam τ (s / B)`, `E x = Complex.exp (2π I x)`; `integral_const_mul`.
  2. `E(r s) = 1 + (E(r s) - 1)`, `mul_add`, `integral_add` (integrability: `ytW_integrable.bdd_mul`/`mul_bdd` with
     `‖E(·)‖ = 1`, continuity for measurability).
  3. Main term: `f * (s / B) = (f / B) * s` (`ring`); `ytW_pair_one` with `|f / B| ≤ 1/4`: `abs_div`, `abs_of_pos hB`,
     `yf_freq_le`, `div_le_iff₀ hB`, `hB4`, `nlinarith`. So the main term is `1`.
  4. `r := ∫ w s * E(f s / B) * (E(r s) - 1)`; bound `norm_integral_le_of_norm_le` with the integrable majorant
     `s ↦ 2π L ((1 + 2T) / B² * (|s|² ‖w s‖) + 1 / B³ * (|s|³ ‖w s‖))` (`ytMom_integrable 2`, `3`); pointwise:
     `‖E(f s/B)‖ = 1`, `‖E x - 1‖ ≤ 2π |x|` (`Real.norm_exp_I_mul_ofReal_sub_one_le` after `2π I x = I * ↑(2π x)`),
     `yt_rem_le hL (yeBox_eq_ytBox L ▸ hlam) (hτ' : |τ| ≤ (2 * T) / 2) (s / B)` (`hτ' : by linarith`),
     `div_pow`, `abs_div`, `abs_of_pos hB`. Then `integral_add`, `integral_const_mul`, unfold `ytMom` (`pow_abs`), `ytDelta`.
  5. Assemble: `ytAmp = (√B)⁻¹ * (e(λ·p(τ)) * (1 + r))`, `ring`.
-/

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace GwExponent.Algebra

theorem yf_freq_le {L T τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hlam : lam ∈ yeBox L) (hτ : |τ| ≤ T) :
    |ytFreq lam τ| ≤ L * (1 + T) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := mem_yeBox.1 hlam
  have hT : 0 ≤ T := (abs_nonneg τ).trans hτ
  have hτ2 : |τ| ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hτ 2
  have e2 : |lam.2.1 * τ| ≤ L * T := by
    rw [abs_mul]; exact mul_le_mul h2 hτ (abs_nonneg τ) hL
  have e3 : |lam.2.2 * τ ^ 2 / 2| ≤ L * T ^ 2 / 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_two]
    have : |lam.2.2| * |τ| ^ 2 ≤ L * T ^ 2 := mul_le_mul h3 hτ2 (by positivity) hL
    linarith
  unfold ytFreq
  calc |lam.1 + lam.2.1 * τ + lam.2.2 * τ ^ 2 / 2|
      ≤ |lam.1 + lam.2.1 * τ| + |lam.2.2 * τ ^ 2 / 2| := abs_add_le _ _
    _ ≤ |lam.1| + |lam.2.1 * τ| + |lam.2.2 * τ ^ 2 / 2| := by
        gcongr; exact abs_add_le _ _
    _ ≤ L + L * T + L * T ^ 2 / 2 := by linarith
    _ ≤ L * (1 + T) ^ 2 := by nlinarith [mul_nonneg hL hT, mul_nonneg hL (sq_nonneg T)]

/-- The exponential `e(x) = exp (2 π i x)` on the reals. -/
private noncomputable def yfE (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma yfE_eq (x : ℝ) : yfE x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold yfE; congr 1; push_cast; ring

private lemma norm_yfE (x : ℝ) : ‖yfE x‖ = 1 := by
  rw [yfE_eq, Complex.norm_exp_I_mul_ofReal]

private lemma continuous_yfE : Continuous yfE := by
  unfold yfE; fun_prop

/-- `‖e(x) - 1‖ ≤ 2π |x|`. -/
private lemma norm_yfE_sub_one (x : ℝ) : ‖yfE x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [yfE_eq]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

/-- Integrability of `w · (bounded continuous)`. -/
private lemma yf_w_mul_integrable {g : ℝ → ℂ} (hg : Continuous g) (hb : ∀ s, ‖g s‖ ≤ 1) :
    Integrable (fun s : ℝ => ytW s * g s) := by
  refine Integrable.mono' ytW_integrable.norm
    (ytW_continuous.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul]
  calc ‖ytW s‖ * ‖g s‖ ≤ ‖ytW s‖ * 1 := by gcongr; exact hb s
    _ = ‖ytW s‖ := mul_one _

theorem yf_amp_true {L T B τ : ℝ} {lam : ℝ × ℝ × ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    (hB4 : 4 * L * (1 + T) ^ 2 ≤ B) (hlam : lam ∈ yeBox L) (hτ : |τ| ≤ T) :
    ∃ r : ℂ, ‖r‖ ≤ ytDelta L (2 * T) B ∧
      ytAmp B τ lam = ((Real.sqrt B : ℂ))⁻¹ * ytPhase lam τ * (1 + r) := by
  have hT : 0 ≤ T := (abs_nonneg τ).trans hτ
  set f := ytFreq lam τ with hf
  have hfB : |f / B| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
    have := yf_freq_le hL hlam hτ
    nlinarith
  -- the three factors
  set rr : ℝ → ℝ := fun s => ytRem lam τ (s / B) with hrr
  have hcont_rr : Continuous rr := by
    simp only [hrr, ytRem]; fun_prop
  have hcA : Continuous (fun s : ℝ => yfE (f * (s / B))) :=
    continuous_yfE.comp (by fun_prop)
  have hcR : Continuous (fun s : ℝ => yfE (rr s)) := continuous_yfE.comp hcont_rr
  -- step 1: rewrite the integrand
  have hint : ∀ s : ℝ, ytW s * ytPhase lam (τ + s / B) =
      ytPhase lam τ * (ytW s * yfE (f * (s / B)) +
        ytW s * yfE (f * (s / B)) * (yfE (rr s) - 1)) := by
    intro s
    rw [ytPhase_add]
    simp only [yfE, hrr, hf]
    ring
  have hI1 : Integrable (fun s : ℝ => ytW s * yfE (f * (s / B))) :=
    yf_w_mul_integrable hcA (fun s => (norm_yfE _).le)
  -- the error integrand
  set g : ℝ → ℂ := fun s => ytW s * yfE (f * (s / B)) * (yfE (rr s) - 1) with hg
  -- majorant
  set M : ℝ → ℝ := fun s => 2 * Real.pi * L *
      ((1 + 2 * T) / B ^ 2 * (|s| ^ 2 * ‖ytW s‖) + 1 / B ^ 3 * (|s| ^ 3 * ‖ytW s‖)) with hM
  have hMint : Integrable M :=
    (((ytMom_integrable 2).const_mul ((1 + 2 * T) / B ^ 2)).add
      ((ytMom_integrable 3).const_mul (1 / B ^ 3))).const_mul (2 * Real.pi * L)
  have hgM : ∀ s, ‖g s‖ ≤ M s := by
    intro s
    have hrem : |rr s| ≤ L * ((1 + 2 * T) * (s / B) ^ 2 + |s / B| ^ 3) :=
      yt_rem_le (T := 2 * T) hL (yeBox_eq_ytBox L ▸ hlam) (by linarith) (s / B)
    have h1 : ‖yfE (rr s) - 1‖ ≤ 2 * Real.pi * |rr s| := norm_yfE_sub_one _
    have h2 : ‖g s‖ = ‖ytW s‖ * ‖yfE (rr s) - 1‖ := by
      simp only [hg, norm_mul, norm_yfE, mul_one]
    have hs : (s / B) ^ 2 = |s| ^ 2 / B ^ 2 := by rw [div_pow, sq_abs]
    have hs3 : |s / B| ^ 3 = |s| ^ 3 / B ^ 3 := by rw [abs_div, abs_of_pos hB, div_pow]
    rw [hs, hs3] at hrem
    rw [h2]
    calc ‖ytW s‖ * ‖yfE (rr s) - 1‖
        ≤ ‖ytW s‖ * (2 * Real.pi * (L * ((1 + 2 * T) * (|s| ^ 2 / B ^ 2) + |s| ^ 3 / B ^ 3))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = M s := by simp only [hM]; ring
  have hgint : Integrable g := by
    refine Integrable.mono' hMint ?_ (Filter.Eventually.of_forall hgM)
    exact ((ytW_continuous.mul hcA).mul (hcR.sub continuous_const)).aestronglyMeasurable
  refine ⟨∫ s, g s, ?_, ?_⟩
  · calc ‖∫ s, g s‖ ≤ ∫ s, M s := norm_integral_le_of_norm_le hMint (Filter.Eventually.of_forall hgM)
      _ = ytDelta L (2 * T) B := by
        simp only [hM]
        rw [integral_const_mul, integral_add (((ytMom_integrable 2).const_mul _))
          ((ytMom_integrable 3).const_mul _), integral_const_mul, integral_const_mul]
        simp only [ytDelta, ytMom]
        ring
  · have hmain : ∫ s : ℝ, ytW s * yfE (f * (s / B)) = 1 := by
      have := ytW_pair_one hfB
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [yfE]
      congr 3
      push_cast; field_simp
    rw [ytAmp_eq hB]
    simp_rw [hint]
    rw [integral_const_mul, integral_add hI1 (by simpa [hg] using hgint), hmain]
    ring

end GwExponent.Algebra
