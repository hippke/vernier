-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmCohDet
import GwPaper.PmSemiDet
import GwPaper.PmRefInv
import GwPaper.PmCNum
import GwPaper.PmGenDet
import GwPaper.PmMismLim
import GwPaper.PmResol
import GwPaper.PmCentred
import GwPaper.PmThreshNum
import GwPaper.PmNcoh
import GwPaper.PmNcohNum
import GwPaper.PmSamples
import GwPaper.PmPrune
import GwPaper.PmExpo
import GwPaper.PmDoubling
import GwPaper.PmAmp
import GwPaper.PmMerge
import GwPaper.PmNoise
import GwPaper.PmSqrtLaw

/-!
# PmMain: headline theorems of group Pm (phase metric, template counts, model formulas)

Paper, Sect. 2.1 (orientation factor, `ρ²`), Sect. 2.2 (Eqs. detcoh, cm, `c(1), c(2), c(∞)`,
`N_coh = 4.12e22`, `q = 6`), Sect. 2.3 (`n ≈ 9.3e10`), Sect. 3.1 (Eqs. amp, local, `64 = 2^(1+2+3)`, coherent merge `2` and
`√2`, resolutions `1/ℓ, 1/(ℓL), 1/(ℓL²)`, factors 64 and 8, twelfth root, f̈-resolution span), Sect. 5.1 (`L_*`, Eq. prunelaw),
Sect. 6.2 (`q = (s+1)(s+2)/2`), App. C (`L⁶ · L_* ∝ D²` gives `D¹²`).

Proof plan: every headline is a restatement of package theorems (named in each docstring): `exact`, `⟨_, _⟩`, `unfold` of
`cInf`/`Tyear`/`tauRef`/`day`/`Lstar` where needed. `pm_Ncoh`: `Ncoh_eq Tyear tauRef` (positivity by `norm_num [Tyear, tauRef, day]`),
then `unfold Tyear tauRef day` and `Ncoh_value_bounds`. `pm_semicoherent`: `rw [← PmRefInv.det_Gsemi_two_ref] at` / `PmRefInv.det_Gsemi_two_ref t0 L N ▸ sqrt_det_Gsemi_two`.
`pm_fddot_threshold`: `fddot_unresolved` with `1.97 ≤ √960/(5π)` (`thresh_bounds.1`) and monotonicity (`div_le_div_of_nonneg_right`,
`mul_le_mul_of_nonneg_right`).
-/

open Real MeasureTheory ProbabilityTheory Matrix Filter Topology

noncomputable section

namespace GwPaper.Pm

/-- **Eq. (detcoh).** The coherent phase metric of the cubic phase over `[0, L]` (covariance of the phase gradient
`2π(t, t²/2, t³/6)`) has `√det = π³L⁶/(360√105)`. (`PmCohDet.sqrt_det_Gcoh_two`) -/
theorem pm_detcoh (L : ℝ) (hL : 0 < L) : √((Gcoh 2 L).det) = π ^ 3 * L ^ 6 / (360 * √105) := by
  exact sqrt_det_Gcoh_two L hL

/-- **Eq. (cm).** For every `N ≥ 1` and every phase reference time `t0`, the semicoherent metric (mean of the `N` segment
metrics) satisfies `√det G_semi = c(N) √det G_coh(L)/N³` with `c(N)² = (5N²-4)(35N⁴-140N²+108)/(3N⁶)`.
(`PmSemiDet.sqrt_det_Gsemi_two`, `PmRefInv.det_Gsemi_two_ref`) -/
theorem pm_semicoherent (t0 L : ℝ) (hL : 0 < L) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 t0 L N).det) = cN N * √((Gcoh 2 L).det) / (N : ℝ) ^ 3 := by
  rw [det_Gsemi_two_ref t0 L N, sqrt_det_Gsemi_two L hL N hN]

/-- **Values of `c(N)`.** `c(1) = 1`, `c(2) = 3`, `c(N) → 5√21/3 ∈ [7.637, 7.638]`, and `1 ≤ c(N) ≤ 5√21/3` for all `N ≥ 1`.
(`PmCN`, `PmCNum`) -/
theorem pm_cN :
    cN 1 = 1 ∧ cN 2 = 3 ∧ Tendsto cN atTop (𝓝 (5 * √21 / 3)) ∧
      (7.637 ≤ 5 * √21 / 3 ∧ 5 * √21 / 3 ≤ 7.638) ∧ ∀ N : ℕ, 1 ≤ N → 1 ≤ cN N ∧ cN N ≤ 5 * √21 / 3 := by
  exact ⟨cN_one, cN_two, tendsto_cN, cInf_bounds, fun N hN => ⟨one_le_cN N hN, cN_le_cInf N hN⟩⟩

/-- **The metric is the mismatch metric.** For the polynomial phase with `s` frequency derivatives on `[a, b]`, the
mismatch `m(Δ) = 1 - |avg e^{iφ_Δ}|²` satisfies `m(εΔ)/ε² → Δᵀ G Δ`, `G = metricOn s t0 a b`. (`PmMismLim`) -/
theorem pm_metric_is_mismatch_metric (s : ℕ) (t0 a b : ℝ) (hab : a < b) (Δ : Fin (s + 1) → ℝ) :
    Tendsto (fun ε : ℝ => mismatch s t0 a b (ε • Δ) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (Δ ⬝ᵥ (metricOn s t0 a b *ᵥ Δ))) := by
  exact mismatch_second_order s t0 a b hab Δ

/-- **Sect. 6.2, `q = (s+1)(s+2)/2`.** For `s` frequency derivatives the coherent metric over `[0, L]` is nondegenerate and
`√det G_coh(L) = √det G_coh(1) · L^q`, `q = (s+1)(s+2)/2` (so metric cell counts grow as `L^q`); `q = 6` for `s = 2`.
(`PmGenDet`, `PmGenScale.q_two`) -/
theorem pm_general_s (s : ℕ) (L : ℝ) (hL : 0 < L) :
    0 < (Gcoh s L).det ∧ √((Gcoh s L).det) = √((Gcoh s 1).det) * L ^ ((s + 1) * (s + 2) / 2) ∧
      2 * ((s + 1) * (s + 2) / 2) = (s + 1) * (s + 2) := by
  exact ⟨det_Gcoh_pos s L hL, sqrt_det_Gcoh_pow s L hL, q_eq s⟩

/-- **Sect. 3.1, coherent resolution and the factor 64.** Entries scale as `G_ij(L) = L^(i+j+2) G_ij(1)` (0-based; the
paper's `ℓ^(i+j)` with 1-based indices), so the metric widths are `∝ 1/ℓ, 1/ℓ², 1/ℓ³`, and each doubling of the span multiplies
the cell count by `2^(1+2+3) = 64`. (`PmGenScale`) -/
theorem pm_coherent_doubling (L : ℝ) (hL : 0 < L) :
    (∀ (s : ℕ) (i j : Fin (s + 1)), Gcoh s L i j = L ^ (i.val + j.val + 2) * Gcoh s 1 i j) ∧
      √((Gcoh 2 (2 * L)).det) = 2 ^ (1 + 2 + 3) * √((Gcoh 2 L).det) ∧ (2 : ℝ) ^ (1 + 2 + 3) = 64 := by
  refine ⟨fun s i j => Gcoh_entry_scale s L hL i j, ?_, q_two.2.2⟩
  rw [sqrt_det_Gcoh_double 2 L hL, q_two.2.1]

/-- **Sect. 3.1, incoherent resolution factors.** For `N` segments of length `T` (`L = NT`): the `f` entry is `π²T²/3` for
every `N`; doubling `N` at fixed `T` multiplies `√G_ḟḟ` by `→ 2` and `√G_f̈f̈` by `→ 4`, and the template density by `→ 8 = 2 · 4`.
(`PmResol`, `PmDoubling`) -/
theorem pm_incoherent_factors (T : ℝ) (hT : 0 < T) :
    (∀ N : ℕ, 1 ≤ N → Gsemi 2 0 (N * T) N 0 0 = π ^ 2 * T ^ 2 / 3) ∧
      Tendsto (fun N : ℕ => √(Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 1 1) / √(Gsemi 2 0 (N * T) N 1 1))
        atTop (𝓝 2) ∧
      Tendsto (fun N : ℕ => √(Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N) 2 2) / √(Gsemi 2 0 (N * T) N 2 2))
        atTop (𝓝 4) ∧
      Tendsto (fun N : ℕ => √((Gsemi 2 0 (((2 * N : ℕ) : ℝ) * T) (2 * N)).det) / √((Gsemi 2 0 (N * T) N).det))
        atTop (𝓝 8) := by
  exact ⟨fun N hN => Gsemi_two_00 T hT N hN, tendsto_resolution_ratio_11 T hT, tendsto_resolution_ratio_22 T hT,
    tendsto_templates_doubleN T hT⟩

/-- **Sect. 3.1, doubling `T` gives 64 times the templates; twelfth root.** Template density `K(T,N) = √det G_semi(NT, N)`:
`K(2T, N) = 64 K(T, N)`; with the sensitivity law `D² = κ T √N`, `D¹²` and `K` agree up to the factor `c(N) ∈ [1, 5√21/3]`.
(`PmDoubling`) -/
theorem pm_twelfth_root (κ T : ℝ) (hκ : 0 < κ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) :
    √((Gsemi 2 0 (N * (2 * T)) N).det) = 64 * √((Gsemi 2 0 (N * T) N).det) ∧
      κ ^ 6 * (360 * √105 / π ^ 3) / (5 * √21 / 3) * √((Gsemi 2 0 (N * T) N).det) ≤ (κ * T * √(N : ℝ)) ^ 6 ∧
      (κ * T * √(N : ℝ)) ^ 6 ≤ κ ^ 6 * (360 * √105 / π ^ 3) * √((Gsemi 2 0 (N * T) N).det) := by
  exact ⟨templates_doubleT T hT N hN, twelfth_root κ T hκ hT N hN⟩

/-- **Exponents from doubling factors** (Sect. 3.1): templates `∝ D^(2 log a/log b)` when each doubling multiplies templates by
`a` and `D²` by `b`: `(64, 2)` and `(8, √2)` give `12`, `(2, √2)` gives `4`, `(8, 2)` gives `6`. (`PmExpo`) -/
theorem pm_exponents (a b K0 Dsq0 : ℝ) (ha : 0 < a) (hb : 1 < b) (hD : 0 < Dsq0) (n : ℕ) :
    a ^ n * K0 = K0 * (b ^ n * Dsq0 / Dsq0) ^ (Real.log a / Real.log b) ∧
      (2 * Real.log 64 / Real.log 2 = 12 ∧ 2 * Real.log 8 / Real.log √2 = 12 ∧
        2 * Real.log 2 / Real.log √2 = 4 ∧ 2 * Real.log 8 / Real.log 2 = 6) := by
  exact ⟨doubling_law a b K0 Dsq0 ha hb hD n, exponent_values⟩

/-- **Sect. 3.1, the f̈-resolution span.** With the phase referred to the span midpoint, if `ℓ L² ≤ 1.97 τ²/f` then the whole
f̈ range `[0, 5f/τ²]` of the box spans at most one unit of metric length (`√G_f̈f̈ · 5f/τ² ≤ 1`), for every number of segments.
(`PmCentred`, `PmThreshNum`) -/
theorem pm_fddot_threshold (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 1 ≤ N) (f τ : ℝ) (hf : 0 < f) (hτ : 0 < τ)
    (h : T * (N * T) ^ 2 ≤ 1.97 * τ ^ 2 / f) :
    √(Gsemi 2 (N * T / 2) (N * T) N 2 2) * (5 * f / τ ^ 2) ≤ 1 := by
  have hle : T * (N * T) ^ 2 ≤ √960 / (5 * π) * τ ^ 2 / f :=
    h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right thresh_bounds.1 (sq_nonneg τ)) hf.le)
  exact fddot_unresolved T hT N hN f τ hf hτ hle

/-- **Sect. 2.2, `N_coh = 4.12e22`.** The metric volume of the box over the year (`T_obs = 365 d`, `τ = 330` Julian years)
lies in `[4.117e22, 4.118e22]`. (`PmNcoh`, `PmNcohNum`) -/
theorem pm_Ncoh : 4.117e22 ≤ Ncoh Tyear tauRef ∧ Ncoh Tyear tauRef ≤ 4.118e22 := by
  have hT : (0 : ℝ) < Tyear := by unfold Tyear day; norm_num
  have hτ : (0 : ℝ) < tauRef := by unfold tauRef day; norm_num
  rw [Ncoh_eq Tyear tauRef hT hτ]
  unfold Tyear tauRef day
  exact Ncoh_value_bounds

/-- **Sect. 2.3, `n ≈ 9.3e10`.** `2 · 1480 s⁻¹ · 365 d = 93 346 560 000`; at duty 0.75: `70 009 920 000`. (`PmSamples`) -/
theorem pm_samples : nSamples Tyear = 93346560000 ∧ 0.75 * nSamples Tyear = 70009920000 := by
  exact ⟨nSamples_year, nSamples_year_live⟩

/-- **Sect. 2.1, SNR model.** `g` has unit mean for `c ~ U(0,1)`; with the model definition `ρ² = (4/25) T_data g/D²` and
`T_data = 2 · 0.75 · L`: `ρ²(L) = 0.24 g L/D²`; the critical span `L_* = X D²/(0.24 g)` is the unique span with `ρ²(L_*) = X`.
(`PmOrient`, `PmRho`) -/
theorem pm_snr_model (X g D : ℝ) (hg : g ≠ 0) (hD : D ≠ 0) :
    ∫ c in (0 : ℝ)..1, gOrient c = 1 ∧ (∀ L, rho2 (Tdata L) g D = 0.24 * g * L / D ^ 2) ∧
      (∀ L, rho2 (Tdata L) g D = X ↔ L = X * D ^ 2 / (0.24 * g)) := by
  exact ⟨integral_gOrient, fun L => rho2_Tdata L g D, fun L => Lstar_unique X g D L hg hD⟩

/-- **Eq. (prunelaw), App. C.** With `C = A · K L_*^q` and `L_* = X D²/(0.24 g)`: `C = A K (X/(0.24g))^q D^(2q)`; for `q = 6`,
`D¹²`. (`PmPrune`) -/
theorem pm_prunelaw (A K X g D : ℝ) (q : ℕ) (hg : g ≠ 0) :
    A * (K * Lstar X g D ^ q) = A * K * (X / (0.24 * g)) ^ q * D ^ (2 * q) ∧
      A * (K * Lstar X g D ^ 6) = A * K * (X / (0.24 * g)) ^ 6 * D ^ 12 := by
  exact ⟨prunelaw A K X g D q hg, prunelaw_twelve A K X g D hg⟩

/-- **Eqs. (amp), (local).** `Z_I(λ) = e^{-iφ_λ(t_I)} z_I(λ_I)` for every strain `x`, interval midpoint `c` and length `ℓ`.
(`PmAmp`) -/
theorem pm_amplitude (x : ℝ → ℂ) (lam : Fin 3 → ℝ) (c ℓ : ℝ) :
    ampZ x lam (c - ℓ / 2) (c + ℓ / 2) =
      Complex.exp (-(Complex.I * (phase 2 0 lam c : ℂ))) * zloc x c ℓ (localKin lam c) := by
  exact ampZ_factor x lam c ℓ

/-- **Coherent merge** (Sect. 3.1): amplitudes of adjacent intervals add, a matched signal doubles, and independent zero-mean
noise adds in energy, so the amplitude SNR grows by `√2`. (`PmMerge`, `PmNoise`) -/
theorem pm_coherent_merge (x : ℝ → ℂ) (lam : Fin 3 → ℝ) (a b c : ℝ) (hab : IntervalIntegrable x volume a b)
    (hbc : IntervalIntegrable x volume b c) (A : ℂ) (t ℓ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℂ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXY : IndepFun X Y P) (hX0 : ∫ ω, X ω ∂P = 0) (σ : ℝ) (hσ : 0 < σ)
    (hXσ : ∫ ω, ‖X ω‖ ^ 2 ∂P = σ ^ 2) (hYσ : ∫ ω, ‖Y ω‖ ^ 2 ∂P = σ ^ 2) (S : ℂ) :
    ampZ x lam a c = ampZ x lam a b + ampZ x lam b c ∧
      ampZ (fun u => A * Complex.exp (Complex.I * (phase 2 0 lam u : ℂ))) lam (t - ℓ) (t + ℓ) =
        2 * ampZ (fun u => A * Complex.exp (Complex.I * (phase 2 0 lam u : ℂ))) lam (t - ℓ) t ∧
      ‖S + S‖ / √(∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P) = √2 * (‖S‖ / σ) := by
  exact ⟨ampZ_merge x lam a b c hab hbc, merge_matched_doubles A lam t ℓ,
    merge_snr_sqrt2 hX hY hXY hX0 σ hσ hXσ hYσ S⟩

/-- **`D² ∝ T √N` for incoherent sums (sufficiency, every `N`).** In the Gaussian model (`N` segments, `2F ~ χ²₄(ν)`,
`ν = ρ²(T)(1-m)`), the threshold test on the incoherent sum has false-alarm probability `≤ 0.01` and detects with
probability `≥ 0.9` every source with `D² ≤ 0.24 g T (1-m) √N/140`; the standardized deflection is `√N ν/√8`.
(`PmSqrtLaw`) -/
theorem pm_sqrt_law (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D)
    (a : Fin (4 * N) → ℝ) (ha : ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)))
    (hdepth : D ^ 2 ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / 140) :
    gaussPi (4 * N) {x | chebThr (4 * N) 0.01 ≤ sumSq 0 x} ≤ ENNReal.ofReal 0.01 ∧
      ENNReal.ofReal 0.9 ≤ gaussPi (4 * N) {x | chebThr (4 * N) 0.01 ≤ sumSq a x} ∧
      ((∫ x, sumSq a x ∂(gaussPi (4 * N))) - ∫ x, sumSq 0 x ∂(gaussPi (4 * N))) /
        √(variance (sumSq 0) (gaussPi (4 * N))) = √(N : ℝ) * (rho2 (Tdata T) g D * (1 - m)) / √8 := by
  obtain ⟨h1, h2⟩ := incoherent_detects_paper N hN g T m D hD a ha hdepth
  exact ⟨h1, h2, deflection N hN (rho2 (Tdata T) g D * (1 - m)) a ha⟩

end GwPaper.Pm
