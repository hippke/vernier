-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhUnit
import GwExponent.Algebra.YhReflect
import GwExponent.Algebra.YhScale
import GwExponent.Algebra.YhDyadic
import GwExponent.Algebra.YhLogs
import GwExponent.Algebra.YhSBound

/-!
# Yh package: the bound for one dyadic shell (reflect, rescale, unit estimate)

Source: EXTENSION.md sect. C: "Split the rest by sign and dyadic magnitude, reflect as necessary, and rescale the time
variables so `1 ≤ H ≤ 2`." For the shell `2^r < σH ≤ 2^{r+1}`, `-20n ≤ r < n + 2`, of `f` supported in `[-T, T]⁴`
(`T ≤ 2^n`): `∫_{yeBox L} |E f_{σ,r}|³ ≤ Cu (1 + log M)³ (1 + N)² ‖f_{σ,r}‖₂³` with `M = yhMs n T` and any `N` with
`16 L 2^{3n+4} M ≤ 4^N`; `Cu` is the constant of `yh_unit`.

Plan (about 150 lines). Take `Cu` from `yh_unit`. Let `g = yhPiece n f (some (σ, r))` and `h = g` if `σ = true`,
`h = g ∘ neg` if `σ = false`.
1. `∫_{box} |E g|³ = ∫_{box} |E h|³` and `∫ ‖g‖ₑ² = ∫ ‖h‖ₑ²` (`yh_reflect`, `yh_reflect_L2`; trivial for `σ = true`).
2. Support of `h`: `h x ≠ 0 → x ∈ yeCube 4 T ∧ 2^r < yeH4 x ≤ 2^{r+1}` (`yhShell`, `yeSgn`, `yh_H4_neg`, `Set.indicator`,
   the cube is symmetric: `yh_cube_abs`, `abs_neg`).
3. `R = 2^r > 0` (`zpow_pos`); `yh_scale h _ L _ R _`: `∫_{box L} |E h|³ ≤ R⁶ ∫_{box L'} |E h_R|³`, `L' = L (1 + R³)`.
4. `h_R u = h (R • u)` vanishes unless `1 ≤ yeH4 u ≤ 2` and `|yeS (F u)| ≤ M`: `yeH4 (R • u) = R yeH4 u` (`yh_H4_smul`,
   `zpow_add_one₀`); `yeS (F u) = yeS (yhDil R (F u)) = yeS (F (R • u))` (`yh_yeS_dil`, `yh_F_smul`), and `yh_s_bound T δ` with
   `δ = 2^{-20n}` at `R • u` (`δ ≤ 2^r < |yeH4 (R • u)|`, `zpow_le_zpow_right₀`; `3 T⁴/δ⁴ = yhMs n T` by `zpow_neg`,
   `zpow_natCast`, `← zpow_mul`, `field_simp`).
5. `h_R` integrable (`Integrable.comp_smul`) and in `L²` (`yh_scale_L2` gives a finite lintegral; `memLp_two_iff_integrable_sq_norm`
   or `MemLp` from `eLpNorm_lt_top`; measurability `AEStronglyMeasurable.comp_smul`-style via `(hh.aestronglyMeasurable)` and
   the linear homeomorphism `x ↦ R • x`, or `Integrable.comp_smul` for `‖h‖²`).
6. `yh_unit` with `M = yhMs n T` (`yh_Ms_ge`), `L' ≥ L ≥ 1`, `16 L' M ≤ 16 L 2^{3n+4} M ≤ 4^N` (`R³ ≤ 2^{3(n+1)}` from
   `r ≤ n + 1`, `1 + R³ ≤ 2^{3n+4}`): `∫_{box L'} |E h_R|³ ≤ K ‖h_R‖₂³`, `K = Cu (1 + log M)³ (1 + N)²`.
7. `yh_scale_L2`: `‖h_R‖₂³ = (R⁻⁴ ‖h‖₂²)^{3/2} = R⁻⁶ ‖h‖₂³` (`ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`,
   `← Real.rpow_natCast`, `← Real.rpow_mul`); `R⁶ R⁻⁶ = 1` (`ENNReal.ofReal_mul`, `mul_inv_cancel₀`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- An a.e. strongly measurable function with finite `∫⁻ ‖g‖ₑ²` is in `L²`. -/
private theorem yh_memLp_two_of_lint (g : (Fin 4 → ℝ) → ℂ) (hm : AEStronglyMeasurable g volume)
    (h : ∫⁻ x, ‖g x‖ₑ ^ 2 < ⊤) : MemLp g 2 :=
  (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := volume) (f := g) (p := 2) (by norm_num) (by norm_num)
    hm).2 (by simpa using h)

/-- An `L²` function has finite `∫⁻ ‖g‖ₑ²`. -/
private theorem yh_lint_lt_top_of_memLp_two (g : (Fin 4 → ℝ) → ℂ) (h : MemLp g 2) : ∫⁻ x, ‖g x‖ₑ ^ 2 < ⊤ := by
  have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := volume) (f := g) (p := 2) (by norm_num)
    (by norm_num) h.aestronglyMeasurable).1 h
  simpa using this

/-- The shell estimate for a function `h` supported in the cube and in the positive shell `2^r < H ≤ 2^{r+1}`. -/
private theorem yh_piece_core (Cu : ℝ) (hCu : 0 ≤ Cu)
    (hU : ∀ M : ℝ, 2 ≤ M → ∀ L' : ℝ, 1 ≤ L' → ∀ N : ℕ, 16 * L' * M ≤ 4 ^ N →
      ∀ f : (Fin 4 → ℝ) → ℂ, Integrable f → MemLp f 2 →
      (∀ x, ¬ ((1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ M) → f x = 0) →
      ∫⁻ lam in yeBox L', ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
        ENNReal.ofReal (Cu * (1 + Real.log M) ^ 3 * (1 + (N : ℝ)) ^ 2) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((3 : ℝ) / 2))
    (L : ℝ) (hL : 1 ≤ L) (T : ℝ) (hT : 2 ≤ T) (n : ℕ) (hn : 1 ≤ n) (N : ℕ)
    (hN : 16 * L * 2 ^ (3 * n + 4) * yhMs n T ≤ 4 ^ N)
    (r : ℤ) (hr1 : -(20 * (n : ℤ)) ≤ r) (hr2 : r < (n : ℤ) + 2)
    (h : (Fin 4 → ℝ) → ℂ) (hi : Integrable h) (hm : MemLp h 2)
    (hs : ∀ x, h x ≠ 0 → x ∈ yeCube 4 T ∧ (2 : ℝ) ^ r < yeH4 x ∧ yeH4 x ≤ (2 : ℝ) ^ (r + 1)) :
    ∫⁻ lam in yeBox L, ‖yeExt yeEps4 h lam‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + (N : ℝ)) ^ 2) *
        (∫⁻ x, ‖h x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by
  set R : ℝ := (2 : ℝ) ^ r with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) r
  set L' : ℝ := L * (1 + R ^ 3) with hL'
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hL'1 : 1 ≤ L' := by
    have : 1 ≤ 1 + R ^ 3 := by linarith
    nlinarith
  have hRle : R ≤ 2 ^ (n + 1) := by
    have : r ≤ (n : ℤ) + 1 := by omega
    calc R = (2 : ℝ) ^ r := rfl
      _ ≤ (2 : ℝ) ^ ((n : ℤ) + 1) := zpow_le_zpow_right₀ (by norm_num) this
      _ = 2 ^ (n + 1) := by rw [← zpow_natCast]; push_cast; rfl
  have h1R3 : 1 + R ^ 3 ≤ 2 ^ (3 * n + 4) := by
    have h3 : R ^ 3 ≤ (2 ^ (n + 1)) ^ 3 := pow_le_pow_left₀ hR.le hRle 3
    have h4 : ((2 : ℝ) ^ (n + 1)) ^ 3 = 2 ^ (3 * n + 3) := by rw [← pow_mul]; ring_nf
    have h5 : (2 : ℝ) ^ (3 * n + 4) = 2 * 2 ^ (3 * n + 3) := by ring
    have h6 : (1 : ℝ) ≤ 2 ^ (3 * n + 3) := one_le_pow₀ (by norm_num)
    linarith
  have hM2 : 2 ≤ yhMs n T := yh_Ms_ge T hT n
  have hN' : 16 * L' * yhMs n T ≤ 4 ^ N := by
    refine le_trans ?_ hN
    have : L' ≤ L * 2 ^ (3 * n + 4) := mul_le_mul_of_nonneg_left h1R3 (by linarith)
    nlinarith
  -- the rescaled function
  have hiR : Integrable (fun x => h (R • x)) := hi.comp_smul hR.ne'
  have hL2R : ∫⁻ x, ‖h (R • x)‖ₑ ^ 2 = ENNReal.ofReal (R ^ 4)⁻¹ * ∫⁻ x, ‖h x‖ₑ ^ 2 := yh_scale_L2 h R hR
  have hmR : MemLp (fun x => h (R • x)) 2 := by
    refine yh_memLp_two_of_lint _ hiR.aestronglyMeasurable ?_
    rw [hL2R]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (yh_lint_lt_top_of_memLp_two h hm)
  have hsupp : ∀ x, ¬ ((1 ≤ yeH4 x ∧ yeH4 x ≤ 2) ∧ |yeS (yeF yeEps4 x)| ≤ yhMs n T) → h (R • x) = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨hcube, hlo, hhi⟩ := hs _ hne
    rw [yh_H4_smul] at hlo hhi
    apply hx
    have hlo' : 1 < yeH4 x := by
      have : R * 1 < R * yeH4 x := by simpa [hRdef] using hlo
      exact lt_of_mul_lt_mul_left this hR.le
    have hhi' : yeH4 x ≤ 2 := by
      have : R * yeH4 x ≤ R * 2 := by
        have : (2 : ℝ) ^ (r + 1) = R * 2 := by rw [hRdef, zpow_add_one₀ (by norm_num)]
        linarith
      exact le_of_mul_le_mul_left this hR
    refine ⟨⟨hlo'.le, hhi'⟩, ?_⟩
    have hδ0 : (0 : ℝ) < (2 : ℝ) ^ (-(20 * (n : ℤ))) := zpow_pos (by norm_num) _
    have hδ1 : (2 : ℝ) ^ (-(20 * (n : ℤ))) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hδR : (2 : ℝ) ^ (-(20 * (n : ℤ))) ≤ |yeH4 (R • x)| := by
      rw [yh_H4_smul]
      have h1 : (2 : ℝ) ^ (-(20 * (n : ℤ))) ≤ R := zpow_le_zpow_right₀ (by norm_num) hr1
      have h2 : R * 1 < R * yeH4 x := by nlinarith
      rw [abs_of_pos (by nlinarith)]
      nlinarith
    have hb := yh_s_bound T _ hδ0 hδ1 (by linarith) (R • x) hcube hδR
    have heq : yeS (yeF yeEps4 x) = yeS (yeF yeEps4 (R • x)) := by
      rw [yh_F_smul, yh_yeS_dil R hR.ne']
    rw [heq]
    refine hb.trans (le_of_eq ?_)
    unfold yhMs
    have e : ((2 : ℝ) ^ (-(20 * (n : ℤ)))) ^ 4 = ((2 : ℝ) ^ (80 * n))⁻¹ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (2 : ℝ) (80 * n), ← zpow_neg]
      congr 1
      push_cast
      ring
    rw [e]
    field_simp
  have hu := hU (yhMs n T) hM2 L' hL'1 N hN' _ hiR hmR hsupp
  refine (yh_scale h hi L (by linarith) R hR).trans ?_
  refine (mul_le_mul' le_rfl hu).trans ?_
  rw [hL2R, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num)]
  have e6 : ((R ^ 4)⁻¹) ^ ((3 : ℝ) / 2) = (R ^ 6)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast R 4, ← Real.rpow_mul hR.le]
    norm_num
  have e : ENNReal.ofReal (R ^ 6) * ENNReal.ofReal ((R ^ 4)⁻¹ ^ ((3 : ℝ) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), e6, mul_inv_cancel₀ (by positivity)]
    simp
  refine le_of_eq ?_
  calc ENNReal.ofReal (R ^ 6) * (ENNReal.ofReal (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + (N : ℝ)) ^ 2) *
        (ENNReal.ofReal ((R ^ 4)⁻¹ ^ ((3 : ℝ) / 2)) * (∫⁻ x, ‖h x‖ₑ ^ 2) ^ ((3 : ℝ) / 2)))
      = (ENNReal.ofReal (R ^ 6) * ENNReal.ofReal ((R ^ 4)⁻¹ ^ ((3 : ℝ) / 2))) *
        ENNReal.ofReal (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + (N : ℝ)) ^ 2) *
        (∫⁻ x, ‖h x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by ring
    _ = _ := by rw [e, one_mul]

theorem yh_piece_signed : ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ L : ℝ, 1 ≤ L → ∀ T : ℝ, 2 ≤ T → ∀ n : ℕ, 1 ≤ n → T ≤ 2 ^ n →
    ∀ N : ℕ, 16 * L * 2 ^ (3 * n + 4) * yhMs n T ≤ 4 ^ N →
    ∀ f : (Fin 4 → ℝ) → ℂ, Integrable f → MemLp f 2 → (∀ x, x ∉ yeCube 4 T → f x = 0) →
    ∀ σ : Bool, ∀ r : ℤ, -(20 * (n : ℤ)) ≤ r → r < (n : ℤ) + 2 →
      ∫⁻ lam in yeBox L, ‖yeExt yeEps4 (yhPiece n f (some (σ, r))) lam‖ₑ ^ (3 : ℝ) ≤
        ENNReal.ofReal (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + (N : ℝ)) ^ 2) *
          (∫⁻ x, ‖yhPiece n f (some (σ, r)) x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨Cu, hCu, hU⟩ := yh_unit
  refine ⟨Cu, hCu, ?_⟩
  intro L hL T hT n hn hTn N hN f hf hf2 hfS σ r hr1 hr2
  set g : (Fin 4 → ℝ) → ℂ := yhPiece n f (some (σ, r)) with hg
  have hgi : Integrable g := yh_piece_integrable n f hf _
  have hgm : MemLp g 2 := yh_piece_memLp n f hf2 _
  have hgs : ∀ x, g x ≠ 0 → x ∈ yeCube 4 T ∧ yeSgn σ * yeH4 x ∈ Set.Ioc ((2 : ℝ) ^ r) ((2 : ℝ) ^ (r + 1)) := by
    intro x hx
    have hx' : x ∈ yhShell σ r ∧ f x ≠ 0 := by
      by_contra hcon
      apply hx
      simp only [hg, yhPiece, Set.indicator_apply]
      by_cases h1 : x ∈ yhShell σ r
      · have : f x = 0 := by by_contra h2; exact hcon ⟨h1, h2⟩
        simp [this]
      · simp [h1]
    refine ⟨?_, hx'.1.1, hx'.1.2⟩
    by_contra hc
    exact hx'.2 (hfS x hc)
  cases σ
  · -- negative shell: reflect
    set h : (Fin 4 → ℝ) → ℂ := fun x => g (-x) with hh
    have hhi : Integrable h := hgi.comp_neg
    have hL2 : ∫⁻ x, ‖h x‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := yh_reflect_L2 g
    have hhm : MemLp h 2 :=
      yh_memLp_two_of_lint h hhi.aestronglyMeasurable (by rw [hL2]; exact yh_lint_lt_top_of_memLp_two g hgm)
    have hhs : ∀ x, h x ≠ 0 → x ∈ yeCube 4 T ∧ (2 : ℝ) ^ r < yeH4 x ∧ yeH4 x ≤ (2 : ℝ) ^ (r + 1) := by
      intro x hx
      obtain ⟨hc, hb1, hb2⟩ := hgs (-x) hx
      refine ⟨?_, ?_, ?_⟩
      · rw [yh_cube_abs] at hc ⊢
        intro i
        simpa using hc i
      · rw [yh_H4_neg] at hb1
        simpa [yeSgn] using hb1
      · rw [yh_H4_neg] at hb2
        simpa [yeSgn] using hb2
    have := yh_piece_core Cu hCu hU L hL T hT n hn N hN r hr1 hr2 h hhi hhm hhs
    rw [hL2] at this
    rw [← yh_reflect g L]
    exact this
  · have hhs : ∀ x, g x ≠ 0 → x ∈ yeCube 4 T ∧ (2 : ℝ) ^ r < yeH4 x ∧ yeH4 x ≤ (2 : ℝ) ^ (r + 1) := by
      intro x hx
      obtain ⟨hc, hb1, hb2⟩ := hgs x hx
      exact ⟨hc, by simpa [yeSgn] using hb1, by simpa [yeSgn] using hb2⟩
    exact yh_piece_core Cu hCu hU L hL T hT n hn N hN r hr1 hr2 g hgi hgm hhs

end GwExponent.Algebra
