-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrRC
import GwExponent.Algebra.XrRate
import GwExponent.Algebra.XrReach
import GwExponent.Algebra.XrAnderson

/-!
# Per-test bound, reachable thresholds (package `XrReachable`)

Source: G1CLASS_S.md sect. 4, Case R' (with tilt cap `t_max = 1/(4a₊)` instead of `c/a₊`, `c = 1/40`, and the
elementary reverse Chernoff `xr_reverse_chernoff` instead of the Berry-Esseen one).
Let `aₖ = a₊ > 0` be the largest coefficient, `T = 1/(4aₖ)`, `η ≤ Λ'(T)`, `p = P₀(η ≤ Y) > 0`, `L = ln(1/p)`,
`0 < ε ≤ 1`. If `8 √L · d ≤ ε² ‖A⁺‖_F` then `P_m(η ≤ Y) ≤ e^ε · 9216 e^{80√L} · p`.

Proof plan.
* If `L = 0` then `p = 1` (`Real.log_eq_zero`/`one_div`, `xrP0_le_one`): `P_m ≤ 1 = p ≤ e^ε D p`
  (`xrPm_le_one`, `1 ≤ xrDtrue L`, `Real.one_le_exp`). Assume `L > 0` below.
* Tilt range: `2Taᵢ ≤ 1/2 < 1` and `4taᵢ ≤ 1` for `0 ≤ t ≤ T` (`htop`, `aₖ > 0`).
* If `η < 0`: `{0 ≤ Y} ⊆ {η ≤ Y}` (`xrP0_anti`), `xr_reverse_chernoff` at `t = 0` (`xr_rate_zero`, `xr_cgfD_zero`,
  `∃ i, aᵢ ≠ 0` from `k`) gives `p ≥ 1/9216`; `P_m ≤ 1 ≤ 9216 p ≤ e^ε D p`.
* If `0 ≤ η`: `xr_reach` gives `t ∈ [0, T]` with `Λ'(t) = η`. `xr_anderson`, then `xr_chernoff` with `m⁺` at `s = t`:
  `P_m ≤ exp(-tη + Λ(t) + φ_{m⁺}(t)) = exp(-I(t) + φ_{m⁺}(t))` (`xrRate`). `xr_phi_mask_le`: `φ_{m⁺}(t) ≤ 2td`.
  `xr_null_chernoff` (`Λ'(t) ≤ η`): `p ≤ e^{-I(t)}`, so `I(t) ≤ L` (`Real.le_log_iff_exp_le`/`Real.log_le_log`).
  `xr_tF2_le`: `t √F2 ≤ √I ≤ √L`; with the hypothesis, `2td ≤ 2 (√L/√F2)·(ε² √F2/(8√L)) = ε²/4 ≤ ε`
  (`F2 > 0` since `aₖ > 0`: `Finset.single_le_sum`). `xr_reverse_chernoff` at `t` (`η = Λ'(t)`):
  `e^{-I(t)} ≤ 9216 e^{40 t σ_t} p`, and `xr_tsig_le`: `t σ_t ≤ 2√I ≤ 2√L`, so `e^{40tσ} ≤ e^{80√L}`.
  Combine: `P_m ≤ e^{ε} · 9216 e^{80√L} · p` (`Real.exp_add`, `Real.exp_le_exp`, `mul_le_mul`).

`xr_proxy_le` (interface "proxy ≤ C · p" for the no-split optimal-tilt Chernoff proxy `e^{-I(t)} = inf_s e^{-sη} M(s)`,
`η = Λ'(t)`): for `t ≥ 0` with `4taᵢ ≤ 1` (tilt cap) and some `aᵢ ≠ 0`: `e^{-I(t)} ≤ 9216 e^{80√L} p`.
Proof: `xr_reverse_chernoff`, `xr_tsig_le`, and `I(t) ≤ L` from `xr_null_chernoff` (as above).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

/-- At a tilt `t` within the cap, `I(t) ≤ L = ln(1/p)` and `e^{-I(t)} ≤ 9216 e^{80√L} p`
(Chernoff bound for `p`, reverse Chernoff bound, and `tσ_t ≤ 2√I`). -/
private lemma xr_key (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 4 * t * a i ≤ 1) (hp : 0 < xrP0 a (xrCgfD a t)) :
    xrRate a t ≤ Real.log (1 / xrP0 a (xrCgfD a t)) ∧
      Real.exp (-xrRate a t) ≤
        xrDtrue (Real.log (1 / xrP0 a (xrCgfD a t))) * xrP0 a (xrCgfD a t) := by
  have ht1 : ∀ i, 2 * t * a i < 1 := fun i => by linarith [ht i]
  set p := xrP0 a (xrCgfD a t) with hpdef
  have hnull : p ≤ Real.exp (-xrRate a t) := xr_null_chernoff a ht0 ht1 le_rfl
  have hI : xrRate a t ≤ Real.log (1 / p) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hp hnull
    rw [Real.log_exp] at this
    linarith
  refine ⟨hI, ?_⟩
  have hrc := xr_reverse_chernoff a ha ht0 ht1
  have hsig := xr_tsig_le a ht0 ht
  have hsq : Real.sqrt (xrRate a t) ≤ Real.sqrt (Real.log (1 / p)) := Real.sqrt_le_sqrt hI
  have h40 : 40 * t * Real.sqrt (xrSig2 a t) ≤ 80 * Real.sqrt (Real.log (1 / p)) := by
    nlinarith
  have h1 : Real.exp (-xrRate a t) =
      Real.exp (-xrRate a t - 40 * t * Real.sqrt (xrSig2 a t)) *
        Real.exp (40 * t * Real.sqrt (xrSig2 a t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-xrRate a t - 40 * t * Real.sqrt (xrSig2 a t)) ≤ 9216 * p := by
    linarith
  have h3 : Real.exp (40 * t * Real.sqrt (xrSig2 a t)) ≤ Real.exp (80 * Real.sqrt (Real.log (1 / p))) :=
    Real.exp_le_exp.mpr h40
  rw [h1]
  unfold xrDtrue
  calc _ ≤ (9216 * p) * Real.exp (80 * Real.sqrt (Real.log (1 / p))) :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem xr_reachable_case (a m : ι → ℝ) {k : ι} (hk : 0 < a k) (htop : ∀ i, a i ≤ a k) (η : ℝ)
    (hη : η ≤ xrCgfD a (1 / (4 * a k))) {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1)
    (hp : 0 < xrP0 a η)
    (hG1 : 8 * Real.sqrt (Real.log (1 / xrP0 a η)) * xrD a m ≤ eps ^ 2 * Real.sqrt (xrF2 a)) :
    xrPm a m η ≤ Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η := by
  have ha : ∃ i, a i ≠ 0 := ⟨k, hk.ne'⟩
  have hD1 : (1 : ℝ) ≤ xrDtrue (Real.log (1 / xrP0 a η)) := by
    unfold xrDtrue
    have : (1 : ℝ) ≤ Real.exp (80 * Real.sqrt (Real.log (1 / xrP0 a η))) := Real.one_le_exp (by positivity)
    nlinarith
  have hE1 : (1 : ℝ) ≤ Real.exp eps := Real.one_le_exp he0.le
  have hpow : 0 ≤ xrP0 a η := hp.le
  have hDge : (9216 : ℝ) ≤ xrDtrue (Real.log (1 / xrP0 a η)) := by
    unfold xrDtrue
    have : (1 : ℝ) ≤ Real.exp (80 * Real.sqrt (Real.log (1 / xrP0 a η))) := Real.one_le_exp (by positivity)
    nlinarith
  -- `L = 0` forces `p = 1`
  by_cases hL : Real.log (1 / xrP0 a η) = 0
  · have hp1 : xrP0 a η = 1 := by
      rw [one_div, Real.log_inv] at hL
      have h0 : Real.log (xrP0 a η) = 0 := by linarith
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · linarith
      · exact h
      · linarith
    have := xrPm_le_one a m η
    rw [hp1] at hD1 ⊢
    rw [mul_one]
    nlinarith [mul_le_mul hE1 hD1 zero_le_one (Real.exp_pos eps).le]
  have hLpos : 0 < Real.log (1 / xrP0 a η) := by
    rw [one_div, Real.log_inv]
    have : Real.log (xrP0 a η) ≤ 0 := Real.log_nonpos hpow (xrP0_le_one a η)
    rw [one_div, Real.log_inv] at hL
    rcases this.lt_or_eq with h | h
    · linarith
    · exact absurd (by linarith) hL
  by_cases hneg : η < 0
  · -- the threshold is negative: `p ≥ 1/9216`
    have hrc := xr_reverse_chernoff a ha (le_refl (0 : ℝ)) (t := 0) (by intro i; simp)
    rw [xr_rate_zero, xr_cgfD_zero] at hrc
    have hanti := xrP0_anti a hneg.le
    have hone : (1 : ℝ) ≤ 9216 * xrP0 a η := by
      simp at hrc
      linarith
    have := xrPm_le_one a m η
    have h9 : 9216 * xrP0 a η ≤ xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η :=
      mul_le_mul_of_nonneg_right hDge hpow
    calc xrPm a m η ≤ 1 := this
      _ ≤ xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η := hone.trans h9
      _ ≤ Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (by linarith) hpow) hE1
  · push Not at hneg
    set T := 1 / (4 * a k) with hT
    have hT0 : 0 ≤ T := by positivity
    have hTa : ∀ i, 2 * T * a i < 1 := fun i => by
      have h1 : T * a i ≤ T * a k := mul_le_mul_of_nonneg_left (htop i) hT0
      have h2 : T * a k = 1 / 4 := by rw [hT]; field_simp
      linarith
    obtain ⟨t, ht0, htT, hteq⟩ := xr_reach a hT0 hTa hneg hη
    have ht4 : ∀ i, 4 * t * a i ≤ 1 := fun i => by
      have h1 : t * a i ≤ t * a k := mul_le_mul_of_nonneg_left (htop i) ht0
      have h2 : T * a k = 1 / 4 := by rw [hT]; field_simp
      have h3 : t * a k ≤ T * a k := mul_le_mul_of_nonneg_right htT hk.le
      linarith
    have ht1 : ∀ i, 2 * t * a i < 1 := fun i => by linarith [ht4 i]
    subst hteq
    obtain ⟨hI, hexp⟩ := xr_key a ha ht0 ht4 hp
    have hand := xr_anderson a m (xrCgfD a t)
    have hch := xr_chernoff a (xrMask a m) ht0 ht1 (xrCgfD a t)
    have hphi := xr_phi_mask_le a m ht0 ht4
    -- the signal term is small
    have htF : t * Real.sqrt (xrF2 a) ≤ Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) := by
      have h1 := xr_tF2_le a ht0 ht1
      have h2 : t * Real.sqrt (xrF2 a) ≤ Real.sqrt (xrRate a t) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, Real.sq_sqrt (xrF2_nonneg a)]
        exact h1
      exact h2.trans (Real.sqrt_le_sqrt hI)
    have hsqpos : 0 < Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) := by
      exact Real.sqrt_pos.mpr hLpos
    have hd0 := xrD_nonneg a m
    have hmul : 8 * Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) * xrD a m * t ≤
        eps ^ 2 * (t * Real.sqrt (xrF2 a)) := by
      have := mul_le_mul_of_nonneg_right hG1 ht0
      linarith
    have hmul2 : eps ^ 2 * (t * Real.sqrt (xrF2 a)) ≤
        eps ^ 2 * Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) :=
      mul_le_mul_of_nonneg_left htF (sq_nonneg _)
    have h8 : 8 * (t * xrD a m) ≤ eps ^ 2 := by
      have h := hmul.trans hmul2
      have : Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) * (8 * (t * xrD a m)) ≤
          Real.sqrt (Real.log (1 / xrP0 a (xrCgfD a t))) * eps ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this hsqpos
    have h2td : 2 * t * xrD a m ≤ eps := by nlinarith
    have hex : Real.exp (-(t * xrCgfD a t) + xrCgf a t + xrPhi a (xrMask a m) t) ≤
        Real.exp eps * Real.exp (-xrRate a t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold xrRate
      linarith
    calc xrPm a m (xrCgfD a t) ≤ xrPm a (xrMask a m) (xrCgfD a t) := hand
      _ ≤ _ := hch
      _ ≤ Real.exp eps * Real.exp (-xrRate a t) := hex
      _ ≤ Real.exp eps * (xrDtrue (Real.log (1 / xrP0 a (xrCgfD a t))) * xrP0 a (xrCgfD a t)) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = _ := by ring

theorem xr_proxy_le (a : ι → ℝ) (ha : ∃ i, a i ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ i, 4 * t * a i ≤ 1) (hp : 0 < xrP0 a (xrCgfD a t)) :
    Real.exp (-xrRate a t) ≤
      xrDtrue (Real.log (1 / xrP0 a (xrCgfD a t))) * xrP0 a (xrCgfD a t) := by
  exact (xr_key a ha ht0 ht hp).2

end GwExponent.Algebra
