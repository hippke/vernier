-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Stability.Quant

/-!
# Relative threshold stability, asymptotic form

Derive `stability` from `stability_quant` with `L = log D`, `δ = D^{-g}`,
`h = D^{-g/2}`, a fixed `r > 2(a + Kx + 2)/g`, `w = ⌊(log D)^c⌋₊`; every term of `irrBound` is
`O(D^{-Kx})` (the flatness term is `D^{a - gr/2 + o(1)}`, the others are `exp(-Ω((log D)²))` times
polynomials), `pGood ≥ c (8 log³ D)^{-r}/2` for large `D`, so the relative error is
`ε(D) = O((log D)^{4+3r} D^{-g/2}) → 0`; finally `A_h ⊆ A_hv`. The plan below is the full proof
of `stability_quant` for reference.

Assemble §§4–5 of the paper with `L = log D`, `δ = D^{-g}`, `h = √δ`, `η = L⁻⁴`,
`u = 8L²δ`, `v = h/(16L²)`, and a fixed integer `r > 2(a + Kx + 3)/g`.

Regular set (complement has probability `O(D^{-Kx})`): `‖gᵢ‖ ≤ L`, `|Fᵢ| ≤ L²` for all gates
(`grad_tail`, `score_tail`, union over `≤ D^a` gates); every clause of `E` is `NearFlat` with
`(h, r, η)` (`nearFlat_fail_prob`: `D^a (log D)^{cr} C (h/η)^r`); the `convex_sep` event fails
(`convex_sep_fail_prob`: `(D^a+1)^r (rL³+2)^r exp(L²h + 8 - L²/(3r))`).
For regular `x ∈ E_δ \ E \ A_h` pick a relaxed-passing clause; `positive_direction` gives `w`;
Z is *good* if `‖P_V Z - w‖ ≤ 1/(8L³)`, `|⟪gᵢ - P_V gᵢ, Z⟫| ≤ Lη` for the clause's near gates and
`|Fᵢ(Z)|, |⟪gᵢ(x), Z⟫| ≤ L²` for all gates; then `⟪gᵢ, Z⟫ ≥ 1/(4L²)` for near gates and
`rotation_keeps` puts the whole arc `[u, v]` inside `B = E \ A` while `x ∉ B`. Good `Z` has
probability `≥ c_r (8L³)^{-r} - (tails)` (`small_ball_proj`, `gauss_linear_tail_abs`, `score_tail`).
Define the measurable set `S = {(x, z) : x regular, x ∈ E_δ \ E \ A_h, z good for x}` (goodness:
"there is a clause of `E` passing with relaxation `δ` whose near gates satisfy the inequalities");
`arc_bound` then gives `p_r · P(regular ∩ E_δ \ E \ A_h) ≤ u/(v-u) P(E \ A)`, and
`u/((v-u) p_r) = O(L^{4+3r} √δ) → 0`. Finally `E_δ \ A_hv ⊆ (E \ A) ∪ (E_δ \ E \ A_h) ∪ irregular`
because `A_h ⊆ A_hv`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

/-- The polynomial factor `D^p` is absorbed by the Gaussian-type factor `exp(-(log D)²/4)`:
for `D ≥ exp(4|p|)` one has `D^p · exp(-(log D)²/4) ≤ 1`. -/
private lemma rpow_mul_exp_neg_sq_le_one (p D : ℝ) (hD : Real.exp (4 * |p|) ≤ D) :
    D ^ p * Real.exp (-(Real.log D) ^ 2 / 4) ≤ 1 := by
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hL : 4 * |p| ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos _) hD
    rwa [Real.log_exp] at this
  have hp : p ≤ Real.log D / 4 := by linarith [le_abs_self p]
  have hL0 : 0 ≤ Real.log D := by linarith [abs_nonneg p]
  rw [Real.rpow_def_of_pos hD0, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hp)]

/-- The gradient tail is dominated by the Gaussian-type factor for `L ≥ 4`. -/
private lemma grad_tail_le_exp_sq {L : ℝ} (hL : 4 ≤ L) :
    Real.exp (-(L - 1) ^ 2 / 2) ≤ Real.exp (-(L ^ 2 / 4)) := by
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Every gate's half gradient is symmetric-matrix-induced: `A` of a gate is symmetric. -/
private lemma gate_isSymm {d : ℕ} (g : Gate d) : g.A.IsSymm := by
  have h := g.psd.isHermitian
  unfold Matrix.IsHermitian at h
  have hmap : g.A.transpose.map (starRingEnd ℝ) = g.A.transpose := by
    ext i j; simp
  rw [Matrix.IsSymm]
  rw [← hmap]
  exact h

/-- Off the regular set, some gate has a large gradient or a large score. The union over the at
most `card ι` gates has probability `O(card ι · exp(-(log D)²/4))`, which is absorbed by
`D^{-Kx}` in the main theorem. -/
private lemma irregular_fail_prob {d : ℕ} {ι : Type*} [Fintype ι] (bank : ι → Gate d) {L : ℝ}
    (hL : 4 ≤ L) :
    γ d {x | ∃ i, ¬ (‖(bank i).grad x‖ ≤ L ∧ |(bank i).score x| ≤ L ^ 2)} ≤
      ENNReal.ofReal (Fintype.card ι * (Real.exp (-(L ^ 2 / 4)) + 2 * Real.exp (-(L ^ 2 / 4)))) := by
  have hsub : {x | ∃ i, ¬ (‖(bank i).grad x‖ ≤ L ∧ |(bank i).score x| ≤ L ^ 2)} ⊆
      ⋃ i, ({x | L < ‖(bank i).grad x‖} ∪ {x | 4 * (L ^ 2 / 4) < |(bank i).score x|}) := by
    intro x ⟨i, hi⟩
    simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨i, ?_⟩
    have h4 : 4 * (L ^ 2 / 4) = L ^ 2 := by ring
    rw [h4]
    rcases not_and_or.mp hi with h | h
    · exact Or.inl (not_le.mp h)
    · exact Or.inr (not_le.mp h)
  have hgate : ∀ i : ι, γ d ({x | L < ‖(bank i).grad x‖} ∪
      {x | 4 * (L ^ 2 / 4) < |(bank i).score x|}) ≤
      ENNReal.ofReal (Real.exp (-(L ^ 2 / 4)) + 2 * Real.exp (-(L ^ 2 / 4))) := by
    intro i
    have hg := grad_tail (bank i).A (gate_isSymm (bank i)) (le_of_eq (bank i).frob)
      (by linarith : (1:ℝ) ≤ L)
    have hs := score_tail (bank i) (by nlinarith : (1:ℝ) ≤ L ^ 2 / 4)
    have hg' : γ d {x | L < ‖(bank i).grad x‖} ≤ ENNReal.ofReal (Real.exp (-(L ^ 2 / 4))) :=
      le_trans hg (ENNReal.ofReal_le_ofReal (grad_tail_le_exp_sq hL))
    refine le_trans (measure_union_le _ _) (le_trans (add_le_add hg' hs) ?_)
    exact le_of_eq (ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)).symm
  calc γ d {x | ∃ i, ¬ (‖(bank i).grad x‖ ≤ L ∧ |(bank i).score x| ≤ L ^ 2)}
      ≤ γ d (⋃ i, ({x | L < ‖(bank i).grad x‖} ∪ {x | 4 * (L ^ 2 / 4) < |(bank i).score x|})) :=
        measure_mono hsub
    _ ≤ ∑ i, γ d ({x | L < ‖(bank i).grad x‖} ∪ {x | 4 * (L ^ 2 / 4) < |(bank i).score x|}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-(L ^ 2 / 4)) + 2 * Real.exp (-(L ^ 2 / 4))) :=
        Finset.sum_le_sum (fun i _ => hgate i)
    _ = ENNReal.ofReal (Fintype.card ι * (Real.exp (-(L ^ 2 / 4)) + 2 * Real.exp (-(L ^ 2 / 4)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- A power of `log D` times a negative power of `D` tends to zero: this is the size
`L^{4+3r} √δ → 0` of the stability error `ε(D)` in the main theorem. -/
private lemma log_pow_mul_rpow_neg_tendsto (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun D : ℝ => Real.log D ^ k * D ^ (-s)) Filter.atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with D hD
  rw [Real.rpow_neg hD.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Powers of `log D` times a negative power of `D` are eventually at most any positive bound. -/
private lemma ev_rpow_log_le (q : ℝ) (hq : q < 0) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℝ in Filter.atTop, D ^ q * Real.log D ^ k ≤ η := by
  have h : Filter.Tendsto (fun D : ℝ => Real.log D ^ k * D ^ q) Filter.atTop (nhds 0) := by
    simpa using log_pow_mul_rpow_neg_tendsto k (neg_pos.mpr hq)
  filter_upwards [h.eventually_lt_const hη] with D hD
  rw [mul_comm]
  exact hD.le

/-- Gaussian decay: `D^q (log D)^k exp(f D)` is eventually at most `η` when `f D = -κ (log D)²`
with `κ > 0`, since `exp(f D) = D^(-κ log D)` is a power of `D` with a growing exponent. -/
private lemma ev_gauss_le {κ : ℝ} (hκ : 0 < κ) (f : ℝ → ℝ) (hf : ∀ D : ℝ, f D = -(κ * Real.log D ^ 2))
    (q : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℝ in Filter.atTop, D ^ q * Real.log D ^ k * Real.exp (f D) ≤ η := by
  have h1 := ev_rpow_log_le (-1) (by norm_num) k hη
  have h2 : ∀ᶠ D : ℝ in Filter.atTop, (q + 1) / κ ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, Filter.eventually_ge_atTop (1 : ℝ)] with D hD1 hD2 hD3
  have hD0 : 0 < D := by linarith
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD3
  have hκL : q + 1 ≤ κ * Real.log D := by
    have := (div_le_iff₀ hκ).mp hD2
    linarith [mul_comm κ (Real.log D)]
  have hexp : Real.exp (f D) = D ^ (-(κ * Real.log D)) := by
    rw [hf D, Real.rpow_def_of_pos hD0]
    congr 1
    ring
  have hle : D ^ q * D ^ (-(κ * Real.log D)) ≤ D ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hD0]
    exact Real.rpow_le_rpow_of_exponent_le hD3 (by linarith)
  have hk : 0 ≤ Real.log D ^ k := pow_nonneg hL k
  calc D ^ q * Real.log D ^ k * Real.exp (f D)
      = Real.log D ^ k * (D ^ q * D ^ (-(κ * Real.log D))) := by rw [hexp]; ring
    _ ≤ Real.log D ^ k * D ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hle hk
    _ = D ^ (-1 : ℝ) * Real.log D ^ k := mul_comm _ _
    _ ≤ η := hD1

/-- `(D^x)^n = D^(x n)` for a natural power `n`. -/
private lemma rpow_pow_nat' (D x : ℝ) (hD : 0 ≤ D) (n : ℕ) : (D ^ x) ^ n = D ^ (x * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hD]

/-- Absorbing a power: if `D^(a + Kx) X ≤ 1` then `D^a X ≤ D^(-Kx)`. -/
private lemma rpow_absorb {D : ℝ} (hD : 0 < D) (a Kx X : ℝ) (_hX : 0 ≤ X)
    (h : D ^ (a + Kx) * X ≤ 1) : D ^ a * X ≤ D ^ (-Kx) := by
  have hp : 0 < D ^ Kx := Real.rpow_pos_of_pos hD _
  have hp' : D ^ Kx ≠ 0 := hp.ne'
  rw [Real.rpow_add hD] at h
  rw [Real.rpow_neg hD.le]
  have e : D ^ a * X = (D ^ Kx)⁻¹ * (D ^ a * D ^ Kx * X) := by
    field_simp
  rw [e]
  calc (D ^ Kx)⁻¹ * (D ^ a * D ^ Kx * X) ≤ (D ^ Kx)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
    _ = (D ^ Kx)⁻¹ := mul_one _

/-- The relative-error quotient of `stability_quant` is bounded by `256 L⁴ δ / h`. -/
private lemma ratio_le (L h δ : ℝ) (hL : 0 < L) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hs : 256 * L ^ 4 * δ ≤ h) :
    0 ≤ 8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) ∧
      8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) ≤ 256 * L ^ 4 * δ / h := by
  have hL4 : 0 ≤ L ^ 4 * δ := mul_nonneg (by positivity) hδ
  have hL2 : 0 < L ^ 2 := by positivity
  have hden : h / (16 * L ^ 2) - 8 * L ^ 2 * δ = (h - 128 * L ^ 4 * δ) / (16 * L ^ 2) := by
    field_simp
    ring
  have hpos : 0 < h - 128 * L ^ 4 * δ := by nlinarith
  rw [hden]
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) hδ) (div_nonneg hpos.le (by positivity))
  · rw [div_div_eq_mul_div, div_le_div_iff₀ hpos hh]
    nlinarith [mul_nonneg hL4 (sub_nonneg.mpr hs)]

/-- The threshold alarm events grow with the relaxation `u`. -/
private lemma set_mono_thr {ι : Type*} {d : ℕ} (E : PosEvent ι) (bank : ι → Gate d) {u v : ℝ}
    (huv : u ≤ v) : E.set bank u ⊆ E.set bank v := by
  rintro x ⟨c, hc, hall⟩
  refine ⟨c, hc, fun i hi => ?_⟩
  have := hall i hi
  unfold Gate.Pass at this ⊢
  linarith

/-- The relative error `ε` of the threshold bound: the quotient is at most
`(512 · 8^r / cc) · L^(3r+4) h` once `256 L⁴ δ ≤ h` and `P ≥ cc ((8L³)⁻¹)^r / 2`. -/
private lemma eps_bound (cc L h δ P : ℝ) (r : ℕ) (hcc : 0 < cc) (hL : 0 < L) (hh : 0 < h)
    (hδ : δ = h * h) (hs : 256 * L ^ 4 * δ ≤ h) (hP : cc * ((8 * L ^ 3)⁻¹) ^ r / 2 ≤ P) :
    8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) / P ≤
      512 * 8 ^ r / cc * (L ^ (3 * r + 4) * h) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact mul_self_nonneg h
  obtain ⟨hX0, hX⟩ := ratio_le L h δ hL hh hδ0 hs
  have hq : 256 * L ^ 4 * δ / h = 256 * L ^ 4 * h := by
    rw [hδ]
    field_simp
  rw [hq] at hX
  have hQ : ((8 * L ^ 3)⁻¹) ^ r = ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ := by
    rw [inv_pow, mul_pow, ← pow_mul]
  have hK : 0 < (8 : ℝ) ^ r * L ^ (3 * r) := mul_pos (pow_pos (by norm_num) r) (pow_pos hL _)
  have hP0 : 0 < cc * ((8 * L ^ 3)⁻¹) ^ r / 2 := by
    rw [hQ]
    exact div_pos (mul_pos hcc (inv_pos.mpr hK)) two_pos
  calc 8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) / P
      ≤ 8 * L ^ 2 * δ / (h / (16 * L ^ 2) - 8 * L ^ 2 * δ) / (cc * ((8 * L ^ 3)⁻¹) ^ r / 2) :=
        div_le_div_of_nonneg_left hX0 hP0 hP
    _ ≤ 256 * L ^ 4 * h / (cc * ((8 * L ^ 3)⁻¹) ^ r / 2) :=
        div_le_div_of_nonneg_right hX hP0.le
    _ = 512 * 8 ^ r / cc * (L ^ (3 * r + 4) * h) := by
        rw [hQ]
        field_simp
        ring

/-- The good-direction probability is at least `cc ((8L³)⁻¹)^r / 2` once the error terms are
smaller than the main term: `pGood` subtracts the gate and width tails. -/
private lemma pGood_ge {cc L Dn : ℝ} {r m N w : ℕ} (hcc : 0 < cc) (hL : 0 < L)
    (hN : (N : ℝ) ≤ Dn) (hw : (w : ℝ) ≤ L ^ m) (hD : 0 ≤ Dn)
    (h1 : Dn * L ^ (3 * r) * Real.exp (-(L ^ 2) / 4) ≤ cc / (16 * 8 ^ r))
    (h2 : L ^ (m + 3 * r) * Real.exp (-(L ^ 2) / 4) ≤ cc / (8 * 8 ^ r)) :
    cc * ((8 * L ^ 3)⁻¹) ^ r / 2 ≤ pGood cc L r N w := by
  have hK : 0 < (8 : ℝ) ^ r * L ^ (3 * r) := mul_pos (pow_pos (by norm_num) r) (pow_pos hL _)
  have hQ : ((8 * L ^ 3)⁻¹) ^ r = ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ := by
    rw [inv_pow, mul_pow, ← pow_mul]
  have he2 : Real.exp (-(L ^ 2) / 2) ≤ Real.exp (-(L ^ 2) / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg L])
  have t1 : (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 4) ≤ Dn * 2 * Real.exp (-(L ^ 2) / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hN (by norm_num)) le_rfl (Real.exp_pos _).le
      (mul_nonneg hD (by norm_num))
  have t2 : (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 2) ≤ Dn * 2 * Real.exp (-(L ^ 2) / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hN (by norm_num)) he2 (Real.exp_pos _).le
      (mul_nonneg hD (by norm_num))
  have t3 : (w : ℝ) * 2 * Real.exp (-(L ^ 2) / 2) ≤ L ^ m * 2 * Real.exp (-(L ^ 2) / 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hw (by norm_num)) he2 (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg hL.le m) (by norm_num))
  have herr : (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 4) + (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 2)
      + (w : ℝ) * 2 * Real.exp (-(L ^ 2) / 2)
      ≤ Dn * 2 * Real.exp (-(L ^ 2) / 4) + Dn * 2 * Real.exp (-(L ^ 2) / 4)
        + L ^ m * 2 * Real.exp (-(L ^ 2) / 4) := by
    linarith
  have hA : 4 * (8 : ℝ) ^ r * (Dn * L ^ (3 * r) * Real.exp (-(L ^ 2) / 4)) ≤ cc / 4 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * 8 ^ r)
    have e : 4 * (8 : ℝ) ^ r * (cc / (16 * 8 ^ r)) = cc / 4 := by
      field_simp
      ring
    exact this.trans_eq e
  have hB : 2 * (8 : ℝ) ^ r * (L ^ (m + 3 * r) * Real.exp (-(L ^ 2) / 4)) ≤ cc / 4 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * 8 ^ r)
    have e : 2 * (8 : ℝ) ^ r * (cc / (8 * 8 ^ r)) = cc / 4 := by
      field_simp
      ring
    exact this.trans_eq e
  have hmain : ((N : ℝ) * 2 * Real.exp (-(L ^ 2) / 4) + (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 2)
      + (w : ℝ) * 2 * Real.exp (-(L ^ 2) / 2)) * ((8 : ℝ) ^ r * L ^ (3 * r)) ≤ cc / 2 := by
    calc _ ≤ (Dn * 2 * Real.exp (-(L ^ 2) / 4) + Dn * 2 * Real.exp (-(L ^ 2) / 4)
          + L ^ m * 2 * Real.exp (-(L ^ 2) / 4)) * ((8 : ℝ) ^ r * L ^ (3 * r)) :=
          mul_le_mul_of_nonneg_right herr hK.le
      _ = 4 * (8 : ℝ) ^ r * (Dn * L ^ (3 * r) * Real.exp (-(L ^ 2) / 4))
          + 2 * (8 : ℝ) ^ r * (L ^ (m + 3 * r) * Real.exp (-(L ^ 2) / 4)) := by
          ring
      _ ≤ cc / 4 + cc / 4 := add_le_add hA hB
      _ = cc / 2 := by ring
  unfold pGood
  rw [hQ]
  have hfin : (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 4) + (N : ℝ) * 2 * Real.exp (-(L ^ 2) / 2)
      + (w : ℝ) * 2 * Real.exp (-(L ^ 2) / 2) ≤ cc * ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ / 2 := by
    calc _ = _ * ((8 : ℝ) ^ r * L ^ (3 * r)) * ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ :=
          (mul_inv_cancel_right₀ hK.ne' _).symm
      _ ≤ cc / 2 * ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ :=
          mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr hK.le)
      _ = cc * ((8 : ℝ) ^ r * L ^ (3 * r))⁻¹ / 2 := by ring
  linarith

/-- The irregular-set term of `stability_quant` is `O(D^(-Kx))` with an explicit constant. -/
private lemma irr_bound_D {D : ℝ} (hD : 1 ≤ D) (hL : 4 ≤ Real.log D) (a Kx g Cf : ℝ)
    (hCf : 0 ≤ Cf) (r m : ℕ) (N NE w : ℕ)
    (hN : (N : ℝ) ≤ D ^ a) (hNE : (NE : ℝ) ≤ D ^ a) (hwL : (w : ℝ) ≤ Real.log D ^ m)
    (hG : D ^ (a + -(g / 2) * r + Kx) * Real.log D ^ (m * r + 4 * r) ≤ 1)
    (hE1 : D ^ (a + Kx) * Real.exp (-(Real.log D ^ 2) / 4) ≤ 1)
    (hF : D ^ (|a| * r + Kx) * Real.log D ^ (3 * r) * Real.exp (-(Real.log D ^ 2) / (3 * r)) ≤ 1)
    (hL2h : Real.log D ^ 2 * D ^ (-(g / 2)) ≤ 1) :
    irrBound Cf (Real.log D) (D ^ (-(g / 2))) r N NE w ≤
      (3 + Cf + 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8)) * D ^ (-Kx) := by
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < Real.log D := by linarith
  have hL1 : 1 ≤ Real.log D := by linarith
  -- term 1: the gradient and score tails of the gates
  have e1 : Real.exp (-(Real.log D - 1) ^ 2 / 2) ≤ Real.exp (-(Real.log D ^ 2) / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0.le (by linarith : (0 : ℝ) ≤ Real.log D - 4)])
  have T1 : (N : ℝ) * (Real.exp (-(Real.log D - 1) ^ 2 / 2) + 2 * Real.exp (-(Real.log D ^ 2) / 4))
      ≤ 3 * D ^ (-Kx) := by
    have hB := rpow_absorb hD0 a Kx _ (Real.exp_pos _).le hE1
    have h2 : Real.exp (-(Real.log D - 1) ^ 2 / 2) + 2 * Real.exp (-(Real.log D ^ 2) / 4)
        ≤ 3 * Real.exp (-(Real.log D ^ 2) / 4) := by linarith
    calc (N : ℝ) * (Real.exp (-(Real.log D - 1) ^ 2 / 2) + 2 * Real.exp (-(Real.log D ^ 2) / 4))
        ≤ D ^ a * (3 * Real.exp (-(Real.log D ^ 2) / 4)) :=
          mul_le_mul hN h2 (by positivity) (Real.rpow_nonneg hD0.le a)
      _ = 3 * (D ^ a * Real.exp (-(Real.log D ^ 2) / 4)) := by ring
      _ ≤ 3 * D ^ (-Kx) := by linarith
  -- term 2: the width-and-clause term
  have T2 : (NE : ℝ) * (w : ℝ) ^ r * Cf * (D ^ (-(g / 2)) / (Real.log D)⁻¹ ^ 4) ^ r
      ≤ Cf * D ^ (-Kx) := by
    have hdiv : D ^ (-(g / 2)) / (Real.log D)⁻¹ ^ 4 = D ^ (-(g / 2)) * Real.log D ^ 4 := by
      rw [inv_pow, div_inv_eq_mul]
    rw [hdiv]
    have hw' : (w : ℝ) ^ r ≤ (Real.log D ^ m) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg w) hwL r
    have hprod : D ^ a * (Real.log D ^ m) ^ r * (D ^ (-(g / 2)) * Real.log D ^ 4) ^ r
        = D ^ (a + -(g / 2) * r) * Real.log D ^ (m * r + 4 * r) := by
      rw [mul_pow, rpow_pow_nat' D _ hD0.le, ← pow_mul, ← pow_mul, pow_add,
        Real.rpow_add hD0]
      ring
    calc (NE : ℝ) * (w : ℝ) ^ r * Cf * (D ^ (-(g / 2)) * Real.log D ^ 4) ^ r
        ≤ D ^ a * (Real.log D ^ m) ^ r * Cf * (D ^ (-(g / 2)) * Real.log D ^ 4) ^ r := by
          gcongr
      _ = Cf * (D ^ a * (Real.log D ^ m) ^ r * (D ^ (-(g / 2)) * Real.log D ^ 4) ^ r) := by ring
      _ = Cf * (D ^ (a + -(g / 2) * r) * Real.log D ^ (m * r + 4 * r)) := by rw [hprod]
      _ ≤ Cf * D ^ (-Kx) :=
          mul_le_mul_of_nonneg_left
            (rpow_absorb hD0 (a + -(g / 2) * r) Kx (Real.log D ^ (m * r + 4 * r))
              (pow_nonneg hL0.le _) hG) hCf
  -- term 3: the flatness term
  have T3 : ((N : ℝ) + 1) ^ r * ((r : ℝ) * Real.log D ^ 3 + 2) ^ r *
      Real.exp (Real.log D ^ 2 * D ^ (-(g / 2)) + 8 - Real.log D ^ 2 / (3 * (r : ℝ)))
      ≤ 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8) * D ^ (-Kx) := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * D ^ |a| := by
      have h1 : D ^ a ≤ D ^ |a| := Real.rpow_le_rpow_of_exponent_le hD (le_abs_self a)
      have h2 : (1 : ℝ) ≤ D ^ |a| := Real.one_le_rpow hD (abs_nonneg a)
      linarith
    have hA : ((N : ℝ) + 1) ^ r ≤ (2 * D ^ |a|) ^ r :=
      pow_le_pow_left₀ (by positivity) hN1 r
    have hA' : (2 * D ^ |a|) ^ r = 2 ^ r * D ^ (|a| * r) := by
      rw [mul_pow, rpow_pow_nat' D _ hD0.le]
    have hL3 : 1 ≤ Real.log D ^ 3 := by nlinarith
    have hB : ((r : ℝ) * Real.log D ^ 3 + 2) ^ r ≤ (((r : ℝ) + 2) * Real.log D ^ 3) ^ r :=
      pow_le_pow_left₀
        (add_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hL0.le 3)) (by norm_num))
        (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) r
    have hC : (((r : ℝ) + 2) * Real.log D ^ 3) ^ r = ((r : ℝ) + 2) ^ r * Real.log D ^ (3 * r) := by
      rw [mul_pow, ← pow_mul]
    have hE : Real.exp (Real.log D ^ 2 * D ^ (-(g / 2)) + 8 - Real.log D ^ 2 / (3 * (r : ℝ)))
        ≤ Real.exp 1 * Real.exp 8 * Real.exp (-(Real.log D ^ 2) / (3 * (r : ℝ))) := by
      have e : Real.log D ^ 2 * D ^ (-(g / 2)) + 8 - Real.log D ^ 2 / (3 * (r : ℝ))
          = (Real.log D ^ 2 * D ^ (-(g / 2))) + 8 + (-(Real.log D ^ 2) / (3 * (r : ℝ))) := by
        ring
      rw [e, Real.exp_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL2h) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have hX0 : 0 ≤ Real.log D ^ (3 * r) * Real.exp (-(Real.log D ^ 2) / (3 * (r : ℝ))) :=
      mul_nonneg (pow_nonneg hL0.le _) (Real.exp_pos _).le
    have hF' : D ^ (|a| * r + Kx) * (Real.log D ^ (3 * r) *
        Real.exp (-(Real.log D ^ 2) / (3 * (r : ℝ)))) ≤ 1 := by
      rw [← mul_assoc]
      exact hF
    have hAbs := rpow_absorb hD0 (|a| * r) Kx _ hX0 hF'
    have hAB := mul_le_mul hA hB
      (pow_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hL0.le 3))
        (by norm_num)) r)
      (pow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD0.le _)) r)
    have hABE := mul_le_mul hAB hE (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hD0.le _)) r)
        (pow_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0.le 3)) r))
    calc _ ≤ (2 * D ^ |a|) ^ r * (((r : ℝ) + 2) * Real.log D ^ 3) ^ r *
          (Real.exp 1 * Real.exp 8 * Real.exp (-(Real.log D ^ 2) / (3 * (r : ℝ)))) := hABE
      _ = 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8) *
          (D ^ (|a| * r) * (Real.log D ^ (3 * r) *
            Real.exp (-(Real.log D ^ 2) / (3 * (r : ℝ))))) := by
          rw [hA', hC]
          ring
      _ ≤ 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8) * D ^ (-Kx) :=
          mul_le_mul_of_nonneg_left hAbs (by positivity)
  have hsum : (3 + Cf + 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8)) * D ^ (-Kx) =
      3 * D ^ (-Kx) + Cf * D ^ (-Kx) + 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8) * D ^ (-Kx) := by
    ring
  unfold irrBound
  rw [hsum]
  linarith [T1, T2, T3]

theorem stability (a c Kx g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ ε : ℝ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∃ C D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) [Fintype ι] (bank : ι → Gate d) (E A : PosEvent ι),
        (Fintype.card ι : ℝ) ≤ D ^ a →
        (E.clauses.card : ℝ) ≤ D ^ a → (∀ cl ∈ E.clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        ∀ hv : ℝ, D ^ (-g / 2) ≤ hv →
          γ d (E.set bank (D ^ (-g)) \ A.set bank hv) ≤
            ENNReal.ofReal (1 + ε D) * γ d (E.set bank 0 \ A.set bank 0) +
              ENNReal.ofReal (C * D ^ (-Kx)) := by
  -- a fixed integer `r` with `r > 2(a + Kx + 2)/g`
  obtain ⟨r, hr1, hrg⟩ : ∃ r : ℕ, 1 ≤ r ∧ 2 * (a + Kx + 2) < g * r := by
    refine ⟨⌈2 * (a + Kx + 2) / g⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (2 * (a + Kx + 2) / g)
    have h2 : 2 * (a + Kx + 2) / g < (((⌈2 * (a + Kx + 2) / g⌉₊ + 1 : ℕ)) : ℝ) := by
      push_cast
      linarith
    rw [div_lt_iff₀ hg] at h2
    linarith [mul_comm g (((⌈2 * (a + Kx + 2) / g⌉₊ + 1 : ℕ)) : ℝ)]
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c ≤ m := ⟨⌈c⌉₊, Nat.le_ceil c⟩
  obtain ⟨cc, Cf, hcc, hCf, H⟩ := stability_quant r hr1
  refine ⟨fun D => 512 * 8 ^ r / cc * (Real.log D ^ (3 * r + 4) * D ^ (-(g / 2))), ?_, ?_⟩
  · have h := (log_pow_mul_rpow_neg_tendsto (3 * r + 4) (half_pos hg)).const_mul
      (512 * 8 ^ r / cc)
    rw [mul_zero] at h
    exact h
  · -- eventual conditions on `D`
    have hA : ∀ᶠ D : ℝ in Filter.atTop, Real.exp 4 ≤ D := Filter.eventually_ge_atTop _
    have hB : ∀ᶠ D : ℝ in Filter.atTop, D ^ (-(g / 2)) * Real.log D ^ 4 ≤ 1 / 256 :=
      ev_rpow_log_le _ (neg_neg_of_pos (half_pos hg)) 4 (by norm_num)
    have hC : ∀ᶠ D : ℝ in Filter.atTop,
        D ^ a * Real.log D ^ (3 * r) * Real.exp (-(Real.log D ^ 2) / 4) ≤ cc / (16 * 8 ^ r) :=
      (ev_gauss_le (κ := 1 / 4) (by norm_num) (fun D => -(Real.log D ^ 2) / 4)
        (fun D => by
          show -(Real.log D ^ 2) / 4 = -(1 / 4 * Real.log D ^ 2)
          ring) a (3 * r) (div_pos hcc (by positivity)))
    have hD2 : ∀ᶠ D : ℝ in Filter.atTop,
        Real.log D ^ (m + 3 * r) * Real.exp (-(Real.log D ^ 2) / 4) ≤ cc / (8 * 8 ^ r) :=
      (ev_gauss_le (κ := 1 / 4) (by norm_num) (fun D => -(Real.log D ^ 2) / 4)
        (fun D => by
          show -(Real.log D ^ 2) / 4 = -(1 / 4 * Real.log D ^ 2)
          ring) 0 (m + 3 * r) (η := cc / (8 * 8 ^ r)) (div_pos hcc (by positivity))).mono
        fun D hD => by
        rw [Real.rpow_zero, one_mul] at hD
        exact hD
    have hE : ∀ᶠ D : ℝ in Filter.atTop,
        D ^ (a + Kx) * Real.exp (-(Real.log D ^ 2) / 4) ≤ 1 :=
      (ev_gauss_le (κ := 1 / 4) (by norm_num) (fun D => -(Real.log D ^ 2) / 4)
        (fun D => by
          show -(Real.log D ^ 2) / 4 = -(1 / 4 * Real.log D ^ 2)
          ring) (a + Kx) 0 one_pos).mono fun D hD => by
        rw [pow_zero, mul_one] at hD
        exact hD
    have hF : ∀ᶠ D : ℝ in Filter.atTop,
        D ^ (|a| * r + Kx) * Real.log D ^ (3 * r) * Real.exp (-(Real.log D ^ 2) / (3 * r)) ≤ 1 :=
      (ev_gauss_le (κ := 1 / (3 * r)) (div_pos one_pos (by linarith))
        (fun D => -(Real.log D ^ 2) / (3 * r))
        (fun D => by
          show -(Real.log D ^ 2) / (3 * r) = -(1 / (3 * r) * Real.log D ^ 2)
          ring) (|a| * r + Kx) (3 * r) one_pos)
    have hG : ∀ᶠ D : ℝ in Filter.atTop,
        D ^ (a + -(g / 2) * r + Kx) * Real.log D ^ (m * r + 4 * r) ≤ 1 :=
      ev_rpow_log_le _ (by linarith) _ one_pos
    obtain ⟨D₀, hD₀⟩ :=
      Filter.eventually_atTop.mp (hA.and (hB.and (hC.and (hD2.and (hE.and (hF.and hG))))))
    refine ⟨3 + Cf + 2 ^ r * (r + 2) ^ r * (Real.exp 1 * Real.exp 8), D₀, ?_⟩
    intro D hD d ι _ bank E A hNcard hNcl hwd hv hvD
    obtain ⟨hA', hB', hC', hD2', hE', hF', hG'⟩ := hD₀ D hD
    have hD1 : 1 ≤ D := le_trans (Real.one_le_exp (by norm_num)) hA'
    have hD0 : 0 < D := by linarith
    have hL4 : 4 ≤ Real.log D := (Real.le_log_iff_exp_le hD0).mpr hA'
    have hL0 : 0 < Real.log D := by linarith
    have hL1 : 1 ≤ Real.log D := by linarith
    have hh0 : 0 < D ^ (-(g / 2)) := Real.rpow_pos_of_pos hD0 _
    have hh1 : D ^ (-(g / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith [half_pos hg])
    have hL2h : Real.log D ^ 2 * D ^ (-(g / 2)) ≤ 1 := by
      have h4 : Real.log D ^ 2 ≤ Real.log D ^ 4 := by
        have hsq : 1 ≤ Real.log D ^ 2 := by nlinarith
        have e4 : Real.log D ^ 4 = Real.log D ^ 2 * Real.log D ^ 2 := by ring
        rw [e4]
        nlinarith
      have := mul_le_mul_of_nonneg_right h4 hh0.le
      nlinarith
    have hδeq : D ^ (-g) = D ^ (-(g / 2)) * D ^ (-(g / 2)) := by
      rw [← Real.rpow_add hD0]
      congr 1
      ring
    have hδpos : 0 < D ^ (-g) := Real.rpow_pos_of_pos hD0 _
    have hδh : D ^ (-g) ≤ D ^ (-(g / 2)) := by
      rw [hδeq]
      nlinarith
    have hs256 : 256 * Real.log D ^ 4 * D ^ (-g) ≤ D ^ (-(g / 2)) := by
      rw [hδeq]
      nlinarith [mul_le_mul_of_nonneg_right hB' hh0.le]
    have hsmall : 8 * Real.log D ^ 2 * D ^ (-g) < D ^ (-(g / 2)) / (16 * Real.log D ^ 2) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num) (pow_pos hL0 2))]
      nlinarith [mul_pos (pow_pos hL0 4) hδpos]
    have hh_le : D ^ (-(g / 2)) ≤ (Real.log D)⁻¹ ^ 2 := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hL0 2)]
      linarith [mul_comm (D ^ (-(g / 2))) (Real.log D ^ 2)]
    obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = ⌊Real.log D ^ c⌋₊ := ⟨_, rfl⟩
    have hwle : (w : ℝ) ≤ Real.log D ^ c := by
      rw [hwdef]
      exact Nat.floor_le (Real.rpow_nonneg hL0.le c)
    have hwL : (w : ℝ) ≤ Real.log D ^ m := by
      calc (w : ℝ) ≤ Real.log D ^ c := hwle
        _ ≤ Real.log D ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hm
        _ = Real.log D ^ m := Real.rpow_natCast _ _
    have hwcl : ∀ cl ∈ E.clauses, cl.card ≤ w := fun cl hcl => by
      rw [hwdef]
      exact Nat.le_floor (hwd cl hcl)
    have hlow := pGood_ge hcc hL0 hNcard hwL (Real.rpow_nonneg hD0.le a) hC' hD2'
    have hP0 : 0 < cc * ((8 * Real.log D ^ 3)⁻¹) ^ r / 2 :=
      div_pos (mul_pos hcc (pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hL0 3))) r))
        two_pos
    have hpos := lt_of_lt_of_le hP0 hlow
    have hmain := H d ι bank E A w hL4 hδpos hδh hh_le hsmall hwcl hpos
    have hvD' : D ^ (-(g / 2)) ≤ hv := by
      rw [neg_div] at hvD
      exact hvD
    have hsub : E.set bank (D ^ (-g)) \ A.set bank hv ⊆
        E.set bank (D ^ (-g)) \ A.set bank (D ^ (-(g / 2))) :=
      fun x hx => ⟨hx.1, fun hh => hx.2 (set_mono_thr A bank hvD' hh)⟩
    have hY := eps_bound cc (Real.log D) (D ^ (-(g / 2))) (D ^ (-g))
      (pGood cc (Real.log D) r (Fintype.card ι) w) r hcc hL0 hh0 hδeq hs256 hlow
    have hirr := irr_bound_D hD1 hL4 a Kx g Cf hCf r m (Fintype.card ι) E.clauses.card w
      hNcard hNcl hwL hG' hE' hF' hL2h
    dsimp only
    refine (measure_mono hsub).trans (hmain.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith [hY])) zero_le
    · exact ENNReal.ofReal_le_ofReal hirr

end GwExponent
