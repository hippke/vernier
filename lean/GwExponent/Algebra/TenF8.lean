-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenF8Single
import GwExponent.Algebra.LevMarkov
import GwExponent.Algebra.LevLinear

/-!
# DETQ Lemma F8: frame estimate for a row space (package `TenF8`)

Let `v : Fin R → _` be null-orthonormal and null-centred with every `vᵢ` of degree `≤ k0`, and
`FrameBound μ (8k) (Kf k)`, `Kf k ≥ 0` for `1 ≤ k ≤ k0`. With `e(θ) = alphaSq μ v θ = ∑ᵢ u_{vᵢ}(θ)²`:
* `ten_f8`: `E_θ e(θ)⁸ ≤ f8Const R k0 Kf = R⁸ k0¹⁵ ∑_{k=1}^{k0} Kf k/(k!)⁸`;
* `ten_f8_mass`: for `s0 > 0`, the label mass of `{θ : s0 ≤ e(θ)}` is `≤ f8Const R k0 Kf / s0⁸` (Markov);
* `f8Const_mono`: `f8Const` is monotone in the dimension (`R ≤ d`).
(The notes state `C_0 d⁸ k_0¹⁶ H⁸ / N`; `k0¹⁵ ∑_k` is sharper by the sum, and equals it up to `∑ ≤ k0 · max`.)
Source: DETQ.md sect. 1, Lemma F8 and proof.

Proof plan.
* `ten_f8`: `e = ∑ᵢ uᵢ²`; power mean `(∑ᵢ uᵢ²)⁸ ≤ R⁷ ∑ᵢ uᵢ¹⁶` (`pow_sum_div_card_le_sum_pow` with `n = 7` on the
  nonnegative `uᵢ²`, `Finset.card_univ`, `Fintype.card_fin`; `(u²)⁸ = u¹⁶` by `pow_mul`; `R = 0`: both sides `0`).
  `eθ` is monotone and additive (`lev_eθ_mono`, `lev_eθ_sum`, `lev_eθ_smul`). Each `vᵢ` has `nullVar vᵢ = 1`
  (`lev_nullVar_of_centred` and orthonormality `nullIp (v i) (v i) = 1`, unfold `nullIp`, `sq`), so `ten_f8_single`
  gives `eθ (uᵢ¹⁶) ≤ k0¹⁵ ∑_k Kf k/(k!)⁸`. Sum over `R` indices: `R⁷ · R = R⁸`; unfold `f8Const`, `ring`.
* `ten_f8_mass`: `{s0 ≤ e} = {s0⁸ ≤ e⁸}` (`pow_le_pow_left₀` with `e ≥ 0` (`alphaSq` is a sum of squares) and
  `pow_le_pow_iff_left₀` for the converse, or just `Finset.monotone_filter_right` with the forward implication),
  then `lev_lmass_filter_le` (LevMarkov) with `X = e⁸ ≥ 0`, threshold `s0⁸ > 0`, and `ten_f8`
  (`div_le_div_of_nonneg_right`).
* `f8Const_mono`: `pow_le_pow_left₀` on `(R:ℝ)⁸ ≤ (d:ℝ)⁸` (`Nat.cast_le`), the factor `k0¹⁵ ∑ … ≥ 0`
  (`Finset.sum_nonneg`, `div_nonneg`, `hK0`), `mul_le_mul_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The sum `∑_{k=1}^{k0} Kf k / (k!)⁸` is nonnegative when all `Kf k ≥ 0` on `[1, k0]`. -/
private lemma f8_sum_nonneg {k0 : ℕ} {Kf : ℕ → ℝ} (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k) :
    0 ≤ ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 :=
  Finset.sum_nonneg fun k hk => div_nonneg (hK0 k hk) (by positivity)

theorem f8Const_mono {R d k0 : ℕ} {Kf : ℕ → ℝ} (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k) (hRd : R ≤ d) :
    f8Const R k0 Kf ≤ f8Const d k0 Kf := by
  unfold f8Const
  have hR8 : (R : ℝ) ^ 8 ≤ (d : ℝ) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hRd) 8
  have h15 : (R : ℝ) ^ 8 * (k0 : ℝ) ^ 15 ≤ (d : ℝ) ^ 8 * (k0 : ℝ) ^ 15 :=
    mul_le_mul_of_nonneg_right hR8 (pow_nonneg (Nat.cast_nonneg _) 15)
  exact mul_le_mul_of_nonneg_right h15 (f8_sum_nonneg hK0)

/-- Each centred orthonormal row has null variance `1`. -/
private lemma f8_nullVar_eq_one {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v)
    (hc : ∀ i, mlExt (v i) 0 = 0) (i : Fin R) : nullVar (v i) = 1 := by
  rw [lev_nullVar_of_centred (hc i)]
  have h := hv i i
  unfold nullIp at h
  simp only [ite_true] at h
  simpa [sq] using h

omit [Fintype Θ] [DecidableEq Θ] in
/-- Power mean for the squared response: `(∑_r u_r²)⁸ ≤ R⁷ ∑_r u_r¹⁶` pointwise in `θ`. -/
private lemma f8_pow_mean (μ : Θ → ι → ℝ) {R : ℕ} (v : Fin R → (ι → Bool) → ℝ) (θ : Θ) :
    alphaSq μ v θ ^ 8 ≤ (R : ℝ) ^ 7 * ∑ r, shift μ (v r) θ ^ 16 := by
  have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin R)))
    (f := fun r => shift μ (v r) θ ^ 2) (fun r _ => sq_nonneg _) 7
  have hsum : ∑ r : Fin R, (shift μ (v r) θ ^ 2) ^ (7 + 1) = ∑ r, shift μ (v r) θ ^ 16 :=
    Finset.sum_congr rfl fun r _ => by ring
  have hcard : ((univ : Finset (Fin R)).card : ℝ) = (R : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hsum, hcard] at h
  unfold alphaSq
  exact h

theorem ten_f8 (μ : Θ → ι → ℝ) {k0 : ℕ} {Kf : ℕ → ℝ}
    (hF : ∀ k ∈ Icc 1 k0, FrameBound μ (8 * k) (Kf k)) (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k)
    {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v) (hc : ∀ i, mlExt (v i) 0 = 0)
    (hdeg : ∀ i, DegLe k0 (v i)) :
    eθ (fun θ => alphaSq μ v θ ^ 8) ≤ f8Const R k0 Kf := by
  -- single response: E_θ u_{v_i}¹⁶ ≤ k0¹⁵ ∑_k Kf k/(k!)⁸, since nullVar (v i) = 1
  have hsingle : ∀ i, eθ (fun θ => shift μ (v i) θ ^ 16) ≤
      (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 := by
    intro i
    have h := ten_f8_single μ hF hK0 (hdeg i)
    rw [f8_nullVar_eq_one hv hc i] at h
    exact h.trans (le_of_eq (by ring))
  -- sum over the R rows: E_θ ∑_r u_r¹⁶ ≤ R · k0¹⁵ ∑_k Kf k/(k!)⁸
  have hsum : eθ (fun θ => ∑ r, shift μ (v r) θ ^ 16) ≤
      (R : ℝ) * ((k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8) := by
    rw [lev_eθ_sum]
    calc ∑ r, eθ (fun θ => shift μ (v r) θ ^ 16)
        ≤ ∑ _r : Fin R, (k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8 :=
          Finset.sum_le_sum fun r _ => hsingle r
      _ = (R : ℝ) * ((k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc eθ (fun θ => alphaSq μ v θ ^ 8)
      ≤ eθ (fun θ => (R : ℝ) ^ 7 * ∑ r, shift μ (v r) θ ^ 16) :=
        lev_eθ_mono fun θ => f8_pow_mean μ v θ
    _ = (R : ℝ) ^ 7 * eθ (fun θ => ∑ r, shift μ (v r) θ ^ 16) :=
        lev_eθ_smul ((R : ℝ) ^ 7) (fun θ => ∑ r, shift μ (v r) θ ^ 16)
    _ ≤ (R : ℝ) ^ 7 * ((R : ℝ) * ((k0 : ℝ) ^ 15 * ∑ k ∈ Icc 1 k0, Kf k / (k.factorial : ℝ) ^ 8)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = f8Const R k0 Kf := by unfold f8Const; ring

theorem ten_f8_mass (μ : Θ → ι → ℝ) {k0 : ℕ} {Kf : ℕ → ℝ}
    (hF : ∀ k ∈ Icc 1 k0, FrameBound μ (8 * k) (Kf k)) (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k)
    {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v) (hc : ∀ i, mlExt (v i) 0 = 0)
    (hdeg : ∀ i, DegLe k0 (v i)) {s0 : ℝ} (hs0 : 0 < s0) :
    lmass (univ.filter (fun θ => s0 ≤ alphaSq μ v θ)) ≤ f8Const R k0 Kf / s0 ^ 8 := by
  have hA : ∀ θ, 0 ≤ alphaSq μ v θ := fun θ => Finset.sum_nonneg fun r _ => sq_nonneg _
  have hX : ∀ θ, 0 ≤ alphaSq μ v θ ^ 8 := fun θ => pow_nonneg (hA θ) 8
  have hτ : (0 : ℝ) < s0 ^ 8 := pow_pos hs0 8
  have hfilt : univ.filter (fun θ => s0 ≤ alphaSq μ v θ)
      = univ.filter (fun θ => s0 ^ 8 ≤ alphaSq μ v θ ^ 8) := by
    refine Finset.filter_congr fun θ _ => ?_
    exact (pow_le_pow_iff_left₀ hs0.le (hA θ) (by norm_num)).symm
  rw [hfilt]
  calc lmass (univ.filter (fun θ => s0 ^ 8 ≤ alphaSq μ v θ ^ 8))
      ≤ eθ (fun θ => alphaSq μ v θ ^ 8) / s0 ^ 8 := lev_lmass_filter_le hX hτ
    _ ≤ f8Const R k0 Kf / s0 ^ 8 :=
        div_le_div_of_nonneg_right (ten_f8 μ hF hK0 hv hc hdeg) hτ.le

end GwExponent.Algebra
