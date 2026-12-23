-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrDeg
import GwExponent.Algebra.FrSpread
import GwExponent.Algebra.FrSplitSum
import GwExponent.Algebra.TreeEps

/-!
# Thm R, finite form: the split-rank bound for any `q` whose window response is close to the detector's
(package `FrThm`)

Source: MSR.md sect. 5, Thm R (responding form of BLOCKSYS Thm 9), single-piece case (`G_j` in one Schur closure,
`T_j = {1}`).

Statement. Labels with `∑ μ² ≤ h²`, frame `C0 h^{2ℓ}` (`ℓ ≥ 8`). A detector `f` (any cube function) with `σ² =
nullVar f > 0`, `(c, K)`-spread (`c, K > 0`), (L8) and (U) for `f`; `b ≥ 8`, `jhi ≥ 8`, `H ≥ 1` with
`h^g ≤ H √(g!)` (`g < kLeaf b`). A comparison function `q` (any cube function) with
* (i) closeness of the window response: `E_θ |∑_{j=8}^{jhi} (f_j - q_j)(μ_θ)| ≤ c σ / 16`;
* (ii) root constant: `N0 ≥ 1` and `‖q_j‖² ≤ N0² σ²` for `8 ≤ j ≤ jhi`.
Then for every admissible rule `δ`:
`1 < 4 K (7 jhi + kLeaf b) sr_δ(q) C0 / treeTau b jhi 1 H (ε / N0)`, `ε = treeEps c jhi = min(1, c/(8(jhi-7)))`.
With `q = f`, `N0 = 1` this is `sr_size_bound` (SrThm) except that the spread step uses `7/16` (`3/8` there).

Proof plan. `ε := treeEps c jhi`, `ε' := ε / N0` (`0 < ε' ≤ 1`: `div_pos`, `div_le_one_of_le₀` with
`ε ≤ 1 ≤ N0`). `obtain ⟨E, hEcard, hEoff⟩ := fr_degree μ hh hμ hC0 hF hb hj hH1 hH hε'0 hε'1 q hδ`.
* Off `E`, `j ∈ [8, jhi]`: `|q_j(μ_θ)| ≤ ε' √‖q_j‖² ≤ ε' · N0 σ = ε σ` (`Real.sqrt_le_sqrt (hnorm j hj)`,
  `Real.sqrt_mul_self`/`Real.sqrt_sq` for `√(N0² σ²) = N0 √σ²`, `div_mul_cancel₀`).
* Pointwise, for `θ ∉ E`: by `shift_split3` and the triangle inequality,
  `|ΔF(θ)| ≤ L(θ) + |W_f(θ)| + U(θ)` with `L = ∑_{[1,8)} |f_j|`, `U = ∑_{(jhi,|ι|]} |f_j|` (`Finset.abs_sum_le_sum_abs`),
  `W_f = ∑_{[8,jhi]} f_j`; `|W_f| ≤ |W_f - W_q| + ∑_{[8,jhi]} |q_j| ≤ D(θ) + (jhi - 7) ε σ ≤ D(θ) + c σ / 8`
  (`Finset.sum_sub_distrib` for `W_f - W_q = ∑ (f_j - q_j)`, `abs_sub_le`/`abs_add`, `treeEps_window`, card of
  `Icc 8 jhi` as in SrThm's `hcardIcc`). For `θ ∈ E` the left side is `0` and the right side is `≥ 0`. So
  `(if θ ∈ E then 0 else |ΔF(θ)|) ≤ L(θ) + U(θ) + D(θ) + c σ/8`.
* Average (`eθ` monotone, additive, constant: copy the three private helpers of SrThm): `≤ cσ/8 + cσ/8 + cσ/16 +
  cσ/8 = 7cσ/16`. `spread_mass_lower_7` gives `1 < 4K|E|/|Θ|`.
* Ending verbatim from `sr_size_bound` (`hΘ`, `hratio`, `h4`, `linarith`), with `treeTau b jhi 1 H ε'`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- `eθ` is monotone in its argument (local copy of the `SrThm` helper). -/
private lemma frThm_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

omit [DecidableEq Θ] in
/-- The average of a nonnegative constant is at most that constant (local copy of the `SrThm` helper). -/
private lemma frThm_eθ_const_le {k : ℝ} (hk : 0 ≤ k) : eθ (fun _ : Θ => k) ≤ k := by
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Θ : ℝ) = 0
  · rw [h, div_zero]; exact hk
  · rw [mul_div_cancel_left₀ _ h]

omit [DecidableEq Θ] in
/-- `eθ` of a sum of three functions and a constant splits into the four averages. -/
private lemma frThm_eθ_four (φ ψ χ : Θ → ℝ) (k : ℝ) :
    eθ (fun θ => φ θ + ψ θ + χ θ + k) = eθ φ + eθ ψ + eθ χ + eθ (fun _ : Θ => k) := by
  simp only [eθ, Finset.sum_add_distrib, add_div, Finset.sum_const]

/-- Under the window bound for `q`, its window sum is at most `c σ / 8` off the exceptional set. -/
private lemma frThm_window_q {c : ℝ} {σ N0 ε' : ℝ} {jhi : ℕ} (hε : ((jhi : ℝ) - 7) * (ε' * N0) ≤ c / 8)
    (hσ0 : 0 ≤ σ) (hcard : ((Icc 8 jhi).card : ℝ) = (jhi : ℝ) - 7)
    {a : ℕ → ℝ} (ha : ∀ j ∈ Icc 8 jhi, |a j| ≤ ε' * (N0 * σ)) :
    |∑ j ∈ Icc 8 jhi, a j| ≤ c * σ / 8 := by
  calc |∑ j ∈ Icc 8 jhi, a j| ≤ ∑ j ∈ Icc 8 jhi, |a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Icc 8 jhi, ε' * (N0 * σ) := Finset.sum_le_sum ha
    _ = ((jhi : ℝ) - 7) * (ε' * N0) * σ := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ (c / 8) * σ := mul_le_mul_of_nonneg_right hε hσ0
    _ = c * σ / 8 := by ring

theorem fr_size_bound (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {c K H : ℝ} (hc : 0 < c) (hK : 0 < K) (f q : (ι → Bool) → ℝ)
    (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi)
    (hH1 : 1 ≤ H) (hH : ∀ g, g < kLeaf b → h ^ g ≤ H * Real.sqrt (g.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hclose : eθ (fun θ => |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))|) ≤
      c * Real.sqrt (nullVar f) / 16)
    {N0 : ℝ} (hN0 : 1 ≤ N0) (hnorm : ∀ j ∈ Icc 8 jhi, degNormSq q j ≤ N0 ^ 2 * nullVar f)
    {δ : Finset ι → SrDatum ι} (hδ : IsSrRule b jhi δ) :
    1 < 4 * K * ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT q) * C0 /
      treeTau b jhi 1 H (treeEps c jhi / N0)) := by
  -- the threshold `ε' = ε / N0` of the degree step, and the window and root facts
  have hε0 : 0 < treeEps c jhi := treeEps_pos hc hj
  have hε1 : treeEps c jhi ≤ 1 := treeEps_le_one c jhi
  have hWin : ((jhi : ℝ) - 7) * treeEps c jhi ≤ c / 8 := treeEps_window hc hj
  have hN0p : 0 < N0 := lt_of_lt_of_le one_pos hN0
  have hεN0 : 0 < treeEps c jhi / N0 := div_pos hε0 hN0p
  have hεN0' : treeEps c jhi / N0 ≤ 1 := div_le_one_of_le₀ (hε1.trans hN0) hN0p.le
  have hεmul : treeEps c jhi / N0 * N0 = treeEps c jhi := div_mul_cancel₀ _ hN0p.ne'
  have hσ0 : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  have hcardIcc : ((Icc 8 jhi).card : ℝ) = (jhi : ℝ) - 7 := by
    rw [Nat.card_Icc]
    have hle : 8 ≤ jhi + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  -- the degree step for `q`: off `E`, `|q_j(μ_θ)| ≤ ε' N0 σ = ε σ` on the window
  obtain ⟨E, hEcard, hEoff⟩ := fr_degree μ hh hμ hC0 hF hb hj hH1 hH hεN0 hεN0' q hδ
  have hEcard' : (E.card : ℝ) ≤ (Fintype.card Θ : ℝ) *
      ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT q) * C0 / treeTau b jhi 1 H (treeEps c jhi / N0)) := by
    have := hEcard
    rw [one_pow, mul_one] at this
    exact this
  have hqpt : ∀ θ ∉ E, ∀ j ∈ Icc 8 jhi,
      |degPart q j (μ θ)| ≤ treeEps c jhi / N0 * (N0 * Real.sqrt (nullVar f)) := by
    intro θ hθ j hj'
    have h1 := hEoff θ hθ j hj'
    have h2 : Real.sqrt (degNormSq q j) ≤ N0 * Real.sqrt (nullVar f) := by
      calc Real.sqrt (degNormSq q j) ≤ Real.sqrt (N0 ^ 2 * nullVar f) := Real.sqrt_le_sqrt (hnorm j hj')
        _ = N0 * Real.sqrt (nullVar f) := by rw [Real.sqrt_mul (sq_nonneg N0), Real.sqrt_sq hN0p.le]
    have h3 := mul_le_mul_of_nonneg_left h2 hεN0.le
    linarith
  -- the window sum of `q` is at most `c σ / 8` off `E`
  have hWq : ∀ θ ∉ E, |∑ j ∈ Icc 8 jhi, degPart q j (μ θ)| ≤ c * Real.sqrt (nullVar f) / 8 :=
    fun θ hθ => frThm_window_q (ε' := treeEps c jhi / N0) (N0 := N0)
      (by rw [hεmul]; exact hWin) hσ0 hcardIcc (fun j hj' => hqpt θ hθ j hj')
  -- pointwise bound off `E`: `|ΔF| ≤ low + high + |window difference| + c σ / 8`
  have hpt : ∀ θ, (if θ ∈ E then (0 : ℝ) else |shift μ f θ|) ≤
      (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) + (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
        |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))| + c * Real.sqrt (nullVar f) / 8 := by
    intro θ
    have hX : 0 ≤ ∑ j ∈ Ico 1 8, |degPart f j (μ θ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hZ : 0 ≤ ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hD : 0 ≤ |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))| := abs_nonneg _
    have hK : 0 ≤ c * Real.sqrt (nullVar f) / 8 := by
      have := mul_nonneg hc.le hσ0
      positivity
    split_ifs with hθ
    · linarith
    · have hA : |∑ j ∈ Ico 1 8, degPart f j (μ θ)| ≤ ∑ j ∈ Ico 1 8, |degPart f j (μ θ)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hC : |∑ j ∈ Ioc jhi (Fintype.card ι), degPart f j (μ θ)| ≤
          ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hsum : ∑ j ∈ Icc 8 jhi, degPart f j (μ θ) =
          ∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ)) + ∑ j ∈ Icc 8 jhi, degPart q j (μ θ) := by
        rw [Finset.sum_sub_distrib]; ring
      have hB : |∑ j ∈ Icc 8 jhi, degPart f j (μ θ)| ≤
          |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))| + |∑ j ∈ Icc 8 jhi, degPart q j (μ θ)| := by
        rw [hsum]; exact abs_add_le _ _
      have hS1 := abs_add_le (∑ j ∈ Ico 1 8, degPart f j (μ θ) + ∑ j ∈ Icc 8 jhi, degPart f j (μ θ))
        (∑ j ∈ Ioc jhi (Fintype.card ι), degPart f j (μ θ))
      have hS2 := abs_add_le (∑ j ∈ Ico 1 8, degPart f j (μ θ)) (∑ j ∈ Icc 8 jhi, degPart f j (μ θ))
      rw [shift_split3 μ f θ hj]
      linarith [hWq θ hθ]
  -- average over `θ`: `7 c σ / 16` in total
  have hoff : eθ (fun θ => if θ ∈ E then (0 : ℝ) else |shift μ f θ|) ≤ 7 * c * Real.sqrt (nullVar f) / 16 := by
    have e1 : eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
        |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))| + c * Real.sqrt (nullVar f) / 8)
        = eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
          eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
          eθ (fun θ => |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))|) +
          eθ (fun _ : Θ => c * Real.sqrt (nullVar f) / 8) :=
      frThm_eθ_four _ _ _ _
    have e2 : eθ (fun θ => if θ ∈ E then (0 : ℝ) else |shift μ f θ|) ≤ eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
        |∑ j ∈ Icc 8 jhi, (degPart f j (μ θ) - degPart q j (μ θ))| + c * Real.sqrt (nullVar f) / 8) :=
      frThm_eθ_mono hpt
    have e3 := frThm_eθ_const_le (Θ := Θ) (k := c * Real.sqrt (nullVar f) / 8) (by
      have := mul_nonneg hc.le hσ0
      positivity)
    linarith [hL8, hU, hclose]
  -- spread: the off-`E` mass forces `4 K |E| / |Θ| > 1`
  have hspread := spread_mass_lower_7 μ f hc hK hσ hsp E hoff
  have hΘ : (0 : ℝ) < Fintype.card Θ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · exfalso
      have h00 : (E.card : ℝ) / Fintype.card Θ = 0 := by
        rw [h0]; simp
      rw [h00] at hspread
      linarith
    · exact_mod_cast h0
  have hratio : (E.card : ℝ) / Fintype.card Θ ≤
      (7 * jhi + kLeaf b) * srDim δ b jhi (walshT q) * C0 / treeTau b jhi 1 H (treeEps c jhi / N0) := by
    rw [div_le_iff₀ hΘ]
    exact hEcard'.trans (le_of_eq (mul_comm _ _))
  have h4 : 4 * K * ((E.card : ℝ) / Fintype.card Θ) ≤
      4 * K * ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT q) * C0 / treeTau b jhi 1 H (treeEps c jhi / N0)) :=
    mul_le_mul_of_nonneg_left hratio (by linarith)
  linarith

end GwExponent.Algebra
