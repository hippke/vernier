-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrDeg
import GwExponent.Algebra.TreeEps
import GwExponent.Algebra.SpineSpread
import GwExponent.Algebra.SpineMarkov

/-!
# The detection bound in terms of the split rank, finite form (package `SrThm`)

Source: BLOCKSYS.md sect. 2, Thm 2 (conclusion) and sect. 8, Thm 9, special case `T_j = {1}`, `N_0 = 1`:
`sr_δ > N τ / (4 K C0 (7 jhi + k_L))` with `τ = treeTau b jhi 1 H ε`, for EVERY admissible rule `δ` (so in particular
for the minimising rule, `srRank`). For `b = 8`: `sr > N ε^{10} / (1024 K C0 H⁴ jhi² (7 jhi + 32))`.

Statement. Labels with `∑ μ² ≤ h²` and frame bound `C0 h^{2ℓ}` (`ℓ ≥ 8`); any cube function `f` with `σ > 0`,
`(c, K)`-spread (`c, K > 0`); `b ≥ 8`, `jhi ≥ 8`, `H ≥ 1` with `h^f ≤ H √(f!)` (`f < kLeaf b`); tails (L8), (U)
as in `tree_size_bound`; any admissible rule `δ`. Then `1 < 4 K ((7 jhi + kLeaf b) sr_δ C0 / τ)`.

Proof plan. Verbatim copy of `tree_size_bound` (TreeThm) with `cubeFn C` replaced by `f`, `C.size` by
`srDim δ b jhi (walshT f)`, `Ns` by `1`, and `tree_degree` by `sr_degree … f hδ`; the final mass bound needs
`(1 : ℝ) ^ 2 = 1` (`one_pow`, `mul_one`) to match the stated form. The three private `eθ` helpers of TreeThm must be
copied (they are private there).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- `eθ` is monotone in its argument (local copy of the `TreeThm` helper). -/
private lemma srThm_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

omit [DecidableEq Θ] in
/-- `eθ` is additive (local copy of the `TreeThm` helper). -/
private lemma srThm_eθ_add (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

omit [DecidableEq Θ] in
/-- The average of a nonnegative constant is at most that constant (local copy of the `TreeThm` helper). -/
private lemma srThm_eθ_const_le {k : ℝ} (hk : 0 ≤ k) : eθ (fun _ : Θ => k) ≤ k := by
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Θ : ℝ) = 0
  · rw [h, div_zero]; exact hk
  · rw [mul_div_cancel_left₀ _ h]

theorem sr_size_bound (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {c K H : ℝ} (hc : 0 < c) (hK : 0 < K) (f : (ι → Bool) → ℝ)
    (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi)
    (hH1 : 1 ≤ H) (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    {δ : Finset ι → SrDatum ι} (hδ : IsSrRule b jhi δ) :
    1 < 4 * K * ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT f) * C0 / treeTau b jhi 1 H (treeEps c jhi)) := by
  -- basic facts about the threshold `ε = treeEps c jhi` and the window
  have hjle : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have hσ0 : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  have hε0 : 0 < treeEps c jhi := treeEps_pos hc hj
  have hε1 : treeEps c jhi ≤ 1 := treeEps_le_one c jhi
  have hWin : ((jhi : ℝ) - 7) * treeEps c jhi ≤ c / 8 := treeEps_window hc hj
  -- per-degree bound off the exceptional set `E` from `sr_degree`
  obtain ⟨E, hEcard, hEoff⟩ := sr_degree μ hh hμ hC0 hF hb hj hH1 hH hε0 hε1 f hδ
  -- the `(1 : ℝ) ^ 2` factor of `sr_degree` is `1`
  have hEcard' : (E.card : ℝ) ≤ (Fintype.card Θ : ℝ) *
      ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT f) * C0 / treeTau b jhi 1 H (treeEps c jhi)) := by
    have := hEcard
    rw [one_pow, mul_one] at this
    exact this
  -- the window `Icc 8 jhi` has `jhi - 7` degrees
  have hcardIcc : ((Icc 8 jhi).card : ℝ) = (jhi : ℝ) - 7 := by
    rw [Nat.card_Icc]
    have hle : 8 ≤ jhi + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  -- pointwise bound off `E`: the window part is at most `c σ / 8`
  have hpt : ∀ θ, (if θ ∈ E then (0 : ℝ) else |shift μ f θ|) ≤
      (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
        c * Real.sqrt (nullVar f) / 8 := by
    intro θ
    have hX : 0 ≤ ∑ j ∈ Ico 1 8, |degPart f j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hZ : 0 ≤ ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hKc : 0 ≤ c * Real.sqrt (nullVar f) / 8 := by
      have := mul_nonneg hc.le hσ0
      positivity
    split_ifs with hθ
    · linarith
    · -- the window `Icc 8 jhi` contributes at most `(jhi - 7) ε σ ≤ c σ / 8`
      have hWsum : ∑ j ∈ Icc 8 jhi, |degPart f j (μ θ)| ≤
          c * Real.sqrt (nullVar f) / 8 := by
        calc ∑ j ∈ Icc 8 jhi, |degPart f j (μ θ)|
            ≤ ∑ j ∈ Icc 8 jhi, treeEps c jhi * Real.sqrt (nullVar f) :=
              Finset.sum_le_sum fun j hj' => hEoff θ hθ j hj'
          _ = ((jhi : ℝ) - 7) * treeEps c jhi * Real.sqrt (nullVar f) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]
              ring
          _ ≤ (c / 8) * Real.sqrt (nullVar f) :=
              mul_le_mul_of_nonneg_right hWin hσ0
          _ = c * Real.sqrt (nullVar f) / 8 := by ring
      -- cover `Icc 1 |ι|` by the three ranges
      have hcov : Icc 1 (Fintype.card ι) ⊆ (Ico 1 8 ∪ Icc 8 jhi) ∪ Ioc jhi (Fintype.card ι) := by
        intro j hj'
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hj' ⊢
        omega
      have hdisj1 : Disjoint (Ico 1 8) (Icc 8 jhi) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
        omega
      have hdisj2 : Disjoint (Ico 1 8 ∪ Icc 8 jhi) (Ioc jhi (Fintype.card ι)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      have hsplit : ∑ j ∈ (Ico 1 8 ∪ Icc 8 jhi) ∪ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| =
          (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
            (∑ j ∈ Icc 8 jhi, |degPart f j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hle : ∑ j ∈ Icc 1 (Fintype.card ι), |degPart f j (μ θ)| ≤
          ∑ j ∈ (Ico 1 8 ∪ Icc 8 jhi) ∪ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun j _ _ => abs_nonneg _
      have habs := Finset.abs_sum_le_sum_abs (fun j => degPart f j (μ θ)) (Icc 1 (Fintype.card ι))
      rw [shift_eq_sum_degPart]
      linarith
  -- `E_θ` of the off-`E` part is at most `3 c σ / 8`
  have hoff : eθ (fun θ => if θ ∈ E then (0 : ℝ) else |shift μ f θ|)
      ≤ 3 * c * Real.sqrt (nullVar f) / 8 := by
    have e1 : eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) +
          c * Real.sqrt (nullVar f) / 8)
        = eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart f j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|)) +
          eθ (fun _ : Θ => c * Real.sqrt (nullVar f) / 8) :=
      srThm_eθ_add _ _
    have e2 := srThm_eθ_const_le (Θ := Θ) (k := c * Real.sqrt (nullVar f) / 8) (by
      have := mul_nonneg hc.le hσ0
      positivity)
    have e3 := srThm_eθ_add (fun θ => ∑ j ∈ Ico 1 8, |degPart f j (μ θ)|)
      (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|)
    have e4 := srThm_eθ_mono hpt
    rw [e1] at e4
    rw [e3] at e4
    linarith [hL8, hU]
  -- Markov-type step: the off-`E` mass forces `P(E) > 1 / (4K)`
  have hspread := spread_mass_lower μ f hc hK hσ hsp E hoff
  have hΘ : (0 : ℝ) < Fintype.card Θ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · exfalso
      have h00 : (E.card : ℝ) / Fintype.card Θ = 0 := by
        rw [h0]; simp
      rw [h00] at hspread
      linarith
    · exact_mod_cast h0
  -- `|E| / |Θ| ≤ srDim C0 (7 jhi + k_L) / τ` from the degree-set bound
  have hratio : (E.card : ℝ) / Fintype.card Θ ≤
      (7 * jhi + kLeaf b) * srDim δ b jhi (walshT f) * C0 / treeTau b jhi 1 H (treeEps c jhi) := by
    rw [div_le_iff₀ hΘ]
    exact hEcard'.trans (le_of_eq (mul_comm _ _))
  have h4 : 4 * K * ((E.card : ℝ) / Fintype.card Θ) ≤
      4 * K * ((7 * jhi + kLeaf b) * srDim δ b jhi (walshT f) * C0 / treeTau b jhi 1 H (treeEps c jhi)) :=
    mul_le_mul_of_nonneg_left hratio (by linarith)
  linarith

end GwExponent.Algebra
