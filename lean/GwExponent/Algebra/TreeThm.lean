-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeDeg
import GwExponent.Algebra.TreeEps
import GwExponent.Algebra.SpineSpread
import GwExponent.Algebra.SpineMarkov
import GwExponent.Algebra.Walsh

/-!
# Thm B, finite form (package `TreeThm`)

Labels with `∑ μ² ≤ h²` and frame bound `C0 h^{2ℓ}` (`ℓ ≥ 8`; `C0` includes TREE's `1/N`). A circuit with `s` gates,
multilinear output (H1), `σ > 0`, `(c, K)`-spread (`c, K > 0`); `b ≥ 8`, `jhi ≥ 8`, `H ≥ 1` with `h^f ≤ H √(f!)` for
`f < k_L = 2b+16`; tails (L8) `E_θ ∑_{1≤j<8} |f_j(μ_θ)| ≤ cσ/8` and (U) `E_θ ∑_{j>jhi} |f_j(μ_θ)| ≤ cσ/8`; and
(S) for the circuit's gate spans with constant `N_s ≥ 1`. Then
`1 < 4 K (7 jhi + k_L) s N_s² C0 / τ`, `τ = treeTau b jhi N_s H ε`, `ε = treeEps c jhi`,
i.e. TREE's `s > N τ / (4 K C0 N_s² (7 jhi + k_L))` (strict, `N` absorbed in `C0`).

Proof plan (as `spine_size_bound`, SpineThm). `ε := treeEps c jhi` (`treeEps_pos`, `treeEps_le_one`); `tree_degree`
gives `E`. Off `E`: `shift_eq_sum_degPart`, split `Icc 1 |ι|` into `Ico 1 8 ∪ Icc 8 jhi ∪ Ioc jhi |ι|`; the window
sum is `≤ (jhi - 7) ε σ ≤ cσ/8` (`treeEps_window`). With (L8), (U): `eθ (1_{E^c} |shift|) ≤ 3cσ/8`;
`spread_mass_lower` gives `1 < 4 K |E|/|Θ|`; `|Θ| > 0` (else the gap is `0`); `div_le_iff₀` and the mass bound.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- `eθ` is monotone in its argument (local copy of the `SpineThm` helper). -/
private lemma trThm_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

omit [DecidableEq Θ] in
/-- `eθ` is additive (local copy of the `SpineThm` helper). -/
private lemma trThm_eθ_add (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

omit [DecidableEq Θ] in
/-- The average of a nonnegative constant is at most that constant (local copy). -/
private lemma trThm_eθ_const_le {k : ℝ} (hk : 0 ≤ k) : eθ (fun _ : Θ => k) ≤ k := by
  unfold eθ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card Θ : ℝ) = 0
  · rw [h, div_zero]; exact hk
  · rw [mul_div_cancel_left₀ _ h]

theorem tree_size_bound (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {c K Ns H : ℝ} (hc : 0 < c) (hK : 0 < K) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi)
    (hNs : 1 ≤ Ns) (hH1 : 1 ≤ H) (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hTS : TreeS C b jhi Ns) :
    1 < 4 * K * ((7 * jhi + kLeaf b) * C.size * Ns ^ 2 * C0 / treeTau b jhi Ns H (treeEps c jhi)) := by
  -- basic facts about the threshold `ε = treeEps c jhi` and the window
  have hjle : (8 : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hj
  have hσ0 : 0 ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  have hε0 : 0 < treeEps c jhi := treeEps_pos hc hj
  have hε1 : treeEps c jhi ≤ 1 := treeEps_le_one c jhi
  have hWin : ((jhi : ℝ) - 7) * treeEps c jhi ≤ c / 8 := treeEps_window hc hj
  -- per-degree bound off the exceptional set `E` from `tree_degree`
  obtain ⟨E, hEcard, hEoff⟩ := tree_degree μ hh hμ hC0 hF hb hj hNs hH1 hH hε0 hε1 C hC hTS
  -- the window `Icc 8 jhi` has `jhi - 7` degrees
  have hcardIcc : ((Icc 8 jhi).card : ℝ) = (jhi : ℝ) - 7 := by
    rw [Nat.card_Icc]
    have hle : 8 ≤ jhi + 1 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  -- pointwise bound off `E`: the window part is at most `c σ / 8`
  have hpt : ∀ θ, (if θ ∈ E then (0 : ℝ) else |shift μ (cubeFn C) θ|) ≤
      (∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) +
        c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    intro θ
    have hX : 0 ≤ ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hZ : 0 ≤ ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hKc : 0 ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
      have := mul_nonneg hc.le hσ0
      positivity
    split_ifs with hθ
    · linarith
    · -- the window `Icc 8 jhi` contributes at most `(jhi - 7) ε σ ≤ c σ / 8`
      have hWsum : ∑ j ∈ Icc 8 jhi, |degPart (cubeFn C) j (μ θ)| ≤
          c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
        calc ∑ j ∈ Icc 8 jhi, |degPart (cubeFn C) j (μ θ)|
            ≤ ∑ j ∈ Icc 8 jhi, treeEps c jhi * Real.sqrt (nullVar (cubeFn C)) :=
              Finset.sum_le_sum fun j hj' => hEoff θ hθ j hj'
          _ = ((jhi : ℝ) - 7) * treeEps c jhi * Real.sqrt (nullVar (cubeFn C)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcardIcc]
              ring
          _ ≤ (c / 8) * Real.sqrt (nullVar (cubeFn C)) :=
              mul_le_mul_of_nonneg_right hWin hσ0
          _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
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
      have hsplit : ∑ j ∈ (Ico 1 8 ∪ Icc 8 jhi) ∪ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| =
          (∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Icc 8 jhi, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) := by
        rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hle : ∑ j ∈ Icc 1 (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| ≤
          ∑ j ∈ (Ico 1 8 ∪ Icc 8 jhi) ∪ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun j _ _ => abs_nonneg _
      have habs := Finset.abs_sum_le_sum_abs (fun j => degPart (cubeFn C) j (μ θ)) (Icc 1 (Fintype.card ι))
      rw [shift_eq_sum_degPart]
      linarith
  -- `E_θ` of the off-`E` part is at most `3 c σ / 8`
  have hoff : eθ (fun θ => if θ ∈ E then (0 : ℝ) else |shift μ (cubeFn C) θ|)
      ≤ 3 * c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    have e1 : eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|) +
        (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) +
          c * Real.sqrt (nullVar (cubeFn C)) / 8)
        = eθ (fun θ => (∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|) +
            (∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|)) +
          eθ (fun _ : Θ => c * Real.sqrt (nullVar (cubeFn C)) / 8) :=
      trThm_eθ_add _ _
    have e2 := trThm_eθ_const_le (Θ := Θ) (k := c * Real.sqrt (nullVar (cubeFn C)) / 8) (by
      have := mul_nonneg hc.le hσ0
      positivity)
    have e3 := trThm_eθ_add (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (μ θ)|)
      (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|)
    have e4 := trThm_eθ_mono hpt
    rw [e1] at e4
    rw [e3] at e4
    linarith [hL8, hU]
  -- Markov-type step: the off-`E` mass forces `P(E) > 1 / (4K)`
  have hspread := spread_mass_lower μ (cubeFn C) hc hK hσ hsp E hoff
  have hΘ : (0 : ℝ) < Fintype.card Θ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · exfalso
      have h00 : (E.card : ℝ) / Fintype.card Θ = 0 := by
        rw [h0]; simp
      rw [h00] at hspread
      linarith
    · exact_mod_cast h0
  -- `|E| / |Θ| ≤ s N_s² C0 (7 jhi + k_L) / τ` from the degree-set bound
  have hratio : (E.card : ℝ) / Fintype.card Θ ≤
      (7 * jhi + kLeaf b) * C.size * Ns ^ 2 * C0 / treeTau b jhi Ns H (treeEps c jhi) := by
    rw [div_le_iff₀ hΘ]
    exact hEcard.trans (le_of_eq (mul_comm _ _))
  have h4 : 4 * K * ((E.card : ℝ) / Fintype.card Θ) ≤
      4 * K * ((7 * jhi + kLeaf b) * C.size * Ns ^ 2 * C0 / treeTau b jhi Ns H (treeEps c jhi)) :=
    mul_le_mul_of_nonneg_left hratio (by linarith)
  linarith

end GwExponent.Algebra
