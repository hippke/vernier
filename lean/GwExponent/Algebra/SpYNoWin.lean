-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineSpread
import GwExponent.Algebra.Walsh

/-!
# No spread detector when the two tails cover every degree (package `SpYNoWin`, SPINE2 Cor 3.2 (a))

Source: SPINE2.md Cor 3.2 (a): "if j_lo > j_hi, then (L) and (U) cover every degree, so Δ ≤ E|u| = o(σ), which
contradicts Δ ≥ cσ". Finite form: if the low tail `[1, j0)` and the high tail `(j1, |ι|]` with `j1 < j0` each have
`E_θ ∑ |f_j| ≤ cσ/8`, no `f` with `σ > 0` is `(c, K)`-spread.
Proof plan. `shift μ f θ = mlExt f (μ θ) - mlExt f 0 = ∑_{1 ≤ j ≤ |ι|} f_j(μ θ)` (`mlExt_eq_sum_degPart`, the `j = 0`
terms cancel: `degPart f 0 y` does not depend on `y`, `powersetCard_zero`); `[1, |ι|] ⊆ [1, j0) ∪ (j1, |ι|]`, so
`|shift| ≤ ∑_{Ico 1 j0} |f_j| + ∑_{Ioc j1 |ι|} |f_j|` (`Finset.abs_sum_le_sum_abs`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`Finset.sum_union_inter`-type bound). Then `spread_mass_lower` (SpineSpread) with `E = ∅`: `E_θ |shift| ≤ cσ/4 ≤ 3cσ/8`
gives `1 < 4K·0`, false.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq Θ] in
/-- Pointwise bound: the shift is at most the two tails, when the windows cover `[1, |ι|]`
(`j1 < j0`). -/
private lemma spy_abs_shift_le (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j0 j1 : ℕ} (hlt : j1 < j0) (θ : Θ) :
    |shift μ f θ| ≤ ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|
      + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| := by
  rw [shift_eq_sum_degPart]
  have hsub : Icc 1 (Fintype.card ι) ⊆ Ico 1 j0 ∪ Ioc j1 (Fintype.card ι) := by
    intro j hjmem
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hjmem ⊢
    omega
  have hunion := Finset.sum_union_inter (s₁ := Ico 1 j0) (s₂ := Ioc j1 (Fintype.card ι))
    (f := fun j => |degPart f j (μ θ)|)
  have hinter : 0 ≤ ∑ j ∈ Ico 1 j0 ∩ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ)|
      ≤ ∑ j ∈ Icc 1 (Fintype.card ι), |degPart f j (μ θ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ico 1 j0 ∪ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)| + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)| := by
        linarith

omit [DecidableEq Θ] in
/-- `eθ` is monotone (pointwise domination of the integrand). -/
private lemma spy_eθ_mono {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun θ _ => h θ

omit [DecidableEq Θ] in
/-- `eθ` is additive. -/
private lemma spy_eθ_add (g h : Θ → ℝ) : eθ (fun θ => g θ + h θ) = eθ g + eθ h := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

/-- Finite form of SPINE2 Cor 3.2 (a): two tails covering every degree leave no spread detector. -/
theorem spy_no_window (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K) {j0 j1 : ℕ} (hj : j1 < j0)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8) :
    False := by
  have hoff : eθ (fun θ => if θ ∈ (∅ : Finset Θ) then 0 else |shift μ f θ|)
      ≤ 3 * c * Real.sqrt (nullVar f) / 8 := by
    simp only [Finset.notMem_empty, ↓reduceIte]
    calc eθ (fun θ => |shift μ f θ|)
        ≤ eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|
            + ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) :=
          spy_eθ_mono fun θ => spy_abs_shift_le μ f hj θ
      _ = eθ (fun θ => ∑ j ∈ Ico 1 j0, |degPart f j (μ θ)|)
            + eθ (fun θ => ∑ j ∈ Ioc j1 (Fintype.card ι), |degPart f j (μ θ)|) :=
          spy_eθ_add _ _
      _ ≤ c * Real.sqrt (nullVar f) / 8 + c * Real.sqrt (nullVar f) / 8 := add_le_add hL hU
      _ ≤ 3 * c * Real.sqrt (nullVar f) / 8 := by
          have hcs : 0 ≤ c * Real.sqrt (nullVar f) := mul_nonneg hc.le (Real.sqrt_nonneg _)
          linarith
  have key := spread_mass_lower μ f hc hK hσ hsp ∅ hoff
  norm_num at key

end GwExponent.Algebra
