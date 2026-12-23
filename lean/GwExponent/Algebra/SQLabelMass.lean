-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQDegMarkov
import GwExponent.Algebra.SQSplitReal

/-!
# Label mass of one degree-k query (package `SQLabelMass`)

Source: SQ.md sect. 2.2, Theorem 2 (first display): for `P` of Walsh degree `≤ k` and `τ > 0`,
`#{θ : |Δ_θ(P)| > τ sd(P)} ≤ |Θ| ∑_{r=1}^k K_r (k/(r! τ²))^{q_r}` with `K_r` the frame constant at length `q_r r`,
`q_r = ⌈8/r⌉` (`qExp`). For `r ≥ 8`, `q_r = 1`; for `r ≤ 7`, `8 ≤ q_r r ≤ 14`.

Statement (`label_mass`): as above, `degBad μ τ f` on the left, `|Θ| · sqEps K k τ` on the right.
`k = 0` is allowed (then `f` is constant, the bad set is empty and `sqEps K 0 τ = 0`).

Proof plan.
* `shift μ f θ = ∑_{r∈[1,k]} degPart f r (μ θ)` (`shift_eq_sum_low`, ValLowDeg) and
  `nullVar f = ∑_{r∈[1,k]} degNormSq f r` (`nullVar_eq_sum_low`).
* For `θ ∈ degBad`, `exists_gt_of_sum_gt` (with `s = Icc 1 k`, `card s = k`: `Nat.card_Icc`, `k > 0` real — if
  `k = 0` the sum is empty and `|0| > τ·√0` is false) gives `r ∈ [1,k]` with `τ √(degNormSq f r / k) < |degPart f r (μ θ)|`.
  So `degBad ⊆ (Icc 1 k).biUnion (fun r => filter ...)`.
* `Finset.card_biUnion_le`, push the cast (`Nat.cast_sum`), `degPart_count` for each `r` with `q = qExp r`
  (`hK r hr`, `hK0 r hr`), then `Finset.mul_sum` to match `sqEps`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- SQ.md Theorem 2. -/
theorem label_mass (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {k : ℕ}
    (hdeg : ∀ S : Finset ι, k < S.card → walsh f S = 0) {τ : ℝ} (hτ : 0 < τ)
    (K : ℕ → ℝ) (hK0 : ∀ r ∈ Icc 1 k, 0 ≤ K r)
    (hK : ∀ r ∈ Icc 1 k, FrameBound μ (qExp r * r) (K r)) :
    ((degBad μ τ f).card : ℝ) ≤ Fintype.card Θ * sqEps K k τ := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- `k = 0`: the shift is an empty sum, so no label is bad and both sides vanish
    have h10 : Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
    have hempty : degBad μ τ f = ∅ := by
      unfold degBad
      refine Finset.filter_false_of_mem fun θ _ => ?_
      rw [shift_eq_sum_low μ f hdeg θ, h10, Finset.sum_empty, abs_zero]
      exact not_lt.2 (mul_nonneg hτ.le (Real.sqrt_nonneg _))
    simp [sqEps, hempty]
  · have hk : (0 : ℝ) < k := Nat.cast_pos.2 hkpos
    have hcard : ((Icc 1 k).card : ℝ) ≤ k := by
      rw [Nat.card_Icc]
      simp
    -- every bad label is bad at some degree `r ∈ [1, k]`
    have hsub : degBad μ τ f ⊆ (Icc 1 k).biUnion (fun r =>
        (univ : Finset Θ).filter (fun θ => τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|)) := by
      intro θ hθ
      have hθ' : τ * Real.sqrt (nullVar f) < |shift μ f θ| := (Finset.mem_filter.1 hθ).2
      rw [shift_eq_sum_low μ f hdeg θ, nullVar_eq_sum_low f hdeg] at hθ'
      obtain ⟨r, hr, hlt⟩ := exists_gt_of_sum_gt (Icc 1 k) (fun r => degPart f r (μ θ))
        (fun r => degNormSq f r) (fun r _ => degNormSq_nonneg f r) hτ.le hk hcard hθ'
      exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩
    calc ((degBad μ τ f).card : ℝ)
        ≤ (((Icc 1 k).biUnion (fun r =>
            (univ : Finset Θ).filter (fun θ => τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Icc 1 k, (((univ : Finset Θ).filter (fun θ =>
            τ * Real.sqrt (degNormSq f r / k) < |degPart f r (μ θ)|)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Icc 1 k, (Fintype.card Θ * (K r * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r)) :=
          Finset.sum_le_sum fun r hr =>
            degPart_count μ f (q := qExp r) (hK r hr) (hK0 r hr) hτ hk
      _ = Fintype.card Θ * sqEps K k τ := by
          unfold sqEps
          rw [Finset.mul_sum]

end GwExponent.Algebra
