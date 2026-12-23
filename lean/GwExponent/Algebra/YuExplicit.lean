-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuGeneric
import GwExponent.Algebra.YuSignalLB

/-!
# Part Yu, package `YuExplicit`: non-asymptotic upper bound for the GW family (headline `yu_upper_gw_explicit`)

Source: THEOREM.md sect. 8, all constants explicit.
Setting: `gwSignal U t B D κ lam` (Footprint/Defs.lean) with any real-linear isometry `U : ℂ^n → ℝ^d`, sample times
`|tⱼ| ≤ T/2`, `B T ≤ 2n` (at least `BT/2` samples in the span), `T ≥ 1`, source parameter in the box `[lo, hi]`.
If the signal-to-noise condition `yuReq α π (yuKbox lo hi · T⁶) ≤ κmin T / (8√2 D²)` holds, there is a search in the
model of `exponent_twelve` (one gate per point of the grid of spacings `1/(6T)`, `1/(6T²)`, `1/(6T³)`, each gate the
normalised matched-filter power of its grid point, constant-true activations, one-gate alarm witnesses) with
* at most `yuKbox lo hi · T⁶` gates, cost equal to the number of gates on every input,
* null alarm probability `≤ α` (for the alarm event, hence for the alarm),
* detection probability `≥ π` for every amplitude `κ ≥ κmin` and every source parameter in the box.
The search does not depend on `κ`, `B` or `D`.

Statement.
* `yu_upper_gw_explicit`.

Proof plan.
* `n > 0`: from `B T ≤ 2n`, `B > 0`, `T ≥ 1` (`Nat.pos_of_ne_zero`; if `n = 0` then `B T ≤ 0`, contradiction).
* `N = yuKbox lo hi * T^6 > 0` (`yu_kbox_ge_one`, `pow_pos`); `ι = yuIdx lo hi T`;
  bank `yuBank U hU hn t lo hi T (yuThr α N) (yuThr_nonneg _ _)` (thresholds `yuThr α N` by `rfl`).
* Apply `yu_upper_generic` with `L = Set.Icc lo hi ×ˢ Set.Ici κmin`-style family, or more simply with
  `Λ = (ℝ × ℝ × ℝ) × ℝ`, `L = {p | p.1 ∈ Set.Icc lo hi ∧ κmin ≤ p.2}`, `s p = gwSignal U t B D p.2 p.1`.
  Coverage: for `p ∈ L`, `yu_signal_lb` (with `κ = p.2 ≥ κmin ≥ 0`; `κmin ≥ 0` because `0 < yuReq ≤ κmin T/(8√2D²)`
  by `yu_req_ge`) gives `k` with `p.2 T/(8√2 D²) ≤ ν`, and `yuReq ≤ κmin T/(8√2D²) ≤ p.2 T/(8√2D²)`
  (`div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_right`).
* Card bound: `yu_grid_card`. Unpack the conjuncts of `yu_upper_generic`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

theorem yu_upper_gw_explicit {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) (lo hi : ℝ × ℝ × ℝ) (hlh : lo ≤ hi)
    {T B D κmin α π : ℝ} (hT : 1 ≤ T) (hB : 0 < B) (hD : 0 < D) (ht : ∀ j, |t j| ≤ T / 2)
    (hnB : B * T ≤ 2 * n) (hα : 0 < α) (hπ0 : 0 ≤ π) (hπ : π < 1)
    (hsnr : yuReq α π (yuKbox lo hi * T ^ 6) ≤ κmin * T / (8 * Real.sqrt 2 * D ^ 2)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (S : Search d ι),
      (Fintype.card ι : ℝ) ≤ yuKbox lo hi * T ^ 6 ∧
      (∀ i, (S.act i).clauses = {∅}) ∧ (∀ cl ∈ S.alarmEv.clauses, cl.card = 1) ∧
      S.alarmEv.clauses.card = Fintype.card ι ∧
      (∀ x, S.alarm x ↔ S.alarmEv.Holds S.bank 0 x) ∧ (∀ x, S.cost x = Fintype.card ι) ∧
      γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α ∧
      ∀ κ, κmin ≤ κ → ∀ lam ∈ Set.Icc lo hi,
        ENNReal.ofReal π ≤ γ d {x | S.alarm (x + gwSignal U t B D κ lam)} := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      have : 0 < B * T := mul_pos hB (by linarith)
      simp at hnB
      linarith
    · exact h
  have hK := yu_kbox_ge_one lo hi hlh
  have hN0 : 0 < yuKbox lo hi * T ^ 6 := mul_pos (by linarith) (pow_pos (by linarith) 6)
  have hκmin : 0 ≤ κmin := by
    have h1 := (yu_req_ge (α := α) (π := π) (N := yuKbox lo hi * T ^ 6) hπ0 hπ).2.2
    have h2 : 0 < κmin * T / (8 * Real.sqrt 2 * D ^ 2) := lt_of_lt_of_le h1 hsnr
    have h3 : 0 < 8 * Real.sqrt 2 * D ^ 2 := by positivity
    have h4 : 0 < κmin * T := by
      by_contra h
      rw [not_lt] at h
      have := div_nonpos_of_nonpos_of_nonneg h h3.le
      linarith
    by_contra h
    rw [not_le] at h
    nlinarith
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7, h8⟩ := yu_upper_generic
    (yuBank U hU hn t lo hi T (yuThr α (yuKbox lo hi * T ^ 6)) (yuThr_nonneg _ _))
    hN0 (yu_grid_card lo hi hlh hT) hα hπ0 hπ (fun _ => rfl)
    {p : (ℝ × ℝ × ℝ) × ℝ | p.1 ∈ Set.Icc lo hi ∧ κmin ≤ p.2}
    (fun p => gwSignal U t B D p.2 p.1) (by
      rintro ⟨lam, κ⟩ ⟨hlam, hκ⟩
      obtain ⟨k, hk⟩ := yu_signal_lb U hU hn t lo hi (yuThr_nonneg α (yuKbox lo hi * T ^ 6))
        (by linarith) hB hD (hκmin.trans hκ) ht hnB lam hlam
      refine ⟨k, hsnr.trans (le_trans ?_ hk)⟩
      have h3 : 0 < 8 * Real.sqrt 2 * D ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (by linarith)) h3.le)
  exact ⟨_, inferInstance, inferInstance, S, yu_grid_card lo hi hlh hT, h2, h3, h4, h5, h6, h7,
    fun κ hκ lam hlam => h8 (lam, κ) ⟨hlam, hκ⟩⟩

end GwExponent.Algebra
