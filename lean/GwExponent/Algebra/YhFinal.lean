-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YhPiece
import GwExponent.Algebra.YhDiscard
import GwExponent.Algebra.YhLogs

/-!
# Yh package: assembly of `yh_ext_balanced`

Source: EXTENSION.md sect. C (whole), with the architect's level-set route. Statement identical to `yh_ext_balanced`
(`YhMain.lean`), with `a = 7` and `C = 141² max (Cu 200³ 9 (nL + 50)², 8 L³)`, where `Cu` is the constant of
`yh_piece_signed` and `nL` any natural number with `L ≤ 4^{nL}`.

Plan (about 120 lines):
1. `obtain ⟨Cu, hCu, hpiece⟩ := yh_piece_signed`, `obtain ⟨nL, hnL⟩ := yh_exists_nL L`; `refine ⟨C, by positivity, 7, ?_⟩`.
2. Given `T`, `f`: `obtain ⟨n, hn1, hTn, hnlog⟩ := yh_exists_n T hT`; `N = nL + 44 n + 5` (`yh_N_ok`), `M = yhMs n T`,
   `K = ofReal (max (Cu (1 + log M)³ (1 + N)²) ((2L)³))`.
3. Rewrite the integrand with `yh_ext_sum` (`E f = ∑_{c ∈ yhIdx n} E f_c`) and apply
   `ya_sum_pieces (volume.restrict (yeBox L)) (yhIdx n) (fun c => yeExt yeEps4 (yhPiece n f c)) _ 3 (by norm_num) K
   (fun c => ∫⁻ x, ‖yhPiece n f c x‖ₑ ^ 2) _ (∫⁻ x, ‖f x‖ₑ ^ 2) _`:
   * measurability: `(yh_ext_continuous _ _ (yh_yeF_continuous _).measurable _ (yh_piece_integrable ...)).aemeasurable`;
   * `hpiece` for `c = none`: `yh_discard` and `ofReal ((2L)³) ≤ K` (`le_max_right`, `ENNReal.ofReal_le_ofReal`);
     for `c = some (σ, r)` (membership: `Finset.mem_insert`, `Finset.mem_map`, `Finset.mem_product`, `Finset.mem_Ico`):
     `hpiece L hL T hT n hn1 hTn N (yh_N_ok ...) f hf1 hf2 hfS σ r _ _` and `le_max_left`;
   * `hE`: `le_of_eq (yh_piece_sq_sum ...)` (`hf1.aemeasurable`).
4. Constant: `K · (card)^{3/2} ≤ ofReal (C (1 + log T)^7)` from `yh_idx_card` and `yh_final_const`
   (`(card : ℝ≥0∞)^{3/2} = ofReal ((card : ℝ)^{3/2})`: `ENNReal.ofReal_natCast`, `ENNReal.ofReal_rpow_of_nonneg`;
   `← ENNReal.ofReal_mul`, `ENNReal.ofReal_le_ofReal`); `mul_le_mul_right'`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yh_final (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ T : ℝ, 2 ≤ T → ∀ f : (Fin 4 → ℝ) → ℂ, Integrable f → MemLp f 2 →
      (∀ x, x ∉ yeCube 4 T → f x = 0) →
      ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) ≤
        ENNReal.ofReal (C * (1 + Real.log T) ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨Cu, hCu, hpiece⟩ := yh_piece_signed
  obtain ⟨nL, hnL⟩ := yh_exists_nL L
  refine ⟨141 ^ 2 * max (Cu * 200 ^ 3 * 9 * ((nL : ℝ) + 50) ^ 2) (8 * L ^ 3), ?_, 7, ?_⟩
  · have h8 : 0 ≤ 8 * L ^ 3 := by positivity
    exact mul_nonneg (by positivity) (le_max_of_le_right h8)
  intro T hT f hf1 hf2 hfS
  obtain ⟨n, hn1, hTn, hnlog⟩ := yh_exists_n T hT
  set N : ℕ := nL + 44 * n + 5 with hN
  have hNok := yh_N_ok L T hL hT n nL hTn hnL
  set K : ℝ≥0∞ := ENNReal.ofReal (max (Cu * (1 + Real.log (yhMs n T)) ^ 3 * (1 + (N : ℝ)) ^ 2) ((2 * L) ^ 3))
    with hK
  have hrewrite : ∫⁻ lam in yeBox L, ‖yeExt yeEps4 f lam‖ₑ ^ (3 : ℝ) =
      ∫⁻ lam, ‖∑ c ∈ yhIdx n, yeExt yeEps4 (yhPiece n f c) lam‖ₑ ^ (3 : ℝ) ∂(volume.restrict (yeBox L)) := by
    refine lintegral_congr fun lam => ?_
    rw [yh_ext_sum n hn1 T hT hTn f hf1 hfS lam]
  rw [hrewrite]
  have hsum := ya_sum_pieces (volume.restrict (yeBox L)) (yhIdx n)
    (fun c => yeExt yeEps4 (yhPiece n f c))
    (fun c => (yh_ext_continuous _ _ (yh_yeF_continuous _).measurable _
      (yh_piece_integrable n f hf1 c)).aemeasurable) 3 (by norm_num) K
    (fun c => ∫⁻ x, ‖yhPiece n f c x‖ₑ ^ 2) ?_ (∫⁻ x, ‖f x‖ₑ ^ 2)
    (le_of_eq (yh_piece_sq_sum n hn1 T hT hTn f hf1.aemeasurable hfS))
  · refine hsum.trans ?_
    gcongr
    have hcard : ((yhIdx n).card : ℝ≥0∞) ^ ((3 : ℝ) / 2) = ENNReal.ofReal (((42 * n + 5 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [yh_idx_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    rw [hcard, hK, ← ENNReal.ofReal_mul (le_max_of_le_right (by positivity))]
    exact ENNReal.ofReal_le_ofReal (yh_final_const Cu L T hCu hL hT n nL hn1 hnlog)
  · intro c hc
    rcases c with _ | ⟨σ, r⟩
    · refine (yh_discard f hf2 L (by linarith) T hT n hn1 hTn hfS).trans ?_
      gcongr
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · have hc' : -(20 * (n : ℤ)) ≤ r ∧ r < (n : ℤ) + 2 := by
        simp only [yhIdx, Finset.mem_insert, Finset.mem_map, Finset.mem_product, Finset.mem_Ico,
          Finset.mem_univ, true_and, Function.Embedding.some_apply, reduceCtorEq, false_or] at hc
        obtain ⟨⟨σ', r'⟩, h1, h2⟩ := hc
        cases h2
        exact h1
      refine (hpiece L hL T hT n hn1 hTn N hNok f hf1 hf2 hfS σ r hc'.1 hc'.2).trans ?_
      gcongr
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

end GwExponent.Algebra
