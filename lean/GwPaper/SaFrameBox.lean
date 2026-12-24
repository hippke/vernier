-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaFrameSlice

/-!
# SaFrameBox: the population frame bound `hF` with constant `lamBox S / mb`

Statement `sa_frame_box` (= SaMain `frame_box`, the Q11 hypothesis `hF` at checkpoint `mb`):
`∑_θ wtBox(θ) ∑_i (∑_p v_p Wck(θ)_{p i})² ≤ (lamBox S / mb) ∑_p v_p²`.
Source: SaMain `frame_box` docstring; the design notes of part Sg sect. 3 item 4.

## Proof plan
1. `Tmpl S = (Fin S × Fin S) × Fin nInst`: `Fintype.sum_prod_type` → `∑_{xy} ∑_k`.
2. For fixed `xy`, `unfold wtBox`: `∑_k (if kMin ≤ k then 1/nPop else 0) * F k
   = (1/nPop) ∑_{k ∈ filter (kMin ≤ ·)} F k` (`ite_mul`, `zero_mul`, `Finset.sum_ite`,
   `Finset.sum_const_zero`, `← Finset.mul_sum`; or `Finset.sum_filter` backwards).
3. Bound each slice by `sa_frame_slice mb hmb xy (kMin S xy.1 xy.2) v` (`Finset.sum_le_sum`,
   `mul_le_mul_of_nonneg_left`, `1/nPop ≥ 0`).
4. `∑_{xy} c = S² c` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_prod`, `Fintype.card_fin`,
   `nsmul_eq_mul`, `sq`, `Nat.cast_mul`).
5. `unfold lamBox`; `(1/nPop) · S² · (nInst/mb) · Σ = (S² nInst / nPop) / mb · Σ` by `ring`
   (`field_simp` with `sa_nPop_pos S hS`, `hmb`).
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_frame_box (S : ℕ) (hS : 0 < S) (mb : ℕ) (hmb : 0 < mb) (v : Coord → ℝ) :
    ∑ θ : Tmpl S, wtBox S θ * ∑ i, (∑ p, v p * Wck mb θ p i) ^ 2 ≤
      lamBox S / mb * ∑ p, v p ^ 2 := by
  have hN : (0 : ℝ) < (nPop S : ℝ) := by exact_mod_cast sa_nPop_pos S hS
  have hmbR : (0 : ℝ) < mb := by exact_mod_cast hmb
  have hnn : (0 : ℝ) ≤ 1 / (nPop S : ℝ) := by positivity
  have step : ∀ xy : Fin S × Fin S,
      ∑ k : Fin nInst, wtBox S (xy, k) * ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2 ≤
        1 / (nPop S : ℝ) * ((nInst : ℝ) / mb * ∑ p, v p ^ 2) := by
    intro xy
    have h1 : ∑ k : Fin nInst, wtBox S (xy, k) * ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2
        = 1 / (nPop S : ℝ) * ∑ k ∈ univ.filter (fun k : Fin nInst => kMin S xy.1 xy.2 ≤ (k : ℕ)),
            ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      unfold wtBox
      by_cases h : kMin S xy.1 xy.2 ≤ (k : ℕ)
      · simp [h]
      · simp [h]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (sa_frame_slice mb hmb xy (kMin S xy.1 xy.2) v) hnn
  calc ∑ θ : Tmpl S, wtBox S θ * ∑ i, (∑ p, v p * Wck mb θ p i) ^ 2
      = ∑ xy : Fin S × Fin S, ∑ k : Fin nInst,
          wtBox S (xy, k) * ∑ i, (∑ p, v p * Wck mb ((xy, k) : Tmpl S) p i) ^ 2 :=
        Fintype.sum_prod_type _
    _ ≤ ∑ xy : Fin S × Fin S, 1 / (nPop S : ℝ) * ((nInst : ℝ) / mb * ∑ p, v p ^ 2) :=
        Finset.sum_le_sum (fun xy _ => step xy)
    _ = lamBox S / mb * ∑ p, v p ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        unfold lamBox
        push_cast
        field_simp

end GwPaper.Sg
