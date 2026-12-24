-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaWeights: the population weights `wtBox`

Statements: `nInst = 46 673 280 000 > 0`; `kMin S 0 0 = 0`; the number of grid indices `k < n` with
`k₀ ≤ k` is `n - k₀`; `0 < nPop S ≤ S² nInst` for `S ≥ 1`; `wtBox ≥ 0`, `∑ wtBox = 1`; `lamBox S ≥ 1`.
Source: `SgDefs.lean` (definitions of `kMin`, `nPop`, `wtBox`, `lamBox`); SaMain `wtBox_nonneg`,
`wtBox_sum`, `one_le_lamBox`.

## Proof plan
* `sa_nInst_eq`: `unfold nInst rate TobsS; norm_num`. `sa_nInst_pos`: from it (`norm_num`).
* `sa_kMin_zero`: `unfold kMin fMin`; `x = y = 0` gives `max 20 (max 0 0) = 20` (`simp`), so
  `⌈0 * T⌉₊ = 0` (`simp`).
* `sa_card_filter_ge`: the filter is the image of `Finset.Ico k₀ n` under `Fin` (or: map by
  `Fin.valEmbedding` gives `(range n).filter (k₀ ≤ ·) = Ico k₀ n`), then `Nat.card_Ico`.
  Possible route: `Finset.card_map`, `Fin.valEmbedding`, `Finset.map_filter`/`Finset.filter_map`,
  `Finset.range_filter...`; or `Fin.card_filter_univ_...`; or induction on `n`
  (`Fin.sum_univ_castSucc` analogue `Finset.card_filter` + `Fin.sum_univ_castSucc`). Any works.
* `sa_nPop_pos`: `nPop S ≥` the term `x = y = ⟨0, hS⟩`, which is `nInst - 0 = nInst > 0`
  (`Finset.single_le_sum` twice, all terms `≥ 0` in `ℕ`).
* `sa_nPop_le`: each term `nInst - kMin ≤ nInst` (`Nat.sub_le`), `Finset.sum_le_sum`,
  `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul`, `sq`.
* `sa_wtBox_nonneg`: `unfold wtBox; split_ifs <;> positivity`.
* `sa_wtBox_sum`: `Tmpl S = (Fin S × Fin S) × Fin nInst`; `Fintype.sum_prod_type` twice;
  for fixed `(x, y)`: `∑_k wtBox = card (filter (kMin ≤ k)) / nPop` (`Finset.sum_ite`,
  `Finset.sum_const_zero`, `Finset.sum_const`, `nsmul_eq_mul`), `= (nInst - kMin) / nPop` by
  `sa_card_filter_ge`; sum over `x, y` and `Nat.cast_sum`: `= nPop / nPop = 1`
  (`div_self`, `sa_nPop_pos`). Write `← Finset.sum_div`.
* `sa_one_le_lamBox`: `unfold lamBox`; `one_le_div (by positivity : 0 < (nPop S : ℝ))`; the
  inequality `(nPop S : ℝ) ≤ S² nInst` from `sa_nPop_le` by `exact_mod_cast`.
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_nInst_eq : nInst = 46673280000 := by
  unfold nInst rate TobsS
  norm_num

theorem sa_nInst_pos : 0 < nInst := by
  rw [sa_nInst_eq]
  norm_num

theorem sa_kMin_zero (S : ℕ) : kMin S 0 0 = 0 := by
  unfold kMin fMin
  norm_num

theorem sa_card_filter_ge (n k0 : ℕ) :
    (univ.filter (fun k : Fin n => k0 ≤ (k : ℕ))).card = n - k0 := by
  rw [← Nat.card_Ico k0 n, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hk, k.isLt⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨m, h2⟩, h1, rfl⟩

theorem sa_nPop_pos (S : ℕ) (hS : 0 < S) : 0 < nPop S := by
  unfold nPop
  have h0 : (⟨0, hS⟩ : Fin S) ∈ (univ : Finset (Fin S)) := mem_univ _
  have hy := Finset.single_le_sum (f := fun y : Fin S => nInst - kMin S 0 (y : ℕ))
    (fun _ _ => Nat.zero_le _) h0
  have hx := Finset.single_le_sum
    (f := fun x : Fin S => ∑ y : Fin S, (nInst - kMin S (x : ℕ) (y : ℕ)))
    (fun _ _ => Nat.zero_le _) h0
  have hterm : 0 < nInst - kMin S 0 (⟨0, hS⟩ : Fin S).val := by
    rw [sa_kMin_zero, Nat.sub_zero]
    exact sa_nInst_pos
  exact lt_of_lt_of_le hterm (le_trans hy hx)

theorem sa_nPop_le (S : ℕ) : nPop S ≤ S ^ 2 * nInst := by
  unfold nPop
  calc ∑ x : Fin S, ∑ y : Fin S, (nInst - kMin S (x : ℕ) (y : ℕ))
      ≤ ∑ x : Fin S, ∑ y : Fin S, nInst :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Nat.sub_le _ _
    _ = S ^ 2 * nInst := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq, mul_assoc]

theorem sa_wtBox_nonneg (S : ℕ) (θ : Tmpl S) : 0 ≤ wtBox S θ := by
  unfold wtBox
  split_ifs <;> positivity

/-- Sum of the population weights over the frequency grid of one slice. -/
theorem sa_slice_sum (S : ℕ) (x y : Fin S) :
    ∑ k : Fin nInst, wtBox S ((x, y), k) = ((nInst - kMin S x y : ℕ) : ℝ) * (1 / (nPop S : ℝ)) := by
  unfold wtBox
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sa_card_filter_ge]

theorem sa_wtBox_sum (S : ℕ) (hS : 0 < S) : ∑ θ : Tmpl S, wtBox S θ = 1 := by
  have hpos : (0 : ℝ) < (nPop S : ℝ) := by exact_mod_cast sa_nPop_pos S hS
  have hcast : ((nPop S : ℕ) : ℝ) = ∑ x : Fin S, ∑ y : Fin S, ((nInst - kMin S x y : ℕ) : ℝ) := by
    simp only [nPop, Nat.cast_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sa_slice_sum, ← Finset.sum_mul]
  rw [← hcast, mul_one_div, div_self hpos.ne']

theorem sa_one_le_lamBox (S : ℕ) (hS : 0 < S) : 1 ≤ lamBox S := by
  unfold lamBox
  rw [one_le_div (by exact_mod_cast sa_nPop_pos S hS)]
  exact_mod_cast sa_nPop_le S

end GwPaper.Sg
