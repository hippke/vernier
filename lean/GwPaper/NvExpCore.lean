-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvExpTaylor
import GwPaper.NvExpSquare

/-!
# Nv: `exp` of a non-negative fixed-point number by argument reduction

`expCore w x = some (L, U)` implies `L/q ≤ exp(x/q) ≤ U/q` with `q = 2^w`.

Proof plan. Unfold `expCore`; `split_ifs at h with hle`; `Option.some.inj`, `Prod.mk.injEq` give
`L = sqLo q k (tayLoV q (x/d) n)`, `U = sqHi q k (tayHiV q (x/d+1) n)` with `k = redK w x`, `d = sc k`,
`n = nT w`. Let `y = x/(d·q)` (real). Facts: `(x/d : ℕ)/q ≤ y` (`natDiv_le`, divide by `q`) and
`y ≤ (x/d+1 : ℕ)/q` (`le_natDiv_succ`, `sc_pos k`); `2^k * y = x/q` (`sc_eq`, `field_simp`).
Lower: `tayLoV_le` and `Real.exp_le_exp.2` give `tayLoV/q ≤ exp y`; `sqLo_le` gives `≤ exp(2^k y)`.
Upper: `le_tayHiV` (needs `x/d+1 ≤ q`: this is `hle`; `0 < nT w` by `unfold nT; omega`) and monotonicity give
`exp y ≤ tayHiV/q`; `le_sqHi`. Rewrite `2^k * y = x/q`.
-/

open Real

namespace GwPaper.Nv

theorem expCore_sound {w x L U : ℕ} (h : expCore w x = some (L, U)) :
    (L : ℝ) / (sc w : ℕ) ≤ Real.exp ((x : ℝ) / (sc w : ℕ)) ∧
      Real.exp ((x : ℝ) / (sc w : ℕ)) ≤ (U : ℝ) / (sc w : ℕ) := by
  unfold expCore at h
  dsimp only at h
  split_ifs at h with hle
  · obtain ⟨hL, hU⟩ := Prod.mk.inj (Option.some.inj h)
    subst hL hU
    have hq : 0 < sc w := sc_pos w
    have hd : 0 < sc (redK w x) := sc_pos _
    have hn : 0 < nT w := by unfold nT; omega
    have hqR : (0 : ℝ) < ((sc w : ℕ) : ℝ) := by exact_mod_cast hq
    have hdR : (0 : ℝ) < ((sc (redK w x) : ℕ) : ℝ) := by exact_mod_cast hd
    have e : (2 : ℝ) ^ (redK w x) = ((sc (redK w x) : ℕ) : ℝ) := (sc_eq _).symm
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x : ℝ) / (((sc (redK w x) : ℕ) : ℝ) * ((sc w : ℕ) : ℝ)) := ⟨_, rfl⟩
    have hkey : (2 : ℝ) ^ (redK w x) * y = (x : ℝ) / ((sc w : ℕ) : ℝ) := by
      rw [hy, e]
      field_simp
    have hxd : ((x / sc (redK w x) : ℕ) : ℝ) ≤ (x : ℝ) / ((sc (redK w x) : ℕ) : ℝ) :=
      natDiv_le x _
    have hlo_y : ((x / sc (redK w x) : ℕ) : ℝ) / ((sc w : ℕ) : ℝ) ≤ y := by
      rw [hy, ← div_div]
      exact div_le_div_of_nonneg_right hxd hqR.le
    have hTL := tayLoV_le (sc w) (x / sc (redK w x)) (nT w) hq
    have hmonoL : Real.exp (((x / sc (redK w x) : ℕ) : ℝ) / ((sc w : ℕ) : ℝ)) ≤ Real.exp y :=
      Real.exp_le_exp.2 hlo_y
    have hLo := sqLo_le hq (redK w x) (tayLoV (sc w) (x / sc (redK w x)) (nT w)) y
      (hTL.trans hmonoL)
    rw [hkey] at hLo
    have hle' : x / sc (redK w x) + 1 ≤ sc w := hle
    have hHi := le_tayHiV (sc w) (x / sc (redK w x) + 1) (nT w) hq hle' hn
    have hsucc : (x : ℝ) / ((sc (redK w x) : ℕ) : ℝ) ≤ ((x / sc (redK w x) + 1 : ℕ) : ℝ) :=
      le_natDiv_succ x hd
    have hhi_y : y ≤ ((x / sc (redK w x) + 1 : ℕ) : ℝ) / ((sc w : ℕ) : ℝ) := by
      rw [hy, ← div_div]
      exact div_le_div_of_nonneg_right hsucc hqR.le
    have hmonoH : Real.exp y ≤ Real.exp (((x / sc (redK w x) + 1 : ℕ) : ℝ) / ((sc w : ℕ) : ℝ)) :=
      Real.exp_le_exp.2 hhi_y
    have hHiS := le_sqHi hq (redK w x) (tayHiV (sc w) (x / sc (redK w x) + 1) (nT w)) y
      (hmonoH.trans hHi)
    rw [hkey] at hHiS
    exact ⟨hLo, hHiS⟩

end GwPaper.Nv
