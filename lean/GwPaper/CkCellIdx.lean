-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs

/-!
# CkCellIdx: cell indices

r-cells `[r_a, r_{a+1})`, `r_a = 8.43 + a/40` (`a ≤ 120`, the last one ends at `√x`); ρ-cells `[b/20, (b+1)/20)`.

## Plan
* `Nat.floor_le`, `Nat.lt_floor_add_one`, `Nat.floor_le_floor`; squares by `mul_self_le_mul_self`/`pow_le_pow_left₀`
  (`r ≥ 8.43 > 0`); `ckT (a+1) = r_{a+1}²` for `a + 1 ≤ 120`, `= 130.73` for `a = 120` (`ckT`, `push_cast`, `norm_num`);
  `a ≤ 120` from `r < √x < 11.455 = r_121`.
* uniqueness lemmas: `Nat.floor_eq_iff`.
Expected 80-150 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

theorem cellidx_R_cast (a : ℕ) : ((ckR a : ℚ) : ℝ) = 843 / 100 + (a : ℝ) / 40 := by
  unfold ckR
  push_cast
  ring

theorem cellidx_T_cast (a : ℕ) (ha : a ≤ 120) :
    ((ckT a : ℚ) : ℝ) = (843 / 100 + (a : ℝ) / 40) ^ 2 := by
  unfold ckT
  rw [if_pos ha, Rat.cast_pow, cellidx_R_cast]

theorem cellidx_T_succ_le {a : ℕ} (ha : a ≤ 120) :
    ((ckT (a + 1) : ℚ) : ℝ) ≤ (843 / 100 + ((a : ℝ) + 1) / 40) ^ 2 := by
  by_cases h : a + 1 ≤ 120
  · rw [cellidx_T_cast (a + 1) h]
    push_cast
    exact le_refl _
  · have ha' : a = 120 := by omega
    subst ha'
    unfold ckT
    rw [if_neg h]
    norm_num

theorem cellidx_floor {r : ℝ} (h1 : 843 / 100 ≤ r) :
    (ckCellA r : ℝ) ≤ (r - 843 / 100) * 40 ∧ (r - 843 / 100) * 40 < (ckCellA r : ℝ) + 1 := by
  unfold ckCellA
  have hx : 0 ≤ (r - 843 / 100) * 40 := by linarith
  exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one _⟩

theorem ck_cellA_spec {r : ℝ} (h1 : 843 / 100 ≤ r) (h2 : r ^ 2 < xThr) :
    ckCellA r ≤ 120 ∧ ((ckR (ckCellA r) : ℚ) : ℝ) ≤ r ∧ ((ckT (ckCellA r) : ℚ) : ℝ) ≤ r ^ 2 ∧
      r ^ 2 < ((ckT (ckCellA r + 1) : ℚ) : ℝ) := by
  obtain ⟨hA1, hA2⟩ := cellidx_floor h1
  have hr0 : 0 ≤ r := by linarith
  have hX : xThr = 13073 / 100 := by norm_num [xThr]
  rw [hX] at h2
  have hrlt : r < 843 / 100 + 121 / 40 := by nlinarith
  have hA120 : ckCellA r ≤ 120 := by
    have h3 : (ckCellA r : ℝ) < 121 := by linarith
    have h4 : ckCellA r < 121 := by exact_mod_cast h3
    omega
  have hRr : 843 / 100 + (ckCellA r : ℝ) / 40 ≤ r := by linarith
  refine ⟨hA120, ?_, ?_, ?_⟩
  · rw [cellidx_R_cast]
    exact hRr
  · rw [cellidx_T_cast _ hA120]
    have hnn : (0 : ℝ) ≤ (ckCellA r : ℝ) := Nat.cast_nonneg _
    nlinarith
  · by_cases hc : ckCellA r + 1 ≤ 120
    · rw [cellidx_T_cast _ hc]
      push_cast
      have hlt : r < 843 / 100 + ((ckCellA r : ℝ) + 1) / 40 := by linarith
      nlinarith
    · have hT : ckT (ckCellA r + 1) = 13073 / 100 := by
        unfold ckT
        rw [if_neg hc]
      rw [hT]
      push_cast
      linarith

theorem ck_cellB_spec {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ < 6) :
    ckCellB ρ < 120 ∧ ((ckRho (ckCellB ρ) : ℚ) : ℝ) ≤ ρ ∧ ρ < ((ckRho (ckCellB ρ + 1) : ℚ) : ℝ) := by
  have hx : 0 ≤ 20 * ρ := by linarith
  have hf1 : ((ckCellB ρ : ℕ) : ℝ) ≤ 20 * ρ := Nat.floor_le hx
  have hf2 : 20 * ρ < (ckCellB ρ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : ckCellB ρ < 120 := by
    have h3 : (ckCellB ρ : ℝ) < 120 := by linarith
    exact_mod_cast h3
  refine ⟨hlt, ?_, ?_⟩
  · unfold ckRho
    push_cast
    linarith
  · unfold ckRho
    push_cast
    linarith

theorem ck_cellA_eq {r : ℝ} {a : ℕ} (hr : 0 ≤ r) (ha : a ≤ 120) (h1 : ((ckT a : ℚ) : ℝ) ≤ r ^ 2)
    (h2 : r ^ 2 < ((ckT (a + 1) : ℚ) : ℝ)) : ckCellA r = a := by
  rw [cellidx_T_cast a ha] at h1
  have hsucc := cellidx_T_succ_le ha
  have hnn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hlo : 843 / 100 + (a : ℝ) / 40 ≤ r := by nlinarith
  have hhi : r < 843 / 100 + ((a : ℝ) + 1) / 40 := by
    by_contra hc
    push_neg at hc
    have hsq : (843 / 100 + ((a : ℝ) + 1) / 40) ^ 2 ≤ r ^ 2 := by nlinarith
    linarith
  unfold ckCellA
  have hx : 0 ≤ (r - 843 / 100) * 40 := by linarith
  rw [Nat.floor_eq_iff hx]
  constructor <;> linarith

theorem ck_cellB_eq {ρ : ℝ} {b : ℕ} (h1 : ((ckRho b : ℚ) : ℝ) ≤ ρ) (h2 : ρ < ((ckRho (b + 1) : ℚ) : ℝ)) :
    ckCellB ρ = b := by
  unfold ckRho at h1 h2
  push_cast at h1 h2
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hρ : 0 ≤ 20 * ρ := by linarith
  unfold ckCellB
  rw [Nat.floor_eq_iff hρ]
  constructor <;> linarith

theorem ck_T_mono {a : ℕ} (ha : a ≤ 120) : ckT a ≤ ckT (a + 1) := by
  by_cases h : a < 120
  · unfold ckT
    rw [if_pos ha, if_pos (by omega : a + 1 ≤ 120)]
    unfold ckR
    push_cast
    have hnn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg _
    nlinarith
  · have ha' : a = 120 := by omega
    subst ha'
    unfold ckT
    norm_num [ckR]

theorem ck_T_nonneg (a : ℕ) : 0 ≤ ckT a := by
  unfold ckT
  split_ifs <;> positivity

end GwPaper.Cr
