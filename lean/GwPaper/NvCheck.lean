-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvEval

/-!
# Nv: the checkers

A successful `decide +kernel` run of a checker proves the real inequality.

Proof plan (same for all six). Unfold the checker at `h`; `split at h` on `NvExpr.iv p e`
(the `none` branch gives `false = true`); in the `some I` branch `Bool.and_eq_true`, `decide_eq_true_eq`
give `0 < d` and the integer inequality, e.g. `I.2 * d ≤ n * sc p`. Cast it to `ℝ` (`Int.cast_le`,
`push_cast`, `sc_int_eq`), divide by `d · 2^p > 0` (`div_le_div_iff₀`), and chain with
`iv_sound p e h' : Mem p I e.eval` (`.2` for upper ends, `.1` for lower ends) by `le_trans`/`lt_of_le_of_lt`.
For `checkLeE`/`checkLtE`: `e₁.eval ≤ I.2/2^p ≤ K.1/2^p ≤ e₂.eval` (`Int.cast_le`, `div_le_div_of_nonneg_right`).
-/

namespace GwPaper.Nv

open NvExpr

theorem le_of_checkLe {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkLe p e n d = true) :
    e.eval ≤ (n : ℝ) / d := by
  unfold checkLe at h
  cases hI : NvExpr.iv p e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hle⟩ := h
    have hmem := iv_sound p e hI
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < 2 ^ p := by positivity
    have hle' : (I.2 : ℝ) * (d : ℝ) ≤ (n : ℝ) * 2 ^ p := by
      have h2 : I.2 * (d : ℤ) ≤ n * (sc p : ℤ) := hle
      have h3 := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at h3
      rw [sc_eq] at h3
      exact h3
    calc e.eval ≤ (I.2 : ℝ) / 2 ^ p := hmem.2
      _ ≤ (n : ℝ) / d := by rw [div_le_div_iff₀ hpos hdR]; exact hle'

theorem lt_of_checkLt {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkLt p e n d = true) :
    e.eval < (n : ℝ) / d := by
  unfold checkLt at h
  cases hI : NvExpr.iv p e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hlt⟩ := h
    have hmem := iv_sound p e hI
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < 2 ^ p := by positivity
    have hlt' : (I.2 : ℝ) * (d : ℝ) < (n : ℝ) * 2 ^ p := by
      have h2 : I.2 * (d : ℤ) < n * (sc p : ℤ) := hlt
      have h3 := (Int.cast_lt (R := ℝ)).mpr h2
      push_cast at h3
      rw [sc_eq] at h3
      exact h3
    calc e.eval ≤ (I.2 : ℝ) / 2 ^ p := hmem.2
      _ < (n : ℝ) / d := by rw [div_lt_div_iff₀ hpos hdR]; exact hlt'

theorem ge_of_checkGe {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkGe p e n d = true) :
    (n : ℝ) / d ≤ e.eval := by
  unfold checkGe at h
  cases hI : NvExpr.iv p e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hle⟩ := h
    have hmem := iv_sound p e hI
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < 2 ^ p := by positivity
    have hle' : (n : ℝ) * 2 ^ p ≤ (I.1 : ℝ) * (d : ℝ) := by
      have h2 : n * (sc p : ℤ) ≤ I.1 * (d : ℤ) := hle
      have h3 := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at h3
      rw [sc_eq] at h3
      exact h3
    calc (n : ℝ) / d ≤ (I.1 : ℝ) / 2 ^ p := by rw [div_le_div_iff₀ hdR hpos]; exact hle'
      _ ≤ e.eval := hmem.1

theorem gt_of_checkGt {p : ℕ} {e : NvExpr} {n : ℤ} {d : ℕ} (h : checkGt p e n d = true) :
    (n : ℝ) / d < e.eval := by
  unfold checkGt at h
  cases hI : NvExpr.iv p e with
  | none => simp [hI] at h
  | some I =>
    simp only [hI, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hlt⟩ := h
    have hmem := iv_sound p e hI
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < 2 ^ p := by positivity
    have hlt' : (n : ℝ) * 2 ^ p < (I.1 : ℝ) * (d : ℝ) := by
      have h2 : n * (sc p : ℤ) < I.1 * (d : ℤ) := hlt
      have h3 := (Int.cast_lt (R := ℝ)).mpr h2
      push_cast at h3
      rw [sc_eq] at h3
      exact h3
    calc (n : ℝ) / d < (I.1 : ℝ) / 2 ^ p := by rw [div_lt_div_iff₀ hdR hpos]; exact hlt'
      _ ≤ e.eval := hmem.1

theorem le_of_checkLeE {p : ℕ} {e₁ e₂ : NvExpr} (h : checkLeE p e₁ e₂ = true) : e₁.eval ≤ e₂.eval := by
  unfold checkLeE at h
  cases hI : NvExpr.iv p e₁ with
  | none => simp [hI] at h
  | some I =>
    cases hK : NvExpr.iv p e₂ with
    | none => simp [hI, hK] at h
    | some K =>
      simp only [hI, hK, decide_eq_true_eq] at h
      have m1 := iv_sound p e₁ hI
      have m2 := iv_sound p e₂ hK
      have hc : (I.2 : ℝ) ≤ (K.1 : ℝ) := by exact_mod_cast h
      have hp : (0 : ℝ) ≤ 2 ^ p := by positivity
      calc e₁.eval ≤ (I.2 : ℝ) / 2 ^ p := m1.2
        _ ≤ (K.1 : ℝ) / 2 ^ p := by gcongr
        _ ≤ e₂.eval := m2.1

theorem lt_of_checkLtE {p : ℕ} {e₁ e₂ : NvExpr} (h : checkLtE p e₁ e₂ = true) : e₁.eval < e₂.eval := by
  unfold checkLtE at h
  cases hI : NvExpr.iv p e₁ with
  | none => simp [hI] at h
  | some I =>
    cases hK : NvExpr.iv p e₂ with
    | none => simp [hI, hK] at h
    | some K =>
      simp only [hI, hK, decide_eq_true_eq] at h
      have m1 := iv_sound p e₁ hI
      have m2 := iv_sound p e₂ hK
      have hc : (I.2 : ℝ) < (K.1 : ℝ) := by exact_mod_cast h
      have hp : (0 : ℝ) < 2 ^ p := by positivity
      calc e₁.eval ≤ (I.2 : ℝ) / 2 ^ p := m1.2
        _ < (K.1 : ℝ) / 2 ^ p := by gcongr
        _ ≤ e₂.eval := m2.1

end GwPaper.Nv
