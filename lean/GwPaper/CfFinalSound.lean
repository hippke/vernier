-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfFinalSound: the final integer inequality implies `capBound < 0.9`

`cfFinal` encodes, with `El = eXlo A0lo / 2^480` and `Vh = (eXhi² VS + (eXhi E2 2^416 - eXlo² A0lo²) MU201)/2^1160`:
`99 El > 10/…` i.e. `0.99 El > 0.1`, and `99 Vh < (99 El - 10)²`. Then for `E ≥ El`, `V ≤ Vh`:
`capBound 0.01 E V = 1 - 0.99 E + √0.0099 √V ≤ 1 - 0.99 El + √(99 Vh)/100 < 1 - 0.99 El + (99 El - 10)/100 = 0.9`.

## Plan
`unfold cfFinal` and split the `&&` (`Bool.and_eq_true`, `Nat.ble_eq`, `Nat.blt_eq`); cast the Nat inequalities
to ℝ (`Nat.cast_le`, `Nat.cast_lt`, `push_cast`, `Nat.cast_sub` with the first conjunct). Real part:
`Real.sqrt (1/100 * (1 - 1/100)) * Real.sqrt V = Real.sqrt (99/10000 * V)` (`Real.sqrt_mul'`), `Real.sqrt_le_sqrt`,
`Real.sqrt_lt' ` / `Real.sqrt_lt_sqrt` with `Real.sqrt_sq` for the positive `0.99 El - 0.1`; `nlinarith`/`linarith`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cfFinal_aux {A0lo E2 VS MU201 eXlo eXhi r P Q : ℕ}
    (hP0 : 0 < P) (hQ0 : 0 < Q) (h1 : eXlo ^ 2 * A0lo ^ 2 ≤ eXhi * E2 * r) (h2 : 10 * P < 99 * (eXlo * A0lo))
    (h3 : 99 * (eXhi ^ 2 * VS + (eXhi * E2 * r - eXlo ^ 2 * A0lo ^ 2) * MU201) <
      (99 * (eXlo * A0lo) - 10 * P) ^ 2 * Q)
    {E V T : ℝ} (hT : T = (P : ℝ) ^ 2 * Q)
    (hE : (eXlo : ℝ) * A0lo / P ≤ E)
    (hV : V ≤ ((eXhi : ℝ) ^ 2 * VS + ((eXhi : ℝ) * E2 * r - (eXlo : ℝ) ^ 2 * (A0lo : ℝ) ^ 2) * MU201) / T) :
    capBound (1 / 100) E V < 9 / 10 := by
  have h3' := (Nat.cast_lt (α := ℝ)).2 h3
  have h2' := (Nat.cast_lt (α := ℝ)).2 h2
  push_cast [Nat.cast_sub h1, Nat.cast_sub (Nat.le_of_lt h2)] at h2' h3'
  have hP : (0:ℝ) < P := by exact_mod_cast hP0
  have hQ : (0:ℝ) < Q := by exact_mod_cast hQ0
  have hTp : 0 < T := by rw [hT]; positivity
  set a : ℝ := (eXlo : ℝ) * A0lo with ha
  set N : ℝ := (eXhi : ℝ) ^ 2 * VS + ((eXhi : ℝ) * E2 * r - (eXlo : ℝ) ^ 2 * (A0lo : ℝ) ^ 2) * MU201 with hN
  set El : ℝ := a / P with hEl
  have haP : a = El * P := by rw [hEl]; field_simp
  have hEl' : 1 / 10 < 99 / 100 * El := by
    rw [haP] at h2'
    nlinarith
  have hx : 99 * (N / T) < (99 * El - 10) ^ 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hTp, hT]
    have : (99 * El - 10) ^ 2 * ((P:ℝ) ^ 2 * Q) = (99 * a - 10 * P) ^ 2 * Q := by
      rw [haP]; ring
    rw [this]
    exact h3'
  have hpos : 0 < 99 * El - 10 := by linarith
  have hVV : 99 * V ≤ 99 * (N / T) := by linarith
  have hsq : Real.sqrt (99 * V) < 99 * El - 10 := by
    rw [Real.sqrt_lt' hpos]
    linarith
  have hsplit : Real.sqrt (1 / 100 * (1 - 1 / 100)) * Real.sqrt V = Real.sqrt (99 * V) / 100 := by
    have : (1 / 100 * (1 - 1 / 100) : ℝ) = 99 / 10000 := by norm_num
    rw [this, ← Real.sqrt_mul (by norm_num)]
    have : (99 / 10000 * V : ℝ) = (99 * V) / 100 ^ 2 := by ring
    rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  unfold capBound
  rw [hsplit]
  linarith

theorem cfFinal_sound {A0lo E2 VS MU201 eXlo eXhi : ℕ} (h : cfFinal A0lo E2 VS MU201 eXlo eXhi = true)
    {E V : ℝ} (hE : (eXlo : ℝ) * A0lo / 2 ^ 480 ≤ E)
    (hV : V ≤ ((eXhi : ℝ) ^ 2 * VS + ((eXhi : ℝ) * E2 * 2 ^ 416 - (eXlo : ℝ) ^ 2 * (A0lo : ℝ) ^ 2) * MU201) /
      2 ^ 1160) :
    capBound (1 / 100) E V < 9 / 10 := by
  unfold cfFinal at h
  generalize hr : Nat.pow 2 416 = r at h
  generalize hP : Nat.pow 2 480 = P at h
  generalize hQ : Nat.pow 2 200 = Q at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have cast2 : ∀ n k : ℕ, ((Nat.pow 2 n = k) → ((k : ℝ) = 2 ^ n)) := by
    intro n k hk
    rw [← hk, Nat.pow_eq]; push_cast; rfl
  have hr' := cast2 _ _ hr
  have hP' := cast2 _ _ hP
  have hQ' := cast2 _ _ hQ
  have hP0 : 0 < P := by rw [← hP]; exact Nat.pow_pos (by norm_num)
  have hQ0 : 0 < Q := by rw [← hQ]; exact Nat.pow_pos (by norm_num)
  refine cfFinal_aux hP0 hQ0 h1 h2 h3 (T := 2 ^ 1160) ?_ ?_ ?_
  · rw [hP', hQ', ← pow_mul, ← pow_add]
  · rw [hP'] ; exact hE
  · rw [hr']; exact hV

end GwPaper.Cr
