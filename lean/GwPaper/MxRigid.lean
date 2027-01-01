-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxRigid — δ = 0 gives the rigid sum (target 1)

**Statement.** With `δ = 0` the window is `{j}`, so `V_N(j) = Σ_{g ≤ N} X_g(j)` (the rigid incoherent sum of
Eq. (incoh) on the frequency grid), and the only 0-tracks are the constant ones.

Source: paper Sect. 5.3 ("δ_k = 0 recovers rigid ladders"); the max-plus ladder notes, §7.1.

**Proof plan.**
* `mx_window_zero`: `window 0 j = {j}`: `Finset.ext`; `i ∈ window 0 j ↔ Int.natAbs (i - j) = 0`
  (`Nat.le_zero`), `Int.natAbs_eq_zero`, `sub_eq_zero`, `Int.ofNat_inj`/`Fin.val_injective` (`omega` after
  `Fin.ext_iff`).
* `mx_maxplusV_zero`: induction on `N`; `maxplusV` step, `mx_window_zero`, `Finset.sup'_singleton`,
  `Finset.sum_range_succ`, `add_comm`.
* `mx_isTrack_zero_iff`: `→`: `Fin.induction` on `g` (each step has `natAbs = 0`, so equal cells; `omega`
  on values). `←`: all values equal, `natAbs 0 = 0`.


-/

noncomputable section

namespace GwPaper.Mx

open Finset

theorem mx_window_zero {n : ℕ} (j : Fin n) : window 0 j = {j} := by
  ext i
  simp only [window, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    apply Fin.ext
    have h0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp h)
    omega
  · rintro rfl
    simp

/-- **δ = 0 is the rigid sum.** -/
theorem mx_maxplusV_zero {n : ℕ} (X : ℕ → Fin n → ℝ) (N : ℕ) (j : Fin n) :
    maxplusV X 0 N j = ∑ g ∈ range (N + 1), X g j := by
  induction N generalizing j with
  | zero => simp [maxplusV]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [maxplusV, mx_window_zero, Finset.sup'_singleton]
    ring

/-- The 0-tracks are the constant tracks. -/
theorem mx_isTrack_zero_iff {n N : ℕ} (t : Fin (N + 1) → Fin n) :
    IsTrack 0 N t ↔ ∀ g, t g = t 0 := by
  constructor
  · intro h g
    induction g using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i))
      have heq : t i.succ = t i.castSucc := by
        apply Fin.ext
        omega
      exact heq.trans ih
  · intro h i
    rw [h i.succ, h i.castSucc]
    simp

end GwPaper.Mx
