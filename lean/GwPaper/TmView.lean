-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmStep
import GwPaper.TmCellTail
import GwPaper.TmGeom

/-!
# Tm: the views of a surrogate program

Instantiates `TmStep` for the views of a `Program` (free information = statistics of the lower state, U(1) evidence).

Proof plan.
* `power_sub_size_le`: `step_bound` with `ν = cellNull nb`, `lr = cellLRnn (lams s r)` (`measurable_cellLRnn`,
  `integrable_cellLRnn`, `integral_cellLRnn`; `lams ≥ 0` from `rho2_nonneg`-type `0 ≤ r` and `frac_nonneg`),
  `Nb = cells (chain k.succ) > 0` (`one_le_cells`), prober and test fields of `p`.
* `fibreMax_le`: `Finset.sup_le` with `p.balanced`; cast `(a / b : ℕ) ≤ (a : ℝ) / b` (`Nat.cast_div_le`).
* `power_le_one`: `E1testM_le_one`; `endPower_le_one'`: `endPower_le_one`.
* `endPower_sub_endSize_le`: `end_bound` with `Na = cells (last)`.
* `sigTail_start`, `tv_start`: if `s.nb = 0` the ratio is identically 1 (`cellLRnn_of_nb_zero`), so
  `sigTail ν 1 l = 0` for `l > 1` (integrand vanishes) and `tvM = 0` (`tvM_rhoF_one` after `funext`).
-/

open MeasureTheory Finset
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem Program.power_sub_size_le (p : Program Y) (k : Fin p.K) (r : ℝ) (hr : 0 ≤ r) (l₁ l₂ : ℝ)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    p.power k r - p.size k ≤
      (sigTail (cellNull (p.chain k.castSucc).nb) (cellLRnn (lams (p.chain k.castSucc) r)) l₁ +
          (1 / 2) * Real.sqrt ((fibreMax (p.anc k) : ℝ) * l₁ / (cells (p.chain k.succ) : ℝ))) +
        (sigTail (cellNull (p.chain k.castSucc).nb) (cellLRnn (lams (p.chain k.castSucc) r)) l₂ +
          p.C * l₂ / (cells (p.chain k.succ) : ℝ)) := by
  have hl : ∀ b, 0 ≤ lams (p.chain k.castSucc) r b := fun b => mul_nonneg hr (frac_nonneg _)
  have hNb : 0 < cells (p.chain k.succ) := one_le_cells _
  exact step_bound (cellNull (p.chain k.castSucc).nb) (cellLRnn (lams (p.chain k.castSucc) r))
    (measurable_cellLRnn _) (integrable_cellLRnn _ hl) (integral_cellLRnn _ hl) (p.anc k) hNb (p.prober k)
    (p.prober_meas k) p.Q0 p.Q1 p.hQ0 p.hQ1 p.C (p.test k) (p.test_meas k) (p.test_nonneg k) (p.test_le_one k)
    l₁ l₂ hl₁ hl₂

theorem Program.fibreMax_le (p : Program Y) (k : Fin p.K) :
    (fibreMax (p.anc k) : ℝ) ≤ (cells (p.chain k.succ) : ℝ) / (cells (p.chain k.castSucc) : ℝ) + 1 := by
  unfold fibreMax
  have h0 : (0 : ℝ) ≤ (cells (p.chain k.succ) : ℝ) / (cells (p.chain k.castSucc) : ℝ) := by positivity
  have hsup : (univ.sup fun a => (univ.filter fun u => p.anc k u = a).card) ≤
      cells (p.chain k.succ) / cells (p.chain k.castSucc) + 1 :=
    Finset.sup_le fun a _ => p.balanced k a
  calc ((univ.sup fun a => (univ.filter fun u => p.anc k u = a).card : ℕ) : ℝ)
      ≤ ((cells (p.chain k.succ) / cells (p.chain k.castSucc) + 1 : ℕ) : ℝ) := by exact_mod_cast hsup
    _ ≤ _ := by
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := cells (p.chain k.succ)) (n := cells (p.chain k.castSucc))
      linarith

theorem Program.power_le_one (p : Program Y) (k : Fin p.K) (r : ℝ) (hr : 0 ≤ r) : p.power k r ≤ 1 := by
  have hl : ∀ b, 0 ≤ lams (p.chain k.castSucc) r b := fun b => mul_nonneg hr (frac_nonneg _)
  exact E1testM_le_one (cellNull (p.chain k.castSucc).nb) (cellLRnn (lams (p.chain k.castSucc) r))
    (measurable_cellLRnn _) (integral_cellLRnn _ hl) (integrable_cellLRnn _ hl) (p.anc k)
    (one_le_cells _) (p.prober k) (p.prober_meas k) p.Q0 p.Q1 p.hQ0 p.hQ1 p.C (p.test k) (p.test_meas k)
    (p.test_nonneg k) (p.test_le_one k)

theorem Program.endPower_le_one (p : Program Y) (r : ℝ) (hr : 0 ≤ r) : p.endPower r ≤ 1 := by
  have hl : ∀ b, 0 ≤ lams (p.chain (Fin.last p.K)) r b := fun b => mul_nonneg hr (frac_nonneg _)
  exact GwPaper.Tm.endPower_le_one (cellNull (p.chain (Fin.last p.K)).nb) (cellLRnn (lams (p.chain (Fin.last p.K)) r))
    (measurable_cellLRnn _) (integrable_cellLRnn _ hl) (integral_cellLRnn _ hl) (one_le_cells _) p.endTest
    p.endTest_meas p.endTest_nonneg p.endTest_le_one

theorem Program.endPower_sub_endSize_le (p : Program Y) (r : ℝ) (hr : 0 ≤ r) :
    p.endPower r - p.endSize ≤
      Hitting.tvM (nullOf (p.chain (Fin.last p.K)))
        (rhoF (cellLRnn (lams (p.chain (Fin.last p.K)) r)) (id : Fin (cells (p.chain (Fin.last p.K))) → _)) := by
  have hl : ∀ b, 0 ≤ lams (p.chain (Fin.last p.K)) r b := fun b => mul_nonneg hr (frac_nonneg _)
  have h := end_bound (cellNull (p.chain (Fin.last p.K)).nb) (cellLRnn (lams (p.chain (Fin.last p.K)) r))
    (measurable_cellLRnn _) (integrable_cellLRnn _ hl) (integral_cellLRnn _ hl) (one_le_cells _) p.endTest
    p.endTest_meas p.endTest_nonneg p.endTest_le_one
  exact h

theorem sigTail_of_nb_zero (s : St) (hs : s.nb = 0) (r l : ℝ) (hl : 1 < l) :
    sigTail (cellNull s.nb) (cellLRnn (lams s r)) l = 0 := by
  have h : ∀ g : Fin s.nb → ℝ × ℝ, cellLRnn (lams s r) g = 1 := fun g => cellLRnn_of_nb_zero hs _ g
  have hfun : (fun x => (cellLRnn (lams s r) x : ℝ) * (if l ≤ (cellLRnn (lams s r) x : ℝ) then (1 : ℝ) else 0))
      = fun _ => 0 := by
    funext x
    rw [h x]
    simp [not_le.mpr hl]
  unfold sigTail
  rw [hfun]
  simp

theorem tvM_of_nb_zero (s : St) (hs : s.nb = 0) (r : ℝ) {Nb : ℕ} (anc : Fin Nb → Fin (cells s)) (hNb : 0 < Nb) :
    Hitting.tvM (nullOf s) (rhoF (cellLRnn (lams s r)) anc) = 0 := by
  have h : cellLRnn (lams s r) = fun _ => 1 := funext fun g => cellLRnn_of_nb_zero hs _ g
  unfold nullOf
  rw [h]
  exact tvM_rhoF_one (cellNull s.nb) anc hNb

end GwPaper.Tm
