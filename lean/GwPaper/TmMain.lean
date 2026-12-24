-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmProgram
import GwPaper.TmCertNum
import GwPaper.TmNumFinal

/-!
# Tm: headline theorems — node work of the independent-cell (TAM) surrogate

Model (all in `TmDefs`, no hidden input): the surrogate information-state grid of the directed one-year search (coherent
prefixes m T/256, semicoherent stacks of j blocks of T/n, n = 2..512), one cell per unit metric volume (exact
closed-form metric determinant), independent cells, per-block U(1) evidence (complex Gaussian amplitude, unknown
phase per block: the phase-blind assumption), the surrogate population of cos ι, and adaptive measurable programs with free
inference that move along any chain of states (`Program`, `Program.DetectsAt`: population power 0.9 at size 0.01 in
every view, the convention of surrogate Theorem 2).

Headlines (node work = probes per step, the quantity the paper calls W_TAM):
* `tam_floor`: every surrogate program that detects at any depth needs C ≥ 4.87e7 (the first step from `start` must
  enter a state with at least Nmin = 5.4859e7 cells; the paper's W_TAM(37) = 5.8e7 is this grid floor).
* `tam_D100`: detection at D = 100 Hz^{-1/2} needs C ≥ 2.3e9 (paper's Monte Carlo W_TAM(100) = 1.07e12).
* `tam_D135`: detection at D = 135 Hz^{-1/2} needs C ≥ 8.2e10 (paper's W_TAM(135) = 5.1e13).
Between D = 100 and 135 the proved numbers grow by a factor 35.6, i.e. as D^11.9 (paper: D^11.6 above 60).

Proof plan. `Program.node_work_ge` with
* floor: `cq = 1`, `Nstar = Nmin` (`one_lt_Nmin`), `x2 = 1e-6`, `y0 = 50`, `z = 0`, `θ = 2e-8`, `smin = 1`
  (`theta_floor`); `hG` is vacuous: `cells s ≥ cellsReal s ≥ Nmin` (`cellsReal_le_cells`, `Nmin_le_cellsReal`);
  conclude with `final_floor` (`norm_num` on the constants `β = 0.9`, `α = 0.01`).
* D = 100: `cq = 1/5`, `Nstar = 1.38e12`, `x2 = 4.9`, `y0 = 1.4`, `z = 4`, `θ = 1.4e-4`, `smin = 1`, `hG_d100`,
  `theta_d100`, `final_d100`.
* D = 135: `cq = 1/5`, `Nstar = 3.8e13`, `x2 = 4.6`, `y0 = 1.35`, `z = 4`, `θ = 1.1e-4`, `hG_d135`, `theta_d135`,
  `final_d135`.
-/

open scoped Real

noncomputable section

namespace GwPaper.Tm

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Grid floor: every surrogate program that detects at some depth (power 0.9, size 0.01) has node work ≥ 4.87e7. -/
theorem tam_floor (p : Program Y) (D : ℝ) (h : p.DetectsAt D 0.9 0.01) : (4.87e7 : ℝ) ≤ p.C := by
  have hG : ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < Nmin →
      ∃ σ, (1 : ℝ) ≤ σ ∧ (s.nb : ℝ) * blm σ (rho2 D 1 * s.frac) ≤ -50 + σ * 1e-6 := by
    intro s hv hs hlt
    exact absurd hlt (not_lt.2 ((Nmin_le_cellsReal s hv hs).trans (cellsReal_le_cells s)))
  have key := p.node_work_ge (hdet := h) (cq := 1) (θ := 2e-8) (smin := 1) (Nstar := Nmin) (x2 := 1e-6)
    (y0 := 50) (z := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_refl _)
    theta_floor one_lt_Nmin hG
  exact final_floor.trans key

/-- Detection at D = 100 Hz^{-1/2} in the U(1) independent-cell surrogate needs node work ≥ 2.3e9. -/
theorem tam_D100 (p : Program Y) (h : p.DetectsAt 100 0.9 0.01) : (2.3e9 : ℝ) ≤ p.C := by
  have key := p.node_work_ge (hdet := h) (cq := 1 / 5) (θ := 1.4e-4) (smin := 1) (Nstar := 1.38e12)
    (x2 := 4.9) (y0 := 1.4) (z := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) theta_d100 (by norm_num) hG_d100
  exact final_d100.trans key

/-- Detection at D = 135 Hz^{-1/2} in the U(1) independent-cell surrogate needs node work ≥ 8.2e10. -/
theorem tam_D135 (p : Program Y) (h : p.DetectsAt 135 0.9 0.01) : (8.2e10 : ℝ) ≤ p.C := by
  have key := p.node_work_ge (hdet := h) (cq := 1 / 5) (θ := 1.1e-4) (smin := 1) (Nstar := 3.8e13)
    (x2 := 4.6) (y0 := 1.35) (z := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) theta_d135 (by norm_num) hG_d135
  exact final_d135.trans key

end GwPaper.Tm
