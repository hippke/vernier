-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDagReach
import GwPaper.PhCone

/-!
# Ph: one site per node -- the output of a `W`-node circuit needs time `≥ a (W^{1/3} - 3) / (4c)`

Statement: if the nodes of a circuit sit at separated sites (one bounded-size site per node, no reuse), the schedule is
physically valid with `τ ≥ 0`, and every node reaches the output node `out`, then `a (W^{1/3} - 3) ≤ 4 c tf(out)`.
Together with `dag_upper` the wall-clock exponent in this model is one third of the work exponent (up to the depth
factor of the upper bound).

Source: the physical-limits notes sect. 2.4 Note 3 ("1 atom per template ... gathering the 1-bit global OR at speed c
takes t = 2R(W_PB)/c").

Proof plan (~60 lines):
* For every `u`: `sched_reach` with `hall u` gives `dist3 (pos u) (pos out) ≤ c (tf out - tf u) ≤ c tf out`
  (`tf u ≥ τ ≥ 0` from `h.1`; `div_le_iff₀`, `P.hc`).
* `r := c tf out ≥ 0` (`h.1 out`, `hτ`); `cone_floor P pos hpos (pos out) r` and `mul_assoc`.
-/

noncomputable section

namespace GwPaper.Ph

theorem dag_lower (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) {W : ℕ} (G : Dag W) (pos : Fin W → P3)
    (hpos : Separated P.a pos) (tf : Fin W → ℝ) (h : ValidSched P τ G pos tf) (out : Fin W)
    (hall : ∀ u, Relation.ReflTransGen G.Edge u out) :
    P.a * ((W : ℝ) ^ ((1 : ℝ) / 3) - 3) ≤ 4 * P.c * tf out := by
  have hc := P.hc
  have hout : 0 ≤ tf out := le_trans hτ (h.1 out)
  have hr : 0 ≤ P.c * tf out := mul_nonneg hc.le hout
  have hdist : ∀ u, dist3 (pos u) (pos out) ≤ P.c * tf out := by
    intro u
    have h1 := sched_reach P τ hτ G pos tf h (hall u)
    have h2 : 0 ≤ tf u := le_trans hτ (h.1 u)
    have h3 : dist3 (pos u) (pos out) / P.c ≤ tf out := by linarith
    rw [div_le_iff₀ hc] at h3
    linarith
  have hcone := cone_floor P pos hpos (pos out) (P.c * tf out) hr hdist
  linarith

end GwPaper.Ph
