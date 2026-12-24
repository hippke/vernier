-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDist3

/-!
# Ph: signals along circuit paths respect light speed

Statement: in a physically valid schedule (`ValidSched`, `τ ≥ 0`), if `u` reaches `v` along circuit edges
(`Relation.ReflTransGen G.Edge u v`) then `tf u + dist3 (pos u) (pos v) / c ≤ tf v`.

Source: light-cone causality of the circuit model (the physical-limits notes sect. 2.2 item 1, sect. 2.4 Note 3).

Proof plan (~70 lines):
* Induction on `Relation.ReflTransGen` (`Relation.ReflTransGen.head_induction_on` or `induction huv with
  | refl => ... | tail hab hbc ih => ...`).
* `refl`: `dist3_self`, `zero_div`, `add_zero`.
* `tail` (path `u ⟶* w`, edge `w ∈ G.pred v`): `ih : tf u + dist3 (pos u) (pos w)/c ≤ tf w`, edge condition
  `h.2 v w hw : tf w + dist3 (pos w) (pos v)/c + τ ≤ tf v`, triangle `dist3_triangle (pos u) (pos w) (pos v)`
  divided by `c > 0` (`div_le_div_of_nonneg_right`, `add_div`), and `τ ≥ 0`; `linarith`.
-/

noncomputable section

namespace GwPaper.Ph

theorem sched_reach (P : Phys) (τ : ℝ) (hτ : 0 ≤ τ) {W : ℕ} (G : Dag W) (pos : Fin W → P3)
    (tf : Fin W → ℝ) (h : ValidSched P τ G pos tf) {u v : Fin W} (huv : Relation.ReflTransGen G.Edge u v) :
    tf u + dist3 (pos u) (pos v) / P.c ≤ tf v := by
  induction huv with
  | refl =>
    rw [dist3_self, zero_div, add_zero]
  | @tail w v' hab hbc ih =>
    have htri := dist3_triangle (pos u) (pos w) (pos v')
    have hdiv : dist3 (pos u) (pos v') / P.c
        ≤ (dist3 (pos u) (pos w) + dist3 (pos w) (pos v')) / P.c :=
      div_le_div_of_nonneg_right htri P.hc.le
    rw [add_div] at hdiv
    have hedge := h.2 v' w hbc
    linarith

end GwPaper.Ph
