-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaCubic`: the cubic phase makes the template error exactly linear

* `ta_cubic_linear`: `cubicPhase Δ t = Σ_a Δ a · cubicPhase (Pi.single a 1) t` (the cubic phase is linear in the
  parameter offset `Δ = (δf, δḟ, δf̈)`).
* `ta_ms_cubic_core` (= `TaMain.ta_ms_cubic`): the mean-square radian error `2π φ_Δ(t)` about its weighted group means
  equals `qform (phaseMetric ...) Δ` EXACTLY (no metric approximation). `IsWeights` is not even needed for the
  identity (kept for uniformity); the group means need not be normalised.
Source: `vernier/phase_model.py` (`track_cycles_iso`), CtDefs `phaseMetric`.

## Proof plan
* `ta_cubic_linear`: `simp [cubicPhase, Fin.sum_univ_three, Pi.single_apply]`, then `ring`.
* `ta_ms_cubic_core`: write `e g i a := 2π (cubicPhase (Pi.single a 1) (t g i) - Σ_j w g j · cubicPhase (Pi.single a 1)
  (t g j))`. Step 1: for every `g, i`,
  `2π φ_Δ(t g i) - Σ_j w g j (2π φ_Δ(t g j)) = Σ_a Δ a * e g i a` (rewrite both `cubicPhase Δ` by
  `ta_cubic_linear`, `Finset.mul_sum`, `Finset.sum_comm`, `Fin.sum_univ_three`, `ring`). Step 2: square of a sum over
  `Fin 3`: `(Σ_a Δ a e_a)² = Σ_a Σ_b Δ a e_a e_b Δ b` (`sq`, `Finset.sum_mul_sum`, or expand with
  `Fin.sum_univ_three` + `ring`). Step 3: exchange the finite sums `Σ_g v Σ_i w Σ_a Σ_b = Σ_a Σ_b Δa (Σ_g v Σ_i w e_a e_b) Δb`
  (`Finset.mul_sum`, `Finset.sum_comm` twice). Simplest robust route: `simp only [msPhase, qform, phaseMetric,
  Fin.sum_univ_three]` to make everything explicit over the three indices, rewrite `cubicPhase` with
  `simp [cubicPhase, Pi.single_apply]`, then `simp only [Finset.mul_sum, ← Finset.sum_add_distrib]`,
  `Finset.sum_congr rfl` twice (per `g`, per `i`), and `ring` on the summand (after pulling the inner means out as
  local `set` constants `M0 g, M1 g, M2 g` with `Σ_j w (2π φ_Δ) = 2π (Δ0 M0 + Δ1 M1 + Δ2 M2)` proved by
  `Finset.sum_add_distrib`/`Finset.mul_sum`).
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

theorem ta_cubic_linear (Δ : Fin 3 → ℝ) (t : ℝ) :
    cubicPhase Δ t = ∑ a, Δ a * cubicPhase (Pi.single a 1) t := by
  simp [cubicPhase, Fin.sum_univ_three, Pi.single_apply]
  ring

theorem ta_ms_cubic_core (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (t : γ → ι → ℝ)
    (hw : IsWeights G s v w) (Δ : Fin 3 → ℝ) :
    msPhase G s v w (fun g i => 2 * π * cubicPhase Δ (t g i))
        (fun g => ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (t g j))) =
      qform (phaseMetric G s v w t) Δ := by
  -- the weighted group sum of the linear cubic phase splits into the three basis directions
  have hj : ∀ g : γ, ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (t g j)) =
      ∑ a, Δ a * (2 * π * ∑ j ∈ s g, w g j * cubicPhase (Pi.single a 1) (t g j)) := by
    intro g
    simp only [ta_cubic_linear Δ, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the centred phase error is linear in Δ, with the centred basis errors as coefficients
  have hlin : ∀ g i, 2 * π * cubicPhase Δ (t g i) - ∑ j ∈ s g, w g j * (2 * π * cubicPhase Δ (t g j)) =
      ∑ a, Δ a * (2 * π * (cubicPhase (Pi.single a 1) (t g i) -
        ∑ j ∈ s g, w g j * cubicPhase (Pi.single a 1) (t g j))) := by
    intro g i
    rw [hj g]
    simp only [ta_cubic_linear Δ, Fin.sum_univ_three, mul_sub]
    ring
  simp only [msPhase, hlin]
  simp only [qform, phaseMetric]
  simp only [Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring

end GwPaper.Ct
