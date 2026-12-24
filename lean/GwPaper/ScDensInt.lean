-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScDensInt`: integrals of the χ² densities over `(0, t]`

`∫_{(0,t]} densF n = 1 - chiSf n t` (`t ≥ 0`), integrability on `(0, t]`, `rho4 = densF 1`,
`∫_{(t,∞)} rho4 = chiSf 1 t = e^{-t/2}(1 + t/2)`.

Source: `GwQ1/Erlang.lean` (`integral_Ioi_densF`, `integrableOn_densF`, `chiSf_zero_right`).

## Proof plan
* `sc_rho4_eq_densF`: `funext`-free pointwise: `unfold rho4 GwQ1.densF; simp; ring` (`-y/2 = -(y/2)`,
  `1! = 1`).
* `sc_integrableOn_densF_Ioc`: `(GwQ1.integrableOn_densF n le_rfl).mono_set Ioc_subset_Ioi_self`.
* `sc_integral_Ioc_densF`: `Ioc_union_Ioi_eq_Ioi ht`, `integral_union` (disjoint `Ioc 0 t`, `Ioi t`:
  `Set.Ioc_disjoint_Ioi_same`), `GwQ1.integral_Ioi_densF n le_rfl` with `chiSf_zero_right`, and
  `GwQ1.integral_Ioi_densF n ht`; `linarith`.
* `sc_integral_Ioi_rho4`: rewrite with `sc_rho4_eq_densF`, `GwQ1.integral_Ioi_densF 1 ht`.
* `sc_chiSf_one`: `unfold GwQ1.chiSf GwQ1.tailPoly; simp [Finset.sum_range_succ]; ring`.
-/

open Real MeasureTheory Set GwQ1

namespace GwPaper.Sg

theorem sc_rho4_eq_densF (y : ℝ) : rho4 y = densF 1 y := by
  unfold rho4 GwQ1.densF
  rw [show -y / 2 = -(y / 2) by ring]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one]
  ring

theorem sc_integrableOn_densF_Ioc (n : ℕ) (t : ℝ) : IntegrableOn (densF n) (Ioc 0 t) := by
  exact (GwQ1.integrableOn_densF n (le_refl (0 : ℝ))).mono_set Ioc_subset_Ioi_self

theorem sc_integral_Ioc_densF (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Ioc 0 t, densF n y = 1 - chiSf n t := by
  have h1 := GwQ1.integral_Ioi_densF n (le_refl (0 : ℝ))
  have h2 := GwQ1.integral_Ioi_densF n ht
  rw [chiSf_zero_right] at h1
  rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (sc_integrableOn_densF_Ioc n t)
    ((GwQ1.integrableOn_densF n ht))] at h1
  linarith

theorem sc_integrableOn_rho4 {t : ℝ} (ht : 0 ≤ t) : IntegrableOn rho4 (Ioi t) := by
  rw [show rho4 = densF 1 from funext sc_rho4_eq_densF]
  exact GwQ1.integrableOn_densF 1 ht

theorem sc_integral_Ioi_rho4 {t : ℝ} (ht : 0 ≤ t) : ∫ y in Ioi t, rho4 y = chiSf 1 t := by
  rw [show rho4 = densF 1 from funext sc_rho4_eq_densF]
  exact GwQ1.integral_Ioi_densF 1 ht

theorem sc_chiSf_one (t : ℝ) : chiSf 1 t = Real.exp (-t / 2) * (1 + t / 2) := by
  rw [show -t / 2 = -(t / 2) by ring]
  unfold GwQ1.chiSf GwQ1.tailPoly
  simp [Finset.sum_range_succ]

end GwPaper.Sg
