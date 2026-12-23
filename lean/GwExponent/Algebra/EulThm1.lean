-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulGeneric
import GwExponent.Algebra.EulEulerHom
import GwExponent.Algebra.EulSel

/-!
# Thm 1' (Euler bound with level conditioning) and Prop 2 (cut bound) (package `EulThm1`)

Source: CONJS.md sect. 4, Thm 1' and Prop 2. Two-block form (`M_π = binom(j, deg S_1)`, sharper than CONJS's multinomial).

Statements.
* `eul_thm1_fine` (Thm 1', first inequality): for homogeneous operands (`EulHom`), any selector `s`, and level decompositions
  of `Pol(S_1(π))` with cost `ρ_π ‖Pol S_1(π)‖`:
  `ν_C(P_j) ≤ ∑_{π ∈ Bal} binom(j, k_π) ρ_π ‖Pol S_1(π)‖ ‖Pol(complement)‖` (as `OwnDecomp`).
* `eul_thm1` (Thm 1'): with `ρ_π ≥ 0`: `ν_C(P_j) ≤ ∑_{π ∈ Bal} √binom(j, k_π) ρ_π ‖E(π)‖`.
* `eul_cut` (Prop 2): if `P_j = ∑_{g ∈ G} E(g, k_g)` (the cut identity, a named hypothesis) and `Pol((g)_{k_g})` has level
  decompositions of cost `ρ_g ‖Pol‖`, then `ν_C(P_j) ≤ ∑_{g ∈ G} √binom(j, k_g) ρ_g ‖E(g, k_g)‖`.

Proof plan.
* `eul_thm1_fine`: `eul_euler_hom` rewrites `P_j`; `Epi C j t (da t) (db t) = polMap j (selF * selG) univ` (`Epi`,
  `eul_sel_mul`); `eul_generic` with `B = eulSet`, `f = selF`, `g = selG`, `k = selK`, `N t = ρ t ‖Pol selF‖`
  (`eul_mem_eulSet`, `eul_selK_le`, `eul_selF_hom`, `eul_selG_hom`); `ring_nf`/`Finset.sum_congr` for the cost.
* `eul_thm1`: same with `eul_generic_rho`.
* `eul_cut`: `eul_generic_rho` with `f g = hc k_g (gpoly C g)`, `g = hc (j - k_g) (ctx C g)` (`homogeneousComponent_isHomogeneous`),
  `Eg` unfolds to `polMap j (f * g) univ` (`rfl`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eul_thm1_fine (C : Circuit ι) {j d : ℕ} (hj : 2 ≤ j) (da db : ℕ → ℕ) (hH : EulHom C da db)
    (s : ℕ → Fin 3) (ρ : ℕ → ℝ)
    (hL : ∀ t ∈ eulSet C j da db, ∀ hkl : selK da db s t + (j - selK da db s t) = j,
      LevelDecomp C hkl d (polK (selK da db s t) (selF C da db s t))
        (ρ t * tNorm (polK (selK da db s t) (selF C da db s t)))) :
    OwnDecomp C j d (polTensor C j)
      (∑ t ∈ eulSet C j da db, (j.choose (selK da db s t) : ℝ) * ρ t *
        tNorm (polK (selK da db s t) (selF C da db s t)) *
          tNorm (polK (j - selK da db s t) (selG C j da db s t))) := by
  rw [eul_euler_hom C hj da db hH]
  have hEpi : ∀ t, Epi C j t (da t) (db t) = polMap j (selF C da db s t * selG C j da db s t) univ := by
    intro t
    unfold Epi
    rw [eul_sel_mul]
  simp only [hEpi]
  have h := eul_generic C (eulSet C j da db) (selF C da db s) (selG C j da db s) (selK da db s)
    (fun t => ρ t * tNorm (polK (selK da db s t) (selF C da db s t)))
    (fun t ht => eul_selK_le da db s (eul_mem_eulSet C da db ht).2)
    (fun t _ => eul_selF_hom C da db s t)
    (fun t ht => eul_selG_hom C j da db s (eul_mem_eulSet C da db ht).2) hL
  convert h using 1
  exact Finset.sum_congr rfl fun t _ => by ring

theorem eul_thm1 (C : Circuit ι) {j d : ℕ} (hj : 2 ≤ j) (da db : ℕ → ℕ) (hH : EulHom C da db)
    (s : ℕ → Fin 3) (ρ : ℕ → ℝ) (hρ : ∀ t ∈ eulSet C j da db, 0 ≤ ρ t)
    (hL : ∀ t ∈ eulSet C j da db, ∀ hkl : selK da db s t + (j - selK da db s t) = j,
      LevelDecomp C hkl d (polK (selK da db s t) (selF C da db s t))
        (ρ t * tNorm (polK (selK da db s t) (selF C da db s t)))) :
    OwnDecomp C j d (polTensor C j)
      (∑ t ∈ eulSet C j da db, Real.sqrt (j.choose (selK da db s t) : ℝ) * ρ t *
        tNorm (Epi C j t (da t) (db t))) := by
  rw [eul_euler_hom C hj da db hH]
  have hEpi : ∀ t, Epi C j t (da t) (db t) = polMap j (selF C da db s t * selG C j da db s t) univ := by
    intro t
    unfold Epi
    rw [eul_sel_mul]
  simp only [hEpi]
  exact eul_generic_rho C (eulSet C j da db) (selF C da db s) (selG C j da db s) (selK da db s) ρ
    (fun t ht => eul_selK_le da db s (eul_mem_eulSet C da db ht).2)
    (fun t _ => eul_selF_hom C da db s t)
    (fun t ht => eul_selG_hom C j da db s (eul_mem_eulSet C da db ht).2) hρ hL

theorem eul_cut (C : Circuit ι) {j d : ℕ} (G : Finset ℕ) (k : ℕ → ℕ) (ρ : ℕ → ℝ) (hk : ∀ g ∈ G, k g ≤ j)
    (hρ : ∀ g ∈ G, 0 ≤ ρ g)
    (hcut : polTensor C j = fun w => ∑ g ∈ G, Eg C j g (k g) w)
    (hL : ∀ g ∈ G, ∀ hkl : k g + (j - k g) = j,
      LevelDecomp C hkl d (polK (k g) (hc (k g) (gpoly C g))) (ρ g * tNorm (polK (k g) (hc (k g) (gpoly C g))))) :
    OwnDecomp C j d (polTensor C j)
      (∑ g ∈ G, Real.sqrt (j.choose (k g) : ℝ) * ρ g * tNorm (Eg C j g (k g))) := by
  rw [hcut]
  exact eul_generic_rho C G (fun g => hc (k g) (gpoly C g)) (fun g => hc (j - k g) (ctx C g)) k ρ hk
    (fun g _ => MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    (fun g _ => MvPolynomial.homogeneousComponent_isHomogeneous _ _) hρ hL

end GwExponent.Algebra
