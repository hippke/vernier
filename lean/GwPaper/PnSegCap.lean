-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnDefs

/-!
# PnSegCap: segment structure of the signal vector and the depth condition

The `4N` components are grouped into `N` segments of 4 by `finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4 * N)`; segment `i` has the
components `finProdFinEquiv (r, i)`, `r : Fin 4` (the four `F`-statistic amplitudes), and per-segment noncentrality `ν`.

Statements.
* `pn_cap_of_segments`: if every segment has noncentrality `ν`, then every component has `a_j² ≤ ν` and `Σ_j a_j² = N ν`.
* `pn_nu_eq`: `ρ²(T_data(T), g, D) (1 - m) = 0.24 g T (1 - m) / D²` (`0.24 = (4/25)·2·0.75`).
* `pn_nu_sq_le`: if `ν = ρ²(1-m) ≥ 0`, `D > 0`, `c > 0`, `N ≥ 1` and `0.24 g T (1-m) √N / c ≤ D²`, then `N ν² ≤ c²`.

Proof plan.
* `pn_cap_of_segments`: for `j`, put `(r, i) = finProdFinEquiv.symm j`; `a_j² ≤ Σ_{r'} a(finProdFinEquiv (r', i))² = ν`
  (`Finset.single_le_sum` with `sq_nonneg`, `Equiv.apply_symm_apply`). Sum: `Fintype.sum_equiv finProdFinEquiv`
  (`Σ_j f j = Σ_{p : Fin 4 × Fin N} f (finProdFinEquiv p)`), `Fintype.sum_prod_type`, `Finset.sum_comm` to sum over `i` outside,
  `hseg`, `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`.
* `pn_nu_eq`: `unfold rho2 Tdata; ring` (or `norm_num; ring`).
* `pn_nu_sq_le`: write `X = 0.24 g T (1-m)`, `ν = X / D²` (`pn_nu_eq`). If `X ≤ 0`: `ν ≤ 0` (`div_nonpos_of_nonpos_of_nonneg`), so
  `ν = 0` and `N·0 ≤ c²`. If `X > 0`: `√N > 0`; `ν = X/D² ≤ X / (X √N / c) = c / √N` (`div_le_div_of_nonneg_left`), so
  `ν² ≤ c²/N` (`pow_le_pow_left₀`, `div_pow`, `Real.sq_sqrt`) and `N ν² ≤ c²` (`le_div_iff₀`).

Helper lemmas: `private` or prefix `pnSegCap_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

theorem pn_cap_of_segments (N : ℕ) (a : Fin (4 * N) → ℝ) (ν : ℝ)
    (hseg : ∀ i : Fin N, ∑ r : Fin 4, a (finProdFinEquiv (r, i)) ^ 2 = ν) :
    (∀ j, a j ^ 2 ≤ ν) ∧ ∑ j, a j ^ 2 = N * ν := by
  constructor
  · intro j
    obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [← hseg i]
    exact Finset.single_le_sum (f := fun r' : Fin 4 => a (finProdFinEquiv (r', i)) ^ 2)
      (fun r' _ => sq_nonneg _) (Finset.mem_univ r)
  · rw [← Equiv.sum_comp finProdFinEquiv (fun j => a j ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hseg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem pn_nu_eq (g T m D : ℝ) : rho2 (Tdata T) g D * (1 - m) = 0.24 * g * T * (1 - m) / D ^ 2 := by
  unfold rho2 Tdata
  ring

theorem pn_nu_sq_le (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D) (c : ℝ) (hc : 0 < c)
    (hν : 0 ≤ rho2 (Tdata T) g D * (1 - m))
    (hdepth : 0.24 * g * T * (1 - m) * √(N : ℝ) / c ≤ D ^ 2) :
    (N : ℝ) * (rho2 (Tdata T) g D * (1 - m)) ^ 2 ≤ c ^ 2 := by
  have hX : rho2 (Tdata T) g D * (1 - m) = 0.24 * g * T * (1 - m) / D ^ 2 := pn_nu_eq g T m D
  set ν := rho2 (Tdata T) g D * (1 - m) with hνdef
  have hD2 : 0 < D ^ 2 := by positivity
  have hXν : 0.24 * g * T * (1 - m) = ν * D ^ 2 := by
    rw [hX]
    field_simp
  have hdep' : 0.24 * g * T * (1 - m) * √(N : ℝ) ≤ D ^ 2 * c := (div_le_iff₀ hc).1 hdepth
  have h2 : ν * √(N : ℝ) * D ^ 2 ≤ c * D ^ 2 := by
    calc ν * √(N : ℝ) * D ^ 2 = (ν * D ^ 2) * √(N : ℝ) := by ring
      _ = 0.24 * g * T * (1 - m) * √(N : ℝ) := by rw [hXν]
      _ ≤ D ^ 2 * c := hdep'
      _ = c * D ^ 2 := by ring
  have h1 : ν * √(N : ℝ) ≤ c := le_of_mul_le_mul_right h2 hD2
  have hsq : (ν * √(N : ℝ)) ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hν (Real.sqrt_nonneg _)) h1 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  linarith [hsq]

end GwPaper.Pm
