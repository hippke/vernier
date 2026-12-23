-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtThm
import GwExponent.Algebra.NuFeas

/-!
# The coverage-cost theorem with H1 and chain norms (package `AdtThmML`, ADT Thm 3.3 as written)

Source: `ADT.md` Thm 3.3 (ii): "a gate whose polynomial is formally multilinear … (implied by MLS (N) for g:
`∑_c ‖T^{(j,g)}_c‖ ≤ N'' ‖P_j(p_g)‖`)".

Statements.
* `queryOK_of_ML`: `QueryOKML j0 jhi N gs o → QueryOK j0 jhi N gs o` for `24 ≤ j0` and `0 ≤ N`.
* `coverage_cost_ML`: `coverage_cost` with `QueryOKML` (H1 for the queried node, Walsh degree `≤ jhi`, MLS (N) with
  constant `N` for the chain terms of the node at every `j ∈ [j0, jhi]`).

Proof plan.
* `queryOK_of_ML`: case (i) unchanged. Case (ii): for `j ∈ Icc j0 jhi`, `dSp_spec (j ≥ 24)` gives `1 ≤ d`, `8·3^d ≤ j`
  (so `2·3^d ≤ j`); `nu_feas_scale ⟨gs, o⟩ hML hd hj hN hNorm : OwnDecomp ⟨gs,o⟩ j d (polTensor ⟨gs,o⟩ j) (N √(j!) σ)`;
  rewrite `polTensor ⟨gs,o⟩ j = walshT (cubeFn ⟨gs,o⟩) j` (`nu_polTensor_eq_walshT hML`).
* `coverage_cost_ML`: `coverage_cost` with `hQ` mapped through `queryOK_of_ML`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {R : Type*} [Fintype R]

theorem queryOK_of_ML {j0 jhi : ℕ} (hj0 : 24 ≤ j0) {N : ℝ} (hN : 0 ≤ N) (gs : List (Gate ι)) (o : Opd ι)
    (hq : QueryOKML j0 jhi N gs o) : QueryOK j0 jhi N gs o := by
  rcases hq with hlow | ⟨hML, hhigh, hnorm⟩
  · exact Or.inl hlow
  · refine Or.inr ⟨hhigh, fun j hj => ?_⟩
    have hj24 : 24 ≤ j := le_trans hj0 (Finset.mem_Icc.1 hj).1
    obtain ⟨hd, hj8⟩ := dSp_spec hj24
    have h2 : 2 * 3 ^ dSp j ≤ j := le_trans (by omega) hj8
    have hOwn := nu_feas_scale (⟨gs, o⟩ : Circuit ι) hML hd h2 hN (hnorm j hj)
    rw [nu_polTensor_eq_walshT hML j] at hOwn
    exact hOwn

/-- **ADT Thm 3.3 with H1 and MLS (N) for the queried nodes.** -/
theorem coverage_cost_ML [Nonempty Θ] (μ : Θ → ι → ℝ) {h C0 τ N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ) (hN : 0 < N)
    {j0 jhi : ℕ} (hj0 : 24 ≤ j0) (hwin : j0 ≤ jhi)
    (a : Θ → ((ι → Bool) → ℝ) → ℝ)
    (hlazy : ∀ θ f, |shift μ f θ| ≤ τ * Real.sqrt (nullVar f) → a θ f = e0Q f)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (A : R → OProg ι)
    (hQ : ∀ r, ∀ q ∈ (A r).nullQueries [], QueryOKML j0 jhi N q.1 q.2)
    {α0 α1 : ℝ} (hα0 : accProbO ρ A e0Q ≤ α0) (hα1 : eθ (fun θ => 1 - accProbO ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ ∑ r, ρ r * (((A r).nullSize : ℝ) * kappaMid C0 τ N h j0 jhi +
      (((A r).nullSize : ℝ) + Fintype.card ι) * kappaLow C0 h τ j0) := by
  exact coverage_cost μ hh hμ hC0 hF hτ hN hj0 hwin a hlazy ρ hρ0 hρ1 A
    (fun r q hq => queryOK_of_ML hj0 hN.le q.1 q.2 (hQ r q hq)) hα0 hα1

end GwExponent.Algebra
