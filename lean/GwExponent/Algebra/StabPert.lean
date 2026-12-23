-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDeriv
import GwExponent.Algebra.StabTaylor
import GwExponent.Algebra.StabHomog
import GwExponent.Algebra.StabSup
import GwExponent.Algebra.NuSymT

/-!
# First-order perturbation and the stability constant (package `StabPert`, STABLE Lemma 1.1 and Lemma 1.2)

Source: STABLE.md Lemma 1.1 (one gate, homogeneous perturbation `g ↦ g + ε g_k`, i.e. the relative perturbation of the node `(g, k)` of the
homogenised circuit), Lemma 1.2 (its effect on the degree-`j` part is `E(g, k)`), Definition of `Stab_j`.

Statements.
* `stab_pert_coeff_zero`, `stab_pert_coeff_one`: the output under `g ↦ g + ε g_k` is `p + ε · g_k Q_g + O(ε²)` exactly
  (coefficients `0` and `1` of the polynomial in `ε`).
* `stab_pert_pol`: the first-order change of the degree-`j` polarised part is `E(g, k)`.
* `stab_pert_stab`: it has norm `≤ Stab_j · √(j!) σ_0` (the defining property of the stability constant).
* `stab_plainE_eq_sum`: `P_j(v Q_v) = ∑_{k ≤ j} E(v, k)`; `stab_plainE_le`: `‖P_j(v Q_v)‖ ≤ (j+1) stabNum`.

Proof plan. `pertPoly = aeval (pertSub …) (toPoly (substC C g))` is `stab_taylor` with `u = gpoly C g`, `e = hc k (gpoly C g)`
(`pertSub` and `backSub` unfold to the two `Option.elim` maps); then `stab_subst_reconstruct` and `stab_ctx_eq_deriv`.
`stab_pert_pol`: `stab_polMap_univ_hc`, `stab_hc_hc_mul`. `stab_pert_stab`: `stab_bound_stabC`. `stab_plainE_eq_sum`:
`stab_polMap_univ_hc`, `stab_hc_mul_sum`, `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`, `stab_polMap_sum`. `stab_plainE_le`:
`nu_tNorm_finsum_le`, `stab_bound_num`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant coefficient of the perturbed output is the unperturbed output (`stab_taylor` at `ε = 0`, then
back-substitution `stab_subst_reconstruct`). -/
theorem stab_pert_coeff_zero (C : Circuit ι) (g k : ℕ) : (pertPoly C g k).coeff 0 = toPoly C := by
  have h := (stab_taylor (toPoly (substC C g)) (gpoly C g) (hc k (gpoly C g))).1
  unfold pertPoly pertSub
  exact h.trans (stab_subst_reconstruct C g)

/-- Linear coefficient of the perturbed output: `hc k g · Q_g` (`stab_taylor` and `stab_ctx_eq_deriv`). -/
theorem stab_pert_coeff_one (C : Circuit ι) (g k : ℕ) :
    (pertPoly C g k).coeff 1 = hc k (gpoly C g) * ctx C g := by
  have h := (stab_taylor (toPoly (substC C g)) (gpoly C g) (hc k (gpoly C g))).2
  unfold pertPoly pertSub
  rw [h, stab_ctx_eq_deriv]
  rfl

/-- The polarised part of the linear coefficient is `E(g, k)` (degree-`j` part of the product, `stab_hc_hc_mul`). -/
theorem stab_pert_pol (C : Circuit ι) {j : ℕ} (g k : ℕ) (hk : k ≤ j) :
    polMap j ((pertPoly C g k).coeff 1) univ = Eg C j g k := by
  unfold Eg
  rw [stab_pert_coeff_one, stab_polMap_univ_hc j (hc k (gpoly C g) * ctx C g), stab_hc_hc_mul _ _ hk]

theorem stab_pert_stab (C : Circuit ι) {j : ℕ} {g k : ℕ} (hg : g < C.size) (hk : k ≤ j)
    (hσ : 0 < nullVar (cubeFn C)) :
    tNorm (polMap j ((pertPoly C g k).coeff 1) univ) ≤
      stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
  rw [stab_pert_pol C g k hk]
  exact (stab_bound_stabC C j hσ).1 g hg k hk

/-- `P_j(v Q_v)` is the sum over `k ≤ j` of the homogenised terms `E(v, k)`: the degree-`j` part of `v Q_v` is the
sum over antidiagonal pairs `(k, j - k)` (`stab_hc_mul_sum`), then `polMap` is additive. -/
theorem stab_plainE_eq_sum (C : Circuit ι) (j v : ℕ) :
    plainE C j v = fun w => ∑ k ∈ range (j + 1), Eg C j v k w := by
  have hsum := stab_polMap_sum j (Finset.HasAntidiagonal.antidiagonal j)
    (fun x : ℕ × ℕ => hc x.1 (gpoly C v) * hc x.2 (ctx C v))
  unfold plainE Eg
  rw [stab_polMap_univ_hc j (gpoly C v * ctx C v), stab_hc_mul_sum, hsum]
  funext w
  dsimp only
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Triangle inequality for the coefficient norm over the `j + 1` terms `E(v, k)`, each `≤ stabNum`. -/
theorem stab_plainE_le (C : Circuit ι) (j : ℕ) {v : ℕ} (hv : v < C.size) :
    tNorm (plainE C j v) ≤ ((j : ℝ) + 1) * stabNum C j := by
  rw [stab_plainE_eq_sum C j v]
  refine (nu_tNorm_finsum_le (range (j + 1)) (fun k => Eg C j v k)).trans ?_
  have h : ∀ k ∈ range (j + 1), tNorm (Eg C j v k) ≤ stabNum C j := fun k hk =>
    (stab_bound_num C j).1 v hv k (Nat.lt_succ_iff.mp (Finset.mem_range.1 hk))
  calc ∑ k ∈ range (j + 1), tNorm (Eg C j v k) ≤ ∑ k ∈ range (j + 1), stabNum C j := Finset.sum_le_sum h
    _ = ((j : ℝ) + 1) * stabNum C j := by simp [Finset.sum_const, Finset.card_range]

end GwExponent.Algebra
