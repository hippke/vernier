-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaOrth

/-!
# SaParseval: Parseval for the `N`-point DFT

Statements:
* `sa_dft_conj_kernel`: `e^{-2πi k j/N} · conj(e^{-2πi k j'/N}) = e^{2πi k (j' - j)/N}`.
* `sa_parseval`: `∑_{k<N} |saDft N u k|² = N ∑_{j<N} |u_j|²` for `N > 0`.
Source: standard; uses `SaOrth.sa_root_orth`.

## Proof plan
* `sa_dft_conj_kernel`: `← Complex.exp_conj` (`conj (exp z) = exp (conj z)`), `map_neg`, `map_div₀`,
  `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`, `map_natCast`, `map_ofNat`; then `← Complex.exp_add`,
  `congr 1`, `ring`.
* `sa_parseval`: work in `ℂ` (`Complex.ofReal_injective`; `push_cast`; `Complex.normSq_eq_conj_mul_self`
  or `Complex.mul_conj : z * conj z = normSq z`).
  1. `(normSq (∑_j a_{kj} u_j) : ℂ) = (∑_j a_{kj} u_j) * conj(∑_{j'} a_{kj'} u_{j'})
     = ∑_j ∑_{j'} u_j conj(u_{j'}) (a_{kj} conj a_{kj'})` (`map_sum`, `map_mul`, `Finset.sum_mul_sum`,
     `ring_nf` inside `Finset.sum_congr`).
  2. Sum over `k` and swap: `Finset.sum_comm` (twice), `← Finset.mul_sum`.
  3. `sa_dft_conj_kernel` and `sa_root_orth N hN j' j`: inner `∑_k = N δ_{j' j}`.
  4. `Finset.sum_ite_eq` / `Finset.sum_ite_eq'`: `∑_j u_j conj(u_j) N = N ∑_j normSq u_j`
     (`Complex.mul_conj`, `Finset.mul_sum`).
  The result is an equality of real numbers; finish with `exact_mod_cast` from the complex identity.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace GwPaper.Sg

theorem sa_dft_conj_kernel (N k : ℕ) (j j' : ℕ) :
    Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (j : ℂ) / (N : ℂ))) *
        conj (Complex.exp (-(2 * (Real.pi : ℂ) * I * (k : ℂ) * (j' : ℂ) / (N : ℂ)))) =
      Complex.exp (2 * (Real.pi : ℂ) * I * (k : ℂ) * ((j' : ℂ) - (j : ℂ)) / (N : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_ofNat]
  ring

theorem sa_parseval (N : ℕ) (hN : 0 < N) (u : Fin N → ℂ) :
    ∑ k : Fin N, Complex.normSq (saDft N u k) = (N : ℝ) * ∑ j, Complex.normSq (u j) := by
  apply Complex.ofReal_injective
  push_cast
  set a : Fin N → Fin N → ℂ := fun k j =>
    Complex.exp (-(2 * (Real.pi : ℂ) * I * ((k : ℕ) : ℂ) * ((j : ℕ) : ℂ) / (N : ℂ))) with ha
  have h1 : ∀ k : Fin N, ((Complex.normSq (saDft N u k) : ℝ) : ℂ) =
      ∑ j : Fin N, ∑ j' : Fin N, (u j * conj (u j')) * (a k j * conj (a k j')) := by
    intro k
    rw [← Complex.mul_conj]
    have : saDft N u k = ∑ j : Fin N, a k j * u j := rfl
    rw [this, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul]
    ring
  have h2 : ∀ j j' : Fin N, ∑ k : Fin N, (a k j * conj (a k j')) =
      if j' = j then (N : ℂ) else 0 := by
    intro j j'
    rw [← sa_root_orth N hN j' j]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact sa_dft_conj_kernel N k j j'
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ j : Fin N, ∑ k : Fin N, ∑ j' : Fin N, (u j * conj (u j')) * (a k j * conj (a k j')) =
      (N : ℂ) * ((Complex.normSq (u j) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h2]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [← Complex.mul_conj]
    ring
  simp_rw [h3]
  rw [Finset.mul_sum]

end GwPaper.Sg
