-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TaDirGeom
import GwPaper.TaDirOrth

/-!
# Ta package `TaDirParseval`: Parseval for the mid-referenced Dirichlet kernel

* `ta_geom_parseval`: `Σ_{j<n} |(1/n) Σ_{k<n} e^{2πi (x - j) k/n}|² = 1`.
* `ta_dirichlet_parseval_core` (= `TaMain.ta_dirichlet_parseval`): `Σ_{j<n} dirN n (x - j)² = 1`
  (the captured fractions of a unit tone over one period of bins sum to 1, so `ta_d4_capture` is a fraction).

## Proof plan
* `ta_geom_parseval`: `a_k := e^{2πi x k/n}/n` (`|a_k|² = 1/n²`, `Complex.normSq_eq_abs`/`Complex.abs_exp`, purely
  imaginary exponent `Complex.exp_ofReal_mul_I` style). The inner sum is `Σ_k a_k ω^{-jk}` with
  `e^{2πi(x-j)k/n} = e^{2πixk/n} e^{-2πijk/n}` (`Complex.exp_add`, `push_cast`, `ring_nf`). Write
  `normSq z = (z * conj z).re` (`Complex.mul_conj`, `Complex.normSq_eq_conj_mul_self`, or work with
  `(Complex.normSq z : ℂ) = z * conj z`), expand the product of two sums (`Finset.sum_mul_sum`), conj of exp
  (`Complex.exp_conj`, `map_sum`), exchange `Σ_j Σ_k Σ_k'` to `Σ_k Σ_k' a_k conj(a_k') Σ_j e^{2πi(k'-k)j/n}`
  (`Finset.sum_comm`), apply `ta_root_orth` (only `k = k'` survives: `Finset.sum_ite_eq`), and
  `Σ_k n |a_k|² = n · n · 1/n² = 1`. Work in `ℂ` and take `Complex.ofReal_injective` at the end (the left side is a
  real sum: `Complex.ofReal_sum`).
* core: `Finset.sum_congr rfl (fun (j : ℕ) _ => ta_dirN_sq n hn (x - (j : ℝ)))`, then `ta_geom_parseval` (the casts
  `((x - j : ℝ) : ℂ)` agree by `push_cast`).
-/

open Real Finset

namespace GwPaper.Ct

theorem ta_geom_parseval (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ j ∈ range n, Complex.normSq ((1 / (n : ℂ)) *
      ∑ k ∈ range n, Complex.exp (2 * (π : ℂ) * Complex.I * ((x - (j : ℝ) : ℝ) : ℂ) * (k : ℂ) / (n : ℂ))) = 1 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have key : ∀ j : ℕ, ((Complex.normSq ((1 / (n : ℂ)) *
      ∑ k ∈ range n, Complex.exp (2 * (π : ℂ) * Complex.I * ((x - (j : ℝ) : ℝ) : ℂ) * (k : ℂ) / (n : ℂ))) : ℝ) : ℂ)
      = (1 / (n : ℂ)) ^ 2 * ∑ k ∈ range n, ∑ k' ∈ range n,
        Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ) * ((k : ℂ) - (k' : ℂ)) / (n : ℂ)) *
        Complex.exp (2 * (π : ℂ) * Complex.I * ((k' : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ)) := by
    intro j
    rw [← Complex.mul_conj]
    simp only [map_mul, map_sum, map_div₀, map_one, map_natCast]
    simp_rw [← Complex.exp_conj]
    rw [show ∀ A B : ℂ, (1 / (n:ℂ) * A) * (1 / (n:ℂ) * B) = (1 / (n:ℂ)) ^ 2 * (A * B) from fun A B => by ring,
      Finset.sum_mul_sum]
    refine congrArg (fun t => (1 / (n:ℂ)) ^ 2 * t) ?_
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => ?_))
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine congrArg Complex.exp ?_
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => key j), ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ k ∈ range n, ∑ j ∈ range n, ∑ k' ∈ range n,
        Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ) * ((k : ℂ) - (k' : ℂ)) / (n : ℂ)) *
        Complex.exp (2 * (π : ℂ) * Complex.I * ((k' : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ))
        = (n : ℂ) := by
    intro k hk
    rw [Finset.sum_comm]
    have h3 : ∀ k' ∈ range n, ∑ j ∈ range n,
        Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ) * ((k : ℂ) - (k' : ℂ)) / (n : ℂ)) *
        Complex.exp (2 * (π : ℂ) * Complex.I * ((k' : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ))
        = if k' = k then (n : ℂ) else 0 := by
      intro k' hk'
      rw [← Finset.mul_sum, ta_root_orth n hn k' k (Finset.mem_range.mp hk') (Finset.mem_range.mp hk)]
      by_cases h : k' = k
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' (range n) k (fun _ => (n : ℂ))]
    simp [hk]
  rw [Finset.sum_congr rfl h2]
  simp
  field_simp

theorem ta_dirichlet_parseval_core (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ j ∈ range n, dirN n (x - j) ^ 2 = 1 := by
  exact (Finset.sum_congr rfl (fun (j : ℕ) _ => ta_dirN_sq n hn (x - (j : ℝ)))).trans (ta_geom_parseval n hn x)

end GwPaper.Ct
