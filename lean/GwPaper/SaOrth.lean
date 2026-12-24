-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaOrth: orthogonality of the `N`-th roots of unity

Statement `sa_root_orth`: for `N > 0` and `j, j' < N`,
`∑_{k<N} e^{2πi k (j - j') / N} = N` if `j = j'` and `0` otherwise.

## Proof plan
Let `ζ = e^{2πi/N}`; `Complex.isPrimitiveRoot_exp N hN.ne' : IsPrimitiveRoot ζ N`.
1. Each summand is `(ζ ^ d) ^ k` with `d = (j : ℤ) - j'` (zpow):
   `e^{2πi k d / N} = e^{(2πi/N) · (d k)} = ζ ^ (d k)`; use `← Complex.exp_int_mul` /
   `Complex.exp_nat_mul` (`exp (n * x) = exp x ^ n`) after `congr 1; push_cast; ring`.
   Cleanest: write the summand as `(ζ ^ d) ^ (k : ℕ)` with `zpow_natCast`, `← zpow_mul`,
   `← Complex.exp_int_mul`.
2. Reindex `∑_{k : Fin N}` as `∑_{k ∈ range N}` (`Fin.sum_univ_eq_sum_range`).
3. Case `j = j'`: every summand is `exp 0 = 1` (`sub_self`, `mul_zero`, `zero_div`, `Complex.exp_zero`),
   sum `= N` (`Finset.sum_const`, `card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`, `mul_one`).
4. Case `j ≠ j'`: `x := ζ ^ d ≠ 1` because `IsPrimitiveRoot.zpow_eq_one_iff_dvd` would give `(N:ℤ) ∣ d`
   with `|d| < N`, `d ≠ 0` (`Int.eq_zero_of_abs_lt_dvd` or `omega` after `Int.emod_emod_of_dvd`;
   `Fin.ext_iff`, `Fin.is_lt`). Then `geom_sum_eq hx N`: `∑ x^k = (x^N - 1)/(x - 1)`, and
   `x ^ N = (ζ ^ N) ^ d = 1` (`← zpow_natCast`, `← zpow_mul`, `mul_comm`, `zpow_mul`,
   `IsPrimitiveRoot.pow_eq_one`, `one_zpow`), so the sum is `0`.
-/

noncomputable section

open Complex Finset

namespace GwPaper.Sg

theorem sa_root_orth (N : ℕ) (hN : 0 < N) (j j' : Fin N) :
    ∑ k : Fin N, Complex.exp (2 * (Real.pi : ℂ) * I * ((k : ℕ) : ℂ) *
        (((j : ℕ) : ℂ) - ((j' : ℕ) : ℂ)) / (N : ℂ)) =
      if j = j' then (N : ℂ) else 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * I / N)) N :=
    Complex.isPrimitiveRoot_exp N hN.ne'
  set ζ := Complex.exp (2 * Real.pi * I / N) with hζdef
  set d : ℤ := ((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ) with hd
  have hterm : ∀ k : Fin N, Complex.exp (2 * (Real.pi : ℂ) * I * ((k : ℕ) : ℂ) *
        (((j : ℕ) : ℂ) - ((j' : ℕ) : ℂ)) / (N : ℂ)) = (ζ ^ d) ^ (k : ℕ) := by
    intro k
    rw [hζdef, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    rw [hd]
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ d) ^ k) N]
  by_cases hjj : j = j'
  · subst hjj
    have : d = 0 := by simp [hd]
    rw [this]
    simp
  · rw [if_neg hjj]
    have hdne : ¬ ((N : ℤ) ∣ d) := by
      intro hdvd
      apply hjj
      have h1 := j.is_lt
      have h2 := j'.is_lt
      obtain ⟨c, hc⟩ := hdvd
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      have hc0 : c = 0 := by
        rw [hd] at hc
        have : (N : ℤ) * c < N * 1 := by
          have : ((j : ℕ) : ℤ) - j' < N := by omega
          linarith
        have : (N : ℤ) * (-1) < N * c := by
          have : -(N : ℤ) < ((j : ℕ) : ℤ) - j' := by omega
          linarith
        have a1 : c < 1 := lt_of_mul_lt_mul_left ‹(N : ℤ) * c < N * 1› hN'.le
        have a2 : -1 < c := lt_of_mul_lt_mul_left ‹(N : ℤ) * (-1) < N * c› hN'.le
        omega
      rw [hc0] at hc
      apply Fin.ext
      simp at hc
      omega
    have hx : ζ ^ d ≠ 1 := fun h => hdne ((hζ.zpow_eq_one_iff_dvd d).1 h)
    rw [geom_sum_eq hx]
    have : (ζ ^ d) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [this]
    simp

end GwPaper.Sg
