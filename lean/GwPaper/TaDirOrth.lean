-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Ta package `TaDirOrth`: orthogonality of the `n`-th roots of unity

* `ta_root_orth`: for `k, k' < n`, `Σ_{j<n} e^{2πi (k - k') j / n} = n` if `k = k'` and `0` otherwise.

## Proof plan
`ζ := Complex.exp (2π I (k - k')/n)`; `e^{2πi(k-k')j/n} = ζ^j` (`← Complex.exp_nat_mul`, `ring_nf`).
* `k = k'`: `ζ = exp 0 = 1`; sum `= n` (`Finset.sum_const`, `card_range`, `nsmul_eq_mul`).
* `k ≠ k'`: `ζ^n = exp (2π I (k - k')) = 1` (`Complex.exp_int_mul_two_pi_mul_I` with the integer `k - k'`,
  `push_cast`). `ζ ≠ 1`: by `Complex.exp_eq_one_iff`, `ζ = 1` gives an integer `m` with `(k - k')/n = m`, i.e.
  `k - k' = m n` in `ℤ` with `0 < |k - k'| < n`, impossible (`Int.emod_emod_of_dvd`/`Int.eq_zero_of_abs_lt_dvd`:
  `n ∣ (k - k')` and `|k - k'| < n` ⟹ `k - k' = 0`). Then `geom_sum_eq hζ n : Σ ζ^j = (ζ^n - 1)/(ζ - 1) = 0`.
  (Alternatively `IsPrimitiveRoot.geom_sum_eq_zero` after `Complex.isPrimitiveRoot_exp` and `IsPrimitiveRoot.pow_of_coprime`;
  the direct route is simpler.)
-/

open Real Finset

namespace GwPaper.Ct

theorem ta_root_orth (n : ℕ) (hn : 1 ≤ n) (k k' : ℕ) (hk : k < n) (hk' : k' < n) :
    ∑ j ∈ range n, Complex.exp (2 * (π : ℂ) * Complex.I * ((k : ℂ) - (k' : ℂ)) * (j : ℂ) / (n : ℂ)) =
      if k = k' then (n : ℂ) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * ((k : ℂ) - (k' : ℂ)) / (n : ℂ)) with hζ
  have hterm : ∀ j : ℕ, Complex.exp (2 * (π : ℂ) * Complex.I * ((k : ℂ) - (k' : ℂ)) * (j : ℂ) / (n : ℂ))
      = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with h
  · subst h
    have : ζ = 1 := by simp [hζ]
    simp [this]
  · have hzn : ζ ^ n = 1 := by
      rw [hζ, ← Complex.exp_natCast_mul]
      have := Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (k' : ℤ))
      rw [← this]
      congr 1
      push_cast
      field_simp
    have hz1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : ((k : ℂ) - (k' : ℂ)) = (m : ℂ) * n := by
        field_simp at hm
        have : (2 * (π : ℂ) * Complex.I) * ((k : ℂ) - (k' : ℂ)) =
            (2 * (π : ℂ) * Complex.I) * ((m : ℂ) * n) := by
          rw [hm]; ring
        exact mul_left_cancel₀ (by simp [hpi]) this
      have h3 : ((k : ℤ) - (k' : ℤ)) = m * (n : ℤ) := by exact_mod_cast h2
      have h4 : (n : ℤ) ∣ ((k : ℤ) - (k' : ℤ)) := ⟨m, by rw [h3]; ring⟩
      have h5 : |((k : ℤ) - (k' : ℤ))| < (n : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd h4 h5
      omega
    rw [geom_sum_eq hz1, hzn]
    simp

end GwPaper.Ct
