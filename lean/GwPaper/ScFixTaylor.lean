-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ScDefs

/-!
# Sc package `ScFixTaylor`: soundness of the Taylor loops of `exp`

For `y = n/d ≥ 0` (`d > 0`) and any start `q`:
`scTayLo n d N 0 q 0 ≤ q e^y` (partial sums of a nonnegative series, rounded down), and for `y ≤ 1`,
`N ≥ 1`: `q e^y ≤ scTayHi n d N 0 q 0` (terms rounded up, final remainder `2u_N ≥ 2 q y^N/N!
≥ q Σ_{j ≥ N} y^j/j!`).

Source: design of `GwPaper/NvDefs.lean` (`tayLo`, `tayHi`), `ScDefs.lean` header.

## Proof plan
* Unfolding: `scTayLo n d (N+1) i u acc = scTayLo n d N (i+1) (u*n/(d*(i+1))) (acc+u)` by `rfl`
  (same for `scTayHi`); base cases `rfl`.
* Lower invariant (induction on `N`, generalizing `i u acc`): if `(u:ℝ) ≤ q y^i/i!` and
  `(acc:ℝ) ≤ q Σ_{j<i} y^j/j!` then `(scTayLo n d N i u acc : ℝ) ≤ q Σ_{j<i+N} y^j/j!`.
  Step: `((u*n/(d*(i+1)) : ℕ) : ℝ) ≤ u n/(d(i+1)) ≤ q y^{i+1}/(i+1)!` (`Nat.cast_div_le`, `pow_succ`,
  `Nat.factorial_succ`). Then `Σ_{j<N} y^j/j! ≤ e^y` (`Real.sum_le_exp_of_nonneg` or the
  `ScChiTail` argument; here re-prove via `sum_le_hasSum` of `NormedSpace.expSeries_div_hasSum_exp`).
* Upper invariant: if `(u:ℝ) ≥ q y^i/i!` and `acc ≥ q Σ_{j<i}` then the result is
  `≥ q Σ_{j<i+N} y^j/j! + 2 q y^{i+N}/(i+N)!` (step: `(u*n/(d*(i+1)) + 1 : ℕ) ≥ u n/(d(i+1))`,
  `Nat.lt_div_mul_add`/`Nat.div_add_mod`). Remainder: for `0 ≤ y ≤ 1`, `m ≥ 1`:
  `Σ_{j ≥ m} y^j/j! ≤ 2 y^m/m!` (`y^{m+i}/(m+i)! ≤ y^m/m! · (1/2)^i` since `(m+i)! ≥ m! 2^i` for `m ≥ 1`,
  geometric sum), so `e^y = Σ_{j<m} + Σ_{j≥m} ≤ q`-scaled bound. Uses `hnd : n ≤ d` for `y ≤ 1`.
-/

open Real Finset

namespace GwPaper.Sg

private theorem sct_lo_inv (q n d : ℕ) (hd : 0 < d) :
    ∀ (N i u acc : ℕ),
      (u : ℝ) ≤ q * ((n : ℝ) / d) ^ i / (i.factorial : ℝ) →
      (acc : ℝ) ≤ q * ∑ j ∈ range i, ((n : ℝ) / d) ^ j / (j.factorial : ℝ) →
      (scTayLo n d N i u acc : ℝ) ≤ q * ∑ j ∈ range (i + N), ((n : ℝ) / d) ^ j / (j.factorial : ℝ) := by
  intro N
  induction N with
  | zero => intro i u acc _ ha; simpa [scTayLo] using ha
  | succ N ih =>
    intro i u acc hu ha
    have hstep : scTayLo n d (N + 1) i u acc = scTayLo n d N (i + 1) (u * n / (d * (i + 1))) (acc + u) := rfl
    rw [hstep]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : (((u * n / (d * (i + 1)) : ℕ)) : ℝ) ≤ q * ((n : ℝ) / d) ^ (i + 1) / ((i + 1).factorial : ℝ) := by
      refine (Nat.cast_div_le).trans ?_
      push_cast
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hfac : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (u : ℝ) * n / (d * (i + 1)) = (u : ℝ) * ((n : ℝ) / d) / (i + 1) := by field_simp
        _ ≤ (q * ((n : ℝ) / d) ^ i / (i.factorial : ℝ)) * ((n : ℝ) / d) / (i + 1) := by
            gcongr
        _ = _ := by field_simp
    have h2 : ((acc + u : ℕ) : ℝ) ≤ q * ∑ j ∈ range (i + 1), ((n : ℝ) / d) ^ j / (j.factorial : ℝ) := by
      rw [Finset.sum_range_succ, mul_add]; push_cast
      have : (u : ℝ) ≤ q * (((n : ℝ) / d) ^ i / (i.factorial : ℝ)) := by rwa [← mul_div_assoc]
      linarith
    have := ih (i + 1) _ _ h1 h2
    rwa [show i + 1 + N = i + (N + 1) by omega] at this

theorem sc_tayLo_le_exp (q n d N : ℕ) (hd : 0 < d) :
    (scTayLo n d N 0 q 0 : ℝ) ≤ q * Real.exp ((n : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := sct_lo_inv q n d hd N 0 q 0 (by simp) (by simp)
  have hy : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  have hs := Real.sum_le_exp_of_nonneg hy (0 + N)
  calc (scTayLo n d N 0 q 0 : ℝ) ≤ _ := h
    _ ≤ q * Real.exp ((n : ℝ) / d) := by
      gcongr

private theorem sct_hi_inv (q n d : ℕ) (hd : 0 < d) :
    ∀ (N i u acc : ℕ),
      q * ((n : ℝ) / d) ^ i / (i.factorial : ℝ) ≤ (u : ℝ) →
      q * ∑ j ∈ range i, ((n : ℝ) / d) ^ j / (j.factorial : ℝ) ≤ (acc : ℝ) →
      q * ∑ j ∈ range (i + N), ((n : ℝ) / d) ^ j / (j.factorial : ℝ)
        + 2 * (q * ((n : ℝ) / d) ^ (i + N) / ((i + N).factorial : ℝ)) ≤ (scTayHi n d N i u acc : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro i u acc hu ha
    simp only [add_zero]
    have : scTayHi n d 0 i u acc = acc + 2 * u := rfl
    rw [this]; push_cast; linarith
  | succ N ih =>
    intro i u acc hu ha
    have hstep : scTayHi n d (N + 1) i u acc = scTayHi n d N (i + 1) (u * n / (d * (i + 1)) + 1) (acc + u) := rfl
    rw [hstep]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : q * ((n : ℝ) / d) ^ (i + 1) / ((i + 1).factorial : ℝ) ≤ (((u * n / (d * (i + 1)) + 1 : ℕ)) : ℝ) := by
      have hlt : (u * n : ℕ) < (u * n / (d * (i + 1)) + 1) * (d * (i + 1)) := by
        have := Nat.lt_div_mul_add (a := u * n) (b := d * (i + 1)) (by positivity)
        nlinarith [this]
      have hlt' : ((u : ℝ) * n) ≤ ((u * n / (d * (i + 1)) + 1 : ℕ) : ℝ) * (d * (i + 1)) := by
        exact_mod_cast hlt.le
      rw [Nat.factorial_succ]
      push_cast
      have hfac : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast at hlt'
      have e1 : (u : ℝ) * ((n : ℝ) / d) / (i + 1) ≤ (((u * n / (d * (i + 1)) : ℕ) : ℝ) + 1) := by
        rw [div_le_iff₀ hi, mul_div_assoc', div_le_iff₀ hd']
        nlinarith [hlt']
      calc q * ((n : ℝ) / d) ^ (i + 1) / (((i : ℝ) + 1) * (i.factorial : ℝ))
          = (q * ((n : ℝ) / d) ^ i / (i.factorial : ℝ)) * ((n : ℝ) / d) / (i + 1) := by
            rw [pow_succ]; field_simp
        _ ≤ (u : ℝ) * ((n : ℝ) / d) / (i + 1) := by gcongr
        _ ≤ _ := e1
    have h2 : q * ∑ j ∈ range (i + 1), ((n : ℝ) / d) ^ j / (j.factorial : ℝ) ≤ ((acc + u : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ, mul_add]; push_cast
      have : q * (((n : ℝ) / d) ^ i / (i.factorial : ℝ)) ≤ (u : ℝ) := by rwa [← mul_div_assoc]
      linarith
    have := ih (i + 1) _ _ h1 h2
    rwa [show i + 1 + N = i + (N + 1) by omega] at this

theorem sc_exp_le_tayHi (q n d N : ℕ) (hd : 0 < d) (hN : 0 < N) (hnd : n ≤ d) :
    (q : ℝ) * Real.exp ((n : ℝ) / d) ≤ scTayHi n d N 0 q 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := sct_hi_inv q n d hd N 0 q 0 (by simp) (by simp)
  simp only [zero_add] at h
  have hy0 : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  have hy1 : (n : ℝ) / d ≤ 1 := by rw [div_le_one hd']; exact_mod_cast hnd
  have hb := Real.exp_bound (x := (n : ℝ) / d) (by rw [abs_of_nonneg hy0]; exact hy1) hN
  rw [abs_of_nonneg hy0] at hb
  have hb' := (abs_le.mp hb).2
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : ((n : ℝ) / d) ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * N)) ≤ 2 * (((n : ℝ) / d) ^ N / (N.factorial : ℝ)) := by
    have : ((N.succ : ℝ) / ((N.factorial : ℝ) * N)) ≤ 2 / (N.factorial : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hfac]
      push_cast
      nlinarith
    calc _ ≤ ((n : ℝ) / d) ^ N * (2 / (N.factorial : ℝ)) := by gcongr
      _ = _ := by ring
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have : Real.exp ((n : ℝ) / d) ≤ ∑ j ∈ range N, ((n : ℝ) / d) ^ j / (j.factorial : ℝ) + 2 * (((n : ℝ) / d) ^ N / (N.factorial : ℝ)) := by
    linarith
  calc (q : ℝ) * Real.exp ((n : ℝ) / d) ≤ q * (∑ j ∈ range N, ((n : ℝ) / d) ^ j / (j.factorial : ℝ) + 2 * (((n : ℝ) / d) ^ N / (N.factorial : ℝ))) := by gcongr
    _ = q * ∑ j ∈ range N, ((n : ℝ) / d) ^ j / (j.factorial : ℝ) + 2 * (q * ((n : ℝ) / d) ^ N / (N.factorial : ℝ)) := by ring
    _ ≤ _ := h

end GwPaper.Sg
