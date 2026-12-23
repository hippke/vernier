-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdThmC
import GwExponent.Algebra.CjdPolyNorm

/-!
# Cjd: Corollary C.1 (decompositions of `det_j` into split-closed pieces), the l1 form of Conjecture D'

Statements. Pieces `Q t` (`t : T`, finite), each in a family `U t` consistent with its own rule `nx t`
(`DbarChainOK`, `CjdExtractOK`; common `m0 b kL κ`, so a common window `W`), summing to a unimodular
matching-supported polynomial on the permutation graphs (`hdec`; `c = sign`: `det_j`; nothing is assumed off the graphs).
* `cjd_corC1`: `(j!)^2 ≤ (∑_t ‖Q t‖)^2 · ∑_{k∈W} (∑_t dim U t k) · k!(j-k)!`.
  Dividing by `(j!)^2`: `1 ≤ N_0^2 ∑_{k∈W} R_k / binom(j,k)`, `N_0 = ∑_t ‖Q_t‖/‖det_j‖`, `R_k = ∑_t dim U_t k` (CONJD Cor C.1).
* `cjd_corC1_max`: if `∑_t dim U t k ≤ r` for all `k ∈ W`, then `(j!)^2 ≤ (∑_t ‖Q t‖)^2 · r · ∑_{k∈W} k!(j-k)!`,
  i.e. `r ≥ 1/(N_0^2 S_W)`, `S_W = ∑_{k∈W} 1/binom(j,k)`.
Here `‖Q‖ = Real.sqrt (∑_M Q M ^ 2)`.

Proof plan (about 90 lines).
* `cjd_corC1`: `j! = ∑_σ c σ^2` (`cjd_sq_unimod`) `= ∑_σ c σ ∑_t Q t (graph σ)` (`hdec`, `sq`) `= ∑_t ∑_σ c σ Q t (graph σ)`
  (`Finset.mul_sum`, `Finset.sum_comm`). Each inner sum `≤ |·| ≤ ‖Q t‖ · √(B t)` where
  `B t = ∑_{k∈W} dim U t k · k!(j-k)!`: `cjd_thmC (U t) (nx t) … (hc' : |c σ| ≤ 1 from hc)` gives `(·)^2 ≤ ‖Q t‖² B t`;
  `Real.abs_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`. `B t ≤ B := ∑_{k∈W} R_k k!(j-k)!` (termwise,
  `Finset.single_le_sum`, `Nat.cast_sum`) so `√(B t) ≤ √B` (`Real.sqrt_le_sqrt`). Hence `j! ≤ (∑_t ‖Q t‖) √B`;
  square (`pow_le_pow_left`, `j! ≥ 0`), `Real.sq_sqrt`, `mul_pow`.
* `cjd_corC1_max`: from `cjd_corC1`, termwise `R_k ≤ r` (`Finset.sum_le_sum`, casts), `Finset.mul_sum`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_corC1 {T : Type*} [Fintype T]
    (U : T → ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : T → Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : ∀ t, DbarChainOK (nx t) m0 b kL) (hext : ∀ t, CjdExtractOK (U t) (nx t) κ)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j)
    (Q : T → Finset (DLet j) → ℝ) (hQ : ∀ t, Q t ∈ U t j)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| = 1)
    (hdec : ∀ σ : Equiv.Perm (Fin j), ∑ t, Q t (dbarGraph σ) = c σ) :
    (Nat.factorial j : ℝ) ^ 2
      ≤ (∑ t, Real.sqrt (∑ M : Finset (DLet j), Q t M ^ 2)) ^ 2 *
        ∑ k ∈ dbarWin m0 b κ, ((∑ t, Module.finrank ℝ (U t k) : ℕ) : ℝ) *
          ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) := by
  -- `B`: the common window sum (dimensions added over all pieces).
  set B : ℝ := ∑ k ∈ dbarWin m0 b κ, ((∑ t, Module.finrank ℝ (U t k) : ℕ) : ℝ) *
    ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun k _ => by positivity)
  -- Per piece: `|∑_σ c σ Q t (graph σ)| ≤ ‖Q t‖ √B` (from `cjd_thmC` and `B_t ≤ B`).
  have hpiece : ∀ t, |∑ σ : Equiv.Perm (Fin j), c σ * Q t (dbarGraph σ)|
      ≤ Real.sqrt (∑ M : Finset (DLet j), Q t M ^ 2) * Real.sqrt B := by
    intro t
    have hthm := cjd_thmC (U t) (nx t) m0 b kL κ (hok t) (hext t) hκ1 hκ2 (Q t) (hQ t) c
      (fun σ => le_of_eq (hc σ))
    have hsumnn : 0 ≤ ∑ M : Finset (DLet j), Q t M ^ 2 :=
      Finset.sum_nonneg (fun M _ => sq_nonneg _)
    have hBt : ∑ k ∈ dbarWin m0 b κ, (Module.finrank ℝ (U t k) : ℝ) *
        ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) ≤ B := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr
        (Finset.single_le_sum (f := fun t' => Module.finrank ℝ (U t' k))
          (fun t' _ => Nat.zero_le _) (Finset.mem_univ t))
    have hsq : (∑ σ : Equiv.Perm (Fin j), c σ * Q t (dbarGraph σ)) ^ 2
        ≤ (Real.sqrt (∑ M : Finset (DLet j), Q t M ^ 2) * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsumnn, Real.sq_sqrt hB0]
      exact le_trans hthm (mul_le_mul_of_nonneg_left hBt hsumnn)
    exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- `j! = ∑_σ c σ^2 = ∑_t ∑_σ c σ Q t (graph σ)` (matching-supported decomposition).
  have hsum : (Nat.factorial j : ℝ) = ∑ t, ∑ σ : Equiv.Perm (Fin j), c σ * Q t (dbarGraph σ) := by
    calc (Nat.factorial j : ℝ) = ∑ σ : Equiv.Perm (Fin j), c σ ^ 2 :=
          (cjd_sq_unimod c hc).symm
      _ = ∑ σ : Equiv.Perm (Fin j), c σ * ∑ t, Q t (dbarGraph σ) :=
          Finset.sum_congr rfl (fun σ _ => by rw [hdec σ]; ring)
      _ = ∑ σ : Equiv.Perm (Fin j), ∑ t, c σ * Q t (dbarGraph σ) :=
          Finset.sum_congr rfl (fun σ _ => Finset.mul_sum _ _ _)
      _ = ∑ t, ∑ σ : Equiv.Perm (Fin j), c σ * Q t (dbarGraph σ) := Finset.sum_comm
  -- `j! ≤ (∑_t ‖Q t‖) √B`.
  have hle : (Nat.factorial j : ℝ) ≤ (∑ t, Real.sqrt (∑ M : Finset (DLet j), Q t M ^ 2)) * Real.sqrt B := by
    rw [hsum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun t _ => le_trans (le_abs_self _) (hpiece t))
  have hnn : (0 : ℝ) ≤ (Nat.factorial j : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hnn hle 2
  rw [mul_pow, Real.sq_sqrt hB0] at hsq
  exact hsq

theorem cjd_corC1_max {T : Type*} [Fintype T]
    (U : T → ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : T → Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : ∀ t, DbarChainOK (nx t) m0 b kL) (hext : ∀ t, CjdExtractOK (U t) (nx t) κ)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j)
    (Q : T → Finset (DLet j) → ℝ) (hQ : ∀ t, Q t ∈ U t j)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| = 1)
    (hdec : ∀ σ : Equiv.Perm (Fin j), ∑ t, Q t (dbarGraph σ) = c σ)
    (r : ℕ) (hr : ∀ k ∈ dbarWin m0 b κ, ∑ t, Module.finrank ℝ (U t k) ≤ r) :
    (Nat.factorial j : ℝ) ^ 2
      ≤ (∑ t, Real.sqrt (∑ M : Finset (DLet j), Q t M ^ 2)) ^ 2 * (r : ℝ) *
        ∑ k ∈ dbarWin m0 b κ, ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) := by
  have h1 := cjd_corC1 U nx m0 b kL κ hok hext hκ1 hκ2 Q hQ c hc hdec
  -- Termwise `R_k ≤ r` on the window, then pull `r` out of the sum.
  have hsum : ∑ k ∈ dbarWin m0 b κ, ((∑ t, Module.finrank ℝ (U t k) : ℕ) : ℝ) *
      ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ)
      ≤ ∑ k ∈ dbarWin m0 b κ, (r : ℝ) * ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr k hk)) (Nat.cast_nonneg _))
  rw [← Finset.mul_sum] at hsum
  refine le_trans h1 ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

end GwExponent.Algebra
