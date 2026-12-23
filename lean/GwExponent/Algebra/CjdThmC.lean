-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarChain
import GwExponent.Algebra.CjdPart
import GwExponent.Algebra.CjdNormQ
import GwExponent.Algebra.CjdColBound
import GwExponent.Algebra.CjdProj
import GwExponent.Algebra.CjdCS

/-!
# Cjd: Theorem C (correlation bound), closure as data

Statement (`cjd_thmC`): let `nx` satisfy `DbarChainOK nx m0 b kL`, `kL ≤ κ < j`, let `U k` be a family consistent with
the rule (`CjdExtractOK U nx κ`), `Q ∈ U j`, and `|c σ| ≤ 1`. Then
`(∑_σ c σ Q(graph σ))^2 ≤ ‖Q‖² · ∑_{k ∈ W_κ} dim U k · k! (j-k)!`, `W_κ = dbarWin m0 b κ`.
(CONJD Thm C: `|<Q, P>|^2 ≤ c_max^2 ‖Q‖^2 ∑_{k∈W} dim U_k k!(j-k)!`, with `c_max = 1`; `<Q, P> = ∑_σ c σ Q(graph σ)`.)

Proof plan (about 80 lines).
* `hsub σ := dbarCross_sub nx m0 b kL κ hok hκ1 j (dbarGraph σ)` (this is `cjdCr`, `unfold cjdCr`).
  `hW σ := dbarCross_mem_win nx m0 b kL κ hok hκ1 j (dbarGraph σ) (by rw [dbarGraph_card]; exact hκ2) (by rw [dbarGraph_card]; omega)`.
  `hWj k hk : k ≤ j` from `dbarWin` (`mem_filter`, `mem_range`, `omega`).
* `rw [cjd_part nx κ hsub W hW hWj Q c]`.
* For `k ∈ W` put `S k = ∑_D x_D ⬝ᵥ y_D`, `A k = ∑_D x_D ⬝ᵥ x_D`, `B k = dim U k · k!(j-k)!`, with
  `x_D = cjdExt D Q`, `y_D = cjdExt D (cjdPoly c)`, `D` over `filter (|D| = j - k)`.
  `S k ^ 2 ≤ A k * B k`: `cjd_proj_bound (U k) _ x y hx (k!(j-k)!) hL`, where
  `hx`: `hext Q hQ D : x_D ∈ U (j - |D|)` and `j - (j - k) = k` (`Nat.sub_sub_self (hWj k hk)`);
  `hL u _ := cjd_col_bound nx κ hsub c hc k (hWj k hk) u`.
  `A k ≥ 0` (`Finset.sum_nonneg`, `dotProduct` of a vector with itself is a sum of squares), `B k ≥ 0` (`positivity`).
* `cjd_sum_cs W S A B …`, then `∑ A ≤ ‖Q‖²` (`cjd_normQ nx κ W hWj Q`) and `mul_le_mul_of_nonneg_right` (`∑ B ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_thmC (U : ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hext : CjdExtractOK U nx κ)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j)
    (Q : Finset (DLet j) → ℝ) (hQ : Q ∈ U j)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| ≤ 1) :
    (∑ σ : Equiv.Perm (Fin j), c σ * Q (dbarGraph σ)) ^ 2
      ≤ (∑ M : Finset (DLet j), Q M ^ 2) *
        ∑ k ∈ dbarWin m0 b κ, (Module.finrank ℝ (U k) : ℝ) *
          ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) := by
  -- window sizes are at most `κ < j`
  have hWj : ∀ k ∈ dbarWin m0 b κ, k ≤ j := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_range] at hk'
    omega
  have hsub : ∀ σ : Equiv.Perm (Fin j), cjdCr nx κ (dbarGraph σ) ⊆ dbarGraph σ :=
    fun σ => dbarCross_sub nx m0 b kL κ hok hκ1 j (dbarGraph σ)
  have hW : ∀ σ : Equiv.Perm (Fin j), (cjdCr nx κ (dbarGraph σ)).card ∈ dbarWin m0 b κ :=
    fun σ => dbarCross_mem_win nx m0 b kL κ hok hκ1 j (dbarGraph σ)
      (by rw [dbarGraph_card]; exact hκ2) (by rw [dbarGraph_card]; omega)
  rw [cjd_part nx κ hsub (dbarWin m0 b κ) hW hWj Q c]
  -- per-size quantities: cross term `S`, first factor `A`, budget `B`
  let S : ℕ → ℝ := fun k => ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
      cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D (cjdPoly c)
  let A : ℕ → ℝ := fun k => ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
      cjdExt nx κ D Q ⬝ᵥ cjdExt nx κ D Q
  let B : ℕ → ℝ := fun k => (Module.finrank ℝ (U k) : ℝ) *
      ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ)
  have hA : ∀ k ∈ dbarWin m0 b κ, 0 ≤ A k := by
    intro k _
    apply Finset.sum_nonneg
    intro D _
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hB : ∀ k ∈ dbarWin m0 b κ, 0 ≤ B k := by
    intro k _
    positivity
  have h : ∀ k ∈ dbarWin m0 b κ, S k ^ 2 ≤ A k * B k := by
    intro k hk
    have hkj : k ≤ j := hWj k hk
    have hx : ∀ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
        cjdExt nx κ D Q ∈ U k := by
      intro D hD
      have hc' : D.card = j - k := (Finset.mem_filter.mp hD).2
      have hmem := hext Q hQ D
      rw [hc', Nat.sub_sub_self hkj] at hmem
      exact hmem
    have hL : ∀ u ∈ U k,
        ∑ D ∈ univ.filter (fun D : Finset (DLet j) => D.card = j - k),
          (u ⬝ᵥ cjdExt nx κ D (cjdPoly c)) ^ 2
          ≤ ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) * (u ⬝ᵥ u) :=
      fun u _ => cjd_col_bound nx κ hsub c hc k hkj u
    exact cjd_proj_bound (U k) (univ.filter (fun D : Finset (DLet j) => D.card = j - k))
      (fun D => cjdExt nx κ D Q) (fun D => cjdExt nx κ D (cjdPoly c)) hx
      ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) hL
  have hcs := cjd_sum_cs (dbarWin m0 b κ) S A B hA hB h
  have hnorm : ∑ k ∈ dbarWin m0 b κ, A k ≤ ∑ M : Finset (DLet j), Q M ^ 2 :=
    cjd_normQ nx κ (dbarWin m0 b κ) hWj Q
  have hBnn : 0 ≤ ∑ k ∈ dbarWin m0 b κ, B k :=
    Finset.sum_nonneg (fun k hk => hB k hk)
  exact le_trans hcs (mul_le_mul_of_nonneg_right hnorm hBnn)

end GwExponent.Algebra
