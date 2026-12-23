-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CjdCorC1

/-!
# Part `Cjd`: the correlation theorem for the determinant (Conjecture D' of MSR), headlines

Source: `CONJD.md` sect. 0-2, 6.

**In words.** A polynomial `Q` that lies in a family of coefficient spaces closed under the extractions of a split rule
(e.g. its own split closure) can correlate with `det_j` (or any polynomial with coefficients `±1` on the `j!`
permutation monomials) only as much as `∑_{k ∈ W_κ} dim U k / binom(j, k)` allows. Consequently a decomposition
`det_j = ∑_t Q_t` into split-closed pieces needs `max_k ∑_t dim U_t k ≥ 1/(N_0^2 S_W)` (`N_0` = l1 norm ratio).

Headline statements (all finite).
* `cjd_lemmaC2_split` (Lemma C2, fixed letter cut `(A, Aᶜ)`): `(∑_{σ : |graph σ ∩ A| = k} c σ u(graph σ ∩ A) v(graph σ \ A))^2
  ≤ k!(j-k)! ‖u‖² ‖v‖²` for `|c σ| ≤ 1`. (General masked form: `cjd_schur`.)
* `cjd_thmC` (Theorem C, in `CjdThmC`), `cjd_corC1`, `cjd_corC1_max` (Cor C.1, in `CjdCorC1`).
* `cjd_thmD_real` (remark "Q = det gives Theorem D back"): if the unimodular `P = cjdPoly c` lies in `U j`, then
  `j! ≤ ∑_{k ∈ W} dim U k · k!(j-k)!`; `cjd_thmD_det`: the case `P = det_j` (`detCoef`).

Proof plan.
* `cjd_lemmaC2_split`: `cjd_schur (fun σ => dbarGraph σ ∩ A) (fun σ => inter_subset_left) c hc k u v`, rewrite
  `dbarGraph σ \ (dbarGraph σ ∩ A) = dbarGraph σ \ A` (`Finset.sdiff_inter_self_left`).
* `cjd_thmD_real` (about 30 lines): `cjd_thmC U nx … (cjdPoly c) hP c (fun σ => (hc σ).le)`; LHS sum `= ∑ c σ^2 = j!`
  (`cjd_poly_graph`, `cjd_sq_unimod`), `‖P‖² = j!` (`cjd_poly_norm`, `cjd_sq_unimod`). So `j!^2 ≤ j! · X`, divide by
  `j! > 0` (`le_of_mul_le_mul_left`, `pow_two`), cast back to `ℕ` (`Nat.cast_le`, `push_cast`, `Nat.cast_sum`).
* `cjd_thmD_det`: `cjd_thmD_real` with `c σ = sign σ` (`|±1| = 1`: `Int.units_eq_one_or`), `funext cjd_poly_det` for `hP`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem cjd_lemmaC2_split (A : Finset (DLet j)) (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| ≤ 1)
    (k : ℕ) (u v : Finset (DLet j) → ℝ) :
    (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin j) => (dbarGraph σ ∩ A).card = k),
        c σ * u (dbarGraph σ ∩ A) * v (dbarGraph σ \ A)) ^ 2
      ≤ ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ)
          * (∑ α : Finset (DLet j), u α ^ 2) * (∑ β : Finset (DLet j), v β ^ 2) := by
  have h := cjd_schur (fun σ => dbarGraph σ ∩ A) (fun σ => Finset.inter_subset_left) c hc k u v
  simpa only [Finset.sdiff_inter_self_left] using h

theorem cjd_thmD_real (U : ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hext : CjdExtractOK U nx κ)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j)
    (c : Equiv.Perm (Fin j) → ℝ) (hc : ∀ σ, |c σ| = 1) (hP : cjdPoly c ∈ U j) :
    Nat.factorial j ≤
      ∑ k ∈ dbarWin m0 b κ, Module.finrank ℝ (U k) * (Nat.factorial k * Nat.factorial (j - k)) := by
  -- Theorem C with `Q = cjdPoly c` and `|c σ| ≤ 1`
  have hthm := cjd_thmC U nx m0 b kL κ hok hext hκ1 hκ2 (cjdPoly c) hP c (fun σ => (hc σ).le)
  -- left side: `∑_σ c σ · P(graph σ) = ∑_σ c σ² = j!`
  have hL : ∑ σ : Equiv.Perm (Fin j), c σ * cjdPoly c (dbarGraph σ) = (Nat.factorial j : ℝ) := by
    rw [← cjd_sq_unimod c hc]
    exact Finset.sum_congr rfl (fun σ _ => by rw [cjd_poly_graph, sq])
  -- norm: `‖P‖² = ∑_σ c σ² = j!`
  have hR : ∑ M : Finset (DLet j), cjdPoly c M ^ 2 = (Nat.factorial j : ℝ) := by
    rw [cjd_poly_norm, cjd_sq_unimod c hc]
  rw [hL, hR] at hthm
  have hpos : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have key : (Nat.factorial j : ℝ) * (Nat.factorial j : ℝ) ≤
      (Nat.factorial j : ℝ) * ∑ k ∈ dbarWin m0 b κ,
        (Module.finrank ℝ (U k) : ℝ) * ((Nat.factorial k * Nat.factorial (j - k) : ℕ) : ℝ) := by
    rw [← pow_two]
    exact hthm
  have h2 := le_of_mul_le_mul_left key hpos
  exact_mod_cast h2

theorem cjd_thmD_det (U : ℕ → Submodule ℝ (Finset (DLet j) → ℝ))
    (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hext : CjdExtractOK U nx κ)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j)
    (hP : (fun M : Finset (DLet j) => ((detCoef M : ℤ) : ℝ)) ∈ U j) :
    Nat.factorial j ≤
      ∑ k ∈ dbarWin m0 b κ, Module.finrank ℝ (U k) * (Nat.factorial k * Nat.factorial (j - k)) := by
  -- the sign character as a real coefficient vector, `|±1| = 1`
  have hc : ∀ σ : Equiv.Perm (Fin j),
      |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hP' : cjdPoly (fun σ : Equiv.Perm (Fin j) => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)) ∈ U j := by
    have hfun : cjdPoly (fun σ : Equiv.Perm (Fin j) => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ))
        = fun M : Finset (DLet j) => ((detCoef M : ℤ) : ℝ) := funext cjd_poly_det
    rw [hfun]
    exact hP
  exact cjd_thmD_real U nx m0 b kL κ hok hext hκ1 hκ2 _ hc hP'

end GwExponent.Algebra
