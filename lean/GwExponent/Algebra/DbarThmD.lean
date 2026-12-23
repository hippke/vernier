-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DbarChain
import GwExponent.Algebra.DbarGrade
import GwExponent.Algebra.DbarFlow

/-!
# Dbar: MSR Theorem D, closure as data

Statement (`dbar_thmD`): let `U k` be coefficient spaces with the closure properties of MSR Lemma 3.1
(`DbarClosureOK U nx kL`: graded, generator matching-full, transfer along `nx`), with `nx` satisfying the size
hypotheses `DbarChainOK nx m0 b kL`, and `kL ≤ κ < j`. Then
`j! ≤ ∑_{k ∈ W_κ} dim U k · k! (j-k)!`, i.e. `∑_{k ∈ W_κ} dim U k / binom(j, k) ≥ 1`,
with `W_κ = dbarWin m0 b κ` (MSR: `m0 = 8`).

Proof plan (about 80 lines).
* `cr σ = dbarCross nx κ j (dbarGraph σ)`; `hsub` from `dbarCross_sub`; `hW` from `dbarCross_mem_win`
  (`dbarGraph_card` is in `DbarGraph`; here use `|graph σ| = j`: import is via `DbarFlow`/`DbarCount`,
  `κ < j`, `j ≤ j + κ`).
* `dbar_flow`; then termwise (`Finset.sum_le_sum`, `Nat.mul_le_mul_right`) bound the number of weights at size `k`
  by `dim U k` with `dbar_grade_card_le` (`hcl.1 k`); its `hB`: a weight `β` in the image comes from `σ` with
  `|cr σ| = k`; the generator `g` (`hcl.2.1`) lies in `U j = U |graph σ|` and `g (graph σ) ≠ 0`, so
  `dbarCross_reach` (`hcl.2.2`) gives `h ∈ U |cr σ| = U k` with `h (cr σ) ≠ 0`, and `dbarBlock (cr σ) = β`.
-/

open Finset

namespace GwExponent.Algebra

variable {j : ℕ}

theorem dbar_thmD (U : ℕ → Submodule ℚ (Finset (DLet j) → ℚ))
    (nx : Finset (DLet j) → Finset (DLet j)) (m0 b kL κ : ℕ)
    (hok : DbarChainOK nx m0 b kL) (hcl : DbarClosureOK U nx kL)
    (hκ1 : kL ≤ κ) (hκ2 : κ < j) :
    Nat.factorial j ≤
      ∑ k ∈ dbarWin m0 b κ, Module.finrank ℚ (U k) * (Nat.factorial k * Nat.factorial (j - k)) := by
  -- the crossing element of each permutation graph
  have hsub : ∀ σ : Equiv.Perm (Fin j),
      dbarCross nx κ j (dbarGraph σ) ⊆ dbarGraph σ := fun σ =>
    dbarCross_sub nx m0 b kL κ hok hκ1 j (dbarGraph σ)
  have hW : ∀ σ : Equiv.Perm (Fin j),
      (dbarCross nx κ j (dbarGraph σ)).card ∈ dbarWin m0 b κ := fun σ =>
    dbarCross_mem_win nx m0 b kL κ hok hκ1 j (dbarGraph σ)
      (by rw [dbarGraph_card]; exact hκ2) (by rw [dbarGraph_card]; omega)
  have key := dbar_flow (fun σ => dbarCross nx κ j (dbarGraph σ)) hsub (dbarWin m0 b κ) hW
  refine key.trans (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_)
  -- the number of weights at size `k` is at most `dim U k`
  apply dbar_grade_card_le (U k) (hcl.1 k)
  intro β hβ
  rw [Finset.mem_image] at hβ
  obtain ⟨σ, hσ, rfl⟩ := hβ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  -- the generator of `hcl.2.1` is nonzero on every graph; transport it to the crossing element
  obtain ⟨g, hgU, hgne⟩ := hcl.2.1
  obtain ⟨h, hhU, hhne⟩ := dbarCross_reach U nx kL κ hκ1 hcl.2.2 j (dbarGraph σ) g
    (by rw [dbarGraph_card]; exact hgU) (hgne σ)
  rw [hσ] at hhU
  exact ⟨h, hhU, dbarCross nx κ j (dbarGraph σ), rfl, hhne⟩

end GwExponent.Algebra
