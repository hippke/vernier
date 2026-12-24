-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SaDefs

/-!
# SaReindex: the first `4 mb` reads in blocks of four

Statement `sa_sum_blocks`: for `4 mb ≤ N` and `F : Fin N → ℝ`,
`∑_{k < 4 mb} F k = ∑_{b < mb} ∑_{a < 4} F (4 b + a)`.
Used by `SaNetFrame` (each block `b` is one network sample in an `IsNetDesign` design).

## Proof plan
1. RHS as a sum over `Fin mb × Fin 4`: `← Fintype.sum_prod_type'` (or `Finset.sum_product`).
2. `Finset.sum_nbij'` (or `Finset.sum_bij'`) with
   `i : Fin mb × Fin 4 → Fin N := fun ba => ⟨4 * ba.1 + ba.2, _⟩` (bound: `4 b + a < 4 mb ≤ N`, `omega`) and
   inverse `j : Fin N → Fin mb × Fin 4 := fun k => if h : k < 4 mb then (⟨k / 4, _⟩, ⟨k % 4, _⟩) else (default...)`
   — simpler: use `Finset.sum_bij` (no inverse needed) with injectivity by `omega` on
   `4 b + a = 4 b' + a'` with `a, a' < 4` (`Nat.div_mod` style; `omega` handles it) and surjectivity
   onto the filter: for `k < 4 mb` take `b = k / 4`, `a = k % 4` (`Nat.div_add_mod`, `Nat.div_lt_iff_lt_mul`,
   `Nat.mod_lt`), `omega`.
   Orientation: apply it as `(Finset.sum_bij ...).symm` from the RHS (domain `univ : Finset (Fin mb × Fin 4)`)
   into the LHS filter; membership `4 b + a < 4 mb` by `omega`.
   Alternative: `finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)` (`(b, a) ↦ a + n * b`) composed with
   `Fin.castLE`, and `Finset.sum_map`/`Finset.sum_equiv`.
-/

noncomputable section

open Finset

namespace GwPaper.Sg

theorem sa_sum_blocks {N mb : ℕ} (hN : 4 * mb ≤ N) (F : Fin N → ℝ) :
    ∑ k ∈ univ.filter (fun k : Fin N => (k : ℕ) < 4 * mb), F k =
      ∑ b : Fin mb, ∑ a : Fin 4, F ⟨4 * (b : ℕ) + (a : ℕ), by omega⟩ := by
  rw [← Fintype.sum_prod_type'
    (f := fun (b : Fin mb) (a : Fin 4) => F ⟨4 * (b : ℕ) + (a : ℕ), by omega⟩)]
  symm
  refine Finset.sum_bij (fun ba _ => (⟨4 * (ba.1 : ℕ) + (ba.2 : ℕ), by omega⟩ : Fin N))
    ?_ ?_ ?_ ?_
  · intro ba _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := ba.1.2
    have := ba.2.2
    omega
  · rintro ⟨b, a⟩ _ ⟨b', a'⟩ _ h
    simp only [Fin.mk.injEq] at h
    have := a.2
    have := a'.2
    have hb : (b : ℕ) = b' := by omega
    have ha : (a : ℕ) = a' := by omega
    simp [Fin.ext_iff, hb, ha]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨(⟨(k : ℕ) / 4, by omega⟩, ⟨(k : ℕ) % 4, by omega⟩), Finset.mem_univ _, ?_⟩
    apply Fin.ext
    show 4 * ((k : ℕ) / 4) + (k : ℕ) % 4 = k
    omega
  · intro ba _
    rfl

end GwPaper.Sg
