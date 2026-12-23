-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs
import GwExponent.Algebra.CutOrtho

/-!
# Orthonormalising the pieces of every Tucker block

Source: LEVELSET.md Thm 4.2 proof ("Fix orthonormal bases e^(t)_i of U_t ... expand").

Statement (`lev_blk_orth`). Let `IsBlockTucker T R p C` with section-supported pieces and core
(`p t r v = 0` unless `BlkSec χ t.castSucc v`, `C i z = 0` unless `BlkSec χ (Fin.last e) z`). Then there are
`q : Fin e → Fin R → (Fin b → ι) → ℝ` and `D : (Fin e → Fin R) → (Fin b → ι) → ℝ` with
`OrthOrZero (q t)` for every `t`, the same section supports, `D k = 0` whenever some `q t (k t) = 0`, and
`IsBlockTucker T R q D`.

Plan. For each `t`, `exists_orth_factor` (CutOrtho) with `α = Fin b → ι`, `P = BlkSec χ t.castSucc`,
`u = p t`; `choose` over `t` gives `q t` and coefficients `cf t r : Fin R → ℝ` with
`p t r v = ∑_k cf t r k * q t k v`. Expand
`∏_t ∑_k cf t (i t) k q t k (w t) = ∑_{k : Fin e → Fin R} ∏_t cf t (i t) (k t) q t (k t) (w t)`
(`Finset.prod_univ_sum` / `Fintype.prod_sum`), exchange the sums over `i` and `k` (`Finset.sum_comm`),
`Finset.prod_mul_distrib`. Put `D0 k z := ∑_i (∏_t cf t (i t) (k t)) C i z` and
`D k := if ∃ t, q t (k t) = 0 then 0 else D0 k` (classical); dropped terms have a zero factor
(`Finset.prod_eq_zero`, `congrFun`). Supports: `D0 k z` is a combination of `C i z`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lev_blk_orth {e b R : ℕ} (χ : ι → Fin (e + 1) × Fin b)
    {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ}
    {p : Fin e → Fin R → (Fin b → ι) → ℝ} {C : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R p C) (hp : ∀ t r v, ¬ BlkSec χ t.castSucc v → p t r v = 0)
    (hC : ∀ i z, ¬ BlkSec χ (Fin.last e) z → C i z = 0) :
    ∃ (q : Fin e → Fin R → (Fin b → ι) → ℝ) (D : (Fin e → Fin R) → (Fin b → ι) → ℝ),
      (∀ t, OrthOrZero (q t)) ∧ (∀ t r v, ¬ BlkSec χ t.castSucc v → q t r v = 0) ∧
      (∀ k z, ¬ BlkSec χ (Fin.last e) z → D k z = 0) ∧ (∀ k, (∃ t, q t (k t) = 0) → D k = 0) ∧
      IsBlockTucker T R q D := by
  classical
  -- Step 1: orthonormalise the pieces of each Tucker block separately.
  have key : ∀ t : Fin e, ∃ qt : Fin R → (Fin b → ι) → ℝ, OrthOrZero qt ∧
      (∀ r v, ¬ BlkSec χ t.castSucc v → qt r v = 0) ∧
      ∀ r, ∃ cf : Fin R → ℝ, ∀ v, p t r v = ∑ k, cf k * qt k v := by
    intro t
    obtain ⟨g, h1, h2, h3, h4⟩ :=
      exists_orth_factor (BlkSec χ t.castSucc) (p t) (fun r v hv => hp t r v hv)
    exact ⟨g, ⟨h1, h2⟩, h3, h4⟩
  choose q hqo hqs hqspan using key
  choose cf hcf using hqspan
  -- Step 2: the expansion of the product of the pieces (over the choice `i` of pieces).
  have hprod : ∀ (i : Fin e → Fin R) (w : Fin e → Fin b → ι),
      ∏ t, p t (i t) (w t) = ∑ k : Fin e → Fin R, (∏ t, cf t (i t) (k t)) * ∏ t, q t (k t) (w t) := by
    intro i w
    rw [Finset.prod_congr rfl fun t _ => hcf t (i t) (w t), Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib]
  -- Step 3: the new core `D0` and the coefficient identity for `T`.
  obtain ⟨D0, hD0⟩ : ∃ D0 : (Fin e → Fin R) → (Fin b → ι) → ℝ,
      ∀ k z, D0 k z = ∑ i, (∏ t, cf t (i t) (k t)) * C i z :=
    ⟨fun k z => ∑ i, (∏ t, cf t (i t) (k t)) * C i z, fun k z => rfl⟩
  have hexp : ∀ w z, T w z = ∑ k, (∏ t, q t (k t) (w t)) * D0 k z := by
    intro w z
    have hT := hTk
    unfold IsBlockTucker at hT
    rw [hT w z]
    simp_rw [hprod, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Step 4: drop the terms whose factor `q t (k t)` vanishes (the product is then `0` anyway).
  obtain ⟨D, hD⟩ : ∃ D : (Fin e → Fin R) → (Fin b → ι) → ℝ,
      ∀ k z, D k z = if (∃ t, q t (k t) = 0) then 0 else D0 k z :=
    ⟨fun k z => if (∃ t, q t (k t) = 0) then 0 else D0 k z, fun k z => rfl⟩
  refine ⟨q, D, hqo, hqs, ?_, ?_, ?_⟩
  · -- support of the new core
    intro k z hz
    rw [hD k z, hD0]
    split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun i _ => by rw [hC i z hz, mul_zero]
  · intro k h
    funext z
    rw [hD k z, if_pos h]
    rfl
  · unfold IsBlockTucker
    intro w z
    rw [hexp w z]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD k z]
    by_cases h : ∃ t, q t (k t) = 0
    · obtain ⟨t, ht⟩ := h
      have hz : ∏ s, q s (k s) (w s) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
      rw [if_pos ⟨t, ht⟩, hz, zero_mul, zero_mul]
    · rw [if_neg h]

end GwExponent.Algebra
