-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SrSetSub

/-!
# The split rank is at most a binomial coefficient (package `SrCap`)

Source: BLOCKSYS.md sect. 2 (finiteness of `sr`); vacuity guard: the closure lives in the symmetric distinct-letter
tensors, whose dimension at size `k` is `C(n, k)` (`n = |ι|`), so `sr_δ ≤ max_{8 ≤ k ≤ jhi} C(n, k)` for every rule
and every `f`. (The headline lower bound `n^{2-ε}/K` is far below `C(n, 8)`, so it is not contradictory.)

Statements.
* `finrank_setSub_le`: `finrank (setSub k) ≤ C(|ι|, k)`.
* `srDim_le_choose`: `srDim δ b jhi (walshT f) ≤ max_{k ∈ [8, jhi]} C(|ι|, k)`.

Proof plan.
* `finrank_setSub_le`: `setSub k ≤ LinearMap.range L` with `L : (↥(powersetCard k univ) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ)`,
  `L g w := if inj w then (if h : img w ∈ powersetCard k univ then g ⟨img w, h⟩ else 0) else 0` (linear by `split_ifs`;
  build with `LinearMap.pi` of `LinearMap.proj`, or as a structure with `map_add'`/`map_smul'` by `funext; split_ifs;
  simp`). For `x` with `SetForm x g`, `x = L (fun S => g S)` (on injective words `img w` has card `k`:
  `Finset.card_image_of_injective`, `card_fin`). Then `Submodule.finrank_mono` and `LinearMap.finrank_range_le`,
  `Module.finrank_fintype_fun_eq_card`, `Fintype.card_coe`, `Finset.card_powersetCard`, `card_univ`.
* `srDim_le_choose`: `Finset.sup_le`; for each `k`, `Submodule.finrank_mono (srClosure_le_setSub … k)` (generators
  by `walshT_setSub`), `finrank_setSub_le`, `Finset.le_sup`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An injective word of length `k` has a `k`-element letter set. -/
private lemma image_mem_powersetCard {k : ℕ} {w : Fin k → ι} (hw : Function.Injective w) :
    univ.image w ∈ powersetCard k (univ : Finset ι) := by
  rw [mem_powersetCard]
  refine ⟨subset_univ _, ?_⟩
  rw [card_image_of_injective _ hw, card_univ, Fintype.card_fin]

/-- Linear map from coefficients on the `k`-subsets to degree-`k` tensors:
`capMap g w = g (image w)` on injective words, `0` elsewhere. -/
private noncomputable def capMap (k : ℕ) :
    ((powersetCard k (univ : Finset ι)) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ) where
  toFun g w := if hw : Function.Injective w then g ⟨univ.image w, image_mem_powersetCard hw⟩ else 0
  map_add' g g' := by
    funext w
    by_cases hw : Function.Injective w <;> simp [hw]
  map_smul' c g := by
    funext w
    by_cases hw : Function.Injective w <;> simp [hw]

theorem finrank_setSub_le (k : ℕ) :
    Module.finrank ℝ (setSub (ι := ι) k) ≤ (Fintype.card ι).choose k := by
  have hle : setSub (ι := ι) k ≤ LinearMap.range (capMap (ι := ι) k) := by
    rintro x ⟨g, hg⟩
    refine ⟨fun S => g S.1, ?_⟩
    funext w
    rw [hg w]
    by_cases hw : Function.Injective w <;> simp [capMap, hw]
  calc Module.finrank ℝ (setSub (ι := ι) k)
      ≤ Module.finrank ℝ (LinearMap.range (capMap (ι := ι) k)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ ((powersetCard k (univ : Finset ι)) → ℝ) := LinearMap.finrank_range_le _
    _ = Fintype.card (powersetCard k (univ : Finset ι)) := Module.finrank_fintype_fun_eq_card ℝ
    _ = (univ : Finset ι).card.choose k := by rw [Fintype.card_coe, card_powersetCard]
    _ = (Fintype.card ι).choose k := by rw [card_univ]

theorem srDim_le_choose (δ : Finset ι → SrDatum ι) (b jhi : ℕ) (f : (ι → Bool) → ℝ) :
    srDim δ b jhi (walshT f) ≤ (Icc 8 jhi).sup (fun k => (Fintype.card ι).choose k) := by
  unfold srDim
  refine Finset.sup_le fun k hk => ?_
  have hQ : ∀ j ∈ Icc 8 jhi, walshT f j ∈ setSub j := fun j _ => walshT_setSub f j
  calc Module.finrank ℝ (srClosure δ b jhi (walshT f) k)
      ≤ Module.finrank ℝ (setSub (ι := ι) k) :=
        Submodule.finrank_mono (srClosure_le_setSub hQ k)
    _ ≤ (Fintype.card ι).choose k := finrank_setSub_le k
    _ ≤ (Icc 8 jhi).sup (fun k => (Fintype.card ι).choose k) := Finset.le_sup (f := fun k => (Fintype.card ι).choose k) hk

end GwExponent.Algebra
