-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenSpanMem
import GwExponent.Algebra.TenRowMoment

/-!
# The tensor moment bound (package `TenTensor`)

Rows `r ∈ s` with pairwise disjoint classes `C r`, row spaces `W r` of functions of `x_{C r}` (`RowDep`), row bounds
`RowBound (W r) y (e r)` with `e r ≥ 0`. Then for every tensor piece `Φ ∈ tenSpan s W` and every real `y`:
  `(E_y Φ)² ≤ (∏_{r ∈ s} (1 + e r)) · E₀ Φ²`.
(DETQ Thm T: `E_y Φ = E₀[Ψ Φ]` with `‖Ψ‖² = ∏ ‖Π_{W_r} L^{(r)}‖² = ∏ (1 + e_r)`; here proved row by row without
projections: the operator norm of a tensor product of functionals is the product of the norms.)
Source: DETQ.md sect. 1, Thm T (b). Checked numerically (`check_tensor`, 400 random pieces, also `|y| > 1`, empty
classes, unused letters: worst excess `-1e-9`).

Proof plan. Induction on `s` (`Finset.induction_on`), generalising `Φ`; all hypotheses restrict from `insert r0 s` to
`s` (`Finset.mem_insert_of_mem`, `Set.PairwiseDisjoint.subset` with `Finset.coe_subset.2 (Finset.subset_insert _ _)`).
* `s = ∅`: `tenSpan_empty_const` gives `Φ = fun _ => c`; `ten_mlExt_const` twice (`mlExt (fun _ => c^2) 0 = c^2`);
  `Finset.prod_empty`, `one_mul`, `le_refl`.
* Step `insert r0 s`, `r0 ∉ s`; put `B = C r0`, `f = pE B y Φ`, `P = ∏_{r ∈ s} (1 + e r)` (`P ≥ 1 ≥ 0`, `ten_one_le_prod`).
  1. `mlExt Φ y = mlExt f y` (`mlExt_pE`, symm).
  2. IH on `f ∈ tenSpan s W` (`pE_mem`): `(mlExt f y)² ≤ P · mlExt (f²) 0`.
  3. Pointwise, for each `x`: `f x = mlExt (tSlice B Φ x) y` (`rfl`), `tSlice B Φ x ∈ W r0` (`tSlice_mem`), so
     `ten_row_moment` gives `f x ² ≤ (1 + e r0) · mlExt ((tSlice B Φ x)²) 0 = (1 + e r0) · pE B 0 (Φ²) x`
     (`(tSlice B Φ x)² = tSlice B (Φ²) x` is `rfl` after `funext`).
  4. `ten_null_mono` and `ten_mlExt_smul`: `mlExt (f²) 0 ≤ (1 + e r0) · mlExt (pE B 0 (Φ²)) 0`, and
     `mlExt (pE B 0 (Φ²)) 0 = mlExt (Φ²) 0` (`mlExt_pE` at `y = 0`).
  5. Chain 1-4 with `mul_le_mul_of_nonneg_left` (`P ≥ 0`), `Finset.prod_insert hr0`, `ring`/`mul_comm`/`mul_assoc`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ]

/-- `ten_moment` with all hypotheses in the goal, so that `Finset.induction_on` on `s` needs no side conditions. -/
private theorem ten_moment_aux (C : κ → Finset ι) (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (y : ι → ℝ)
    (e : κ → ℝ) (s : Finset κ) :
    (s : Set κ).PairwiseDisjoint C → RowDep s C W → (∀ r ∈ s, 0 ≤ e r) → (∀ r ∈ s, RowBound (W r) y (e r)) →
    ∀ {Φ : (ι → Bool) → ℝ}, Φ ∈ tenSpan s W →
    mlExt Φ y ^ 2 ≤ (∏ r ∈ s, (1 + e r)) * mlExt (fun x => Φ x ^ 2) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ _ Φ hΦ
    obtain ⟨c, rfl⟩ := tenSpan_empty_const W hΦ
    simp [ten_mlExt_const]
  | @insert r0 s hr0 ih =>
    intro hdisj hdep he0 hrow Φ hΦ
    have hdisjS : (s : Set κ).PairwiseDisjoint C :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hdepS : RowDep s C W := fun r hr => hdep r (Finset.mem_insert_of_mem hr)
    have he0S : ∀ r ∈ s, 0 ≤ e r := fun r hr => he0 r (Finset.mem_insert_of_mem hr)
    have hrowS : ∀ r ∈ s, RowBound (W r) y (e r) := fun r hr => hrow r (Finset.mem_insert_of_mem hr)
    have hr0e : 0 ≤ e r0 := he0 r0 (Finset.mem_insert_self r0 s)
    have hrow0 : RowBound (W r0) y (e r0) := hrow r0 (Finset.mem_insert_self r0 s)
    have hPnn : 0 ≤ ∏ r ∈ s, (1 + e r) := le_trans zero_le_one (ten_one_le_prod s e he0S)
    -- step 1: the partial expectation over row r0 keeps the y-moment
    have h1 : mlExt Φ y = mlExt (pE (C r0) y Φ) y := (mlExt_pE (C r0) y Φ).symm
    -- step 2: induction hypothesis on the partial expectation
    have h2 : mlExt (pE (C r0) y Φ) y ^ 2 ≤
        (∏ r ∈ s, (1 + e r)) * mlExt (fun x => pE (C r0) y Φ x ^ 2) 0 :=
      ih hdisjS hdepS he0S hrowS (pE_mem hr0 C hdisj W hdep hΦ y)
    -- step 3: pointwise row bound on the slices
    have hpt : ∀ x, pE (C r0) y Φ x ^ 2 ≤ (1 + e r0) * pE (C r0) 0 (fun z => Φ z ^ 2) x := by
      intro x
      exact ten_row_moment hr0e hrow0 (tSlice_mem hr0 C hdisj W hdep hΦ x)
    -- step 4: integrate the pointwise bound and use the partial expectation at y = 0
    have hnull : mlExt (fun x => pE (C r0) y Φ x ^ 2) 0 ≤ (1 + e r0) * mlExt (fun x => Φ x ^ 2) 0 := by
      have hmono := ten_null_mono (f := fun x => pE (C r0) y Φ x ^ 2)
        (g := fun x => (1 + e r0) * pE (C r0) 0 (fun z => Φ z ^ 2) x) hpt
      rw [ten_mlExt_smul, mlExt_pE] at hmono
      exact hmono
    -- step 5: chain
    rw [Finset.prod_insert hr0]
    calc mlExt Φ y ^ 2 = mlExt (pE (C r0) y Φ) y ^ 2 := by rw [h1]
      _ ≤ (∏ r ∈ s, (1 + e r)) * mlExt (fun x => pE (C r0) y Φ x ^ 2) 0 := h2
      _ ≤ (∏ r ∈ s, (1 + e r)) * ((1 + e r0) * mlExt (fun x => Φ x ^ 2) 0) :=
          mul_le_mul_of_nonneg_left hnull hPnn
      _ = (1 + e r0) * (∏ r ∈ s, (1 + e r)) * mlExt (fun x => Φ x ^ 2) 0 := by ring

/-- Tensor moment bound (DETQ Thm T (b)): `(E_y Φ)² ≤ (∏_{r ∈ s} (1 + e r)) · E₀ Φ²` for `Φ ∈ tenSpan s W`. -/
theorem ten_moment (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (y : ι → ℝ) (e : κ → ℝ)
    (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    mlExt Φ y ^ 2 ≤ (∏ r ∈ s, (1 + e r)) * mlExt (fun x => Φ x ^ 2) 0 := by
  exact ten_moment_aux C W y e s hdisj hdep he0 hrow hΦ

end GwExponent.Algebra
