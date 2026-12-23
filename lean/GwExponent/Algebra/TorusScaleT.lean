-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusScaleRun
import GwExponent.Algebra.SpineDefs

/-!
# Lemma 1.2 for the output: `P_j(C(δ)) = λ(δ)^{⊗j} P_j(C1)`, and `p_{C(δ)} = p_{C1} ∘ λ(δ)` (package `TorusScaleT`)

Source: DEBORDER.md Lemma 1.2 ("`P_j(C(δ)) = λ(δ)^{⊗j} P_j(C1)`") and Thm 2 (a) ("`p(δ) := C1(λ(δ) x)`").
This is hypothesis (T) of Thm F for the circuit `scaleCirc C1 ω δ`. No multilinearity is needed.

Statements.
* `torus_wt_disj`: `wt ω I w = wt ω I₁ w + wt ω (I \ I₁) w` for `I₁ ⊆ I`.
* `torus_polTensor_scale`: `polTensor (scaleCirc C1 ω δ) j = scaleT ω δ (polTensor C1 j)` (every `j`, every real `δ`).
* `torus_toPoly_scale`: `toPoly (scaleCirc C1 ω δ) = aeval (fun i => C (δ^{ω_i}) * X i) (toPoly C1)`.

Proof plan.
* `wt_disj`: `wt`, `Finset.sum_sdiff` (`I₁ ⊆ I`), `add_comm`.
* `polTensor_scale`: `polTensor`, `torus_run_scale (polI j)`, then `Interp.run_map (polI j) (scVarI (polI j) ω δ) φ`
  with `φ P := fun I w => δ ^ wt ω I w * P I w`; evaluate at `univ`.
  - `hadd`: `mul_add`. `hzero`: `mul_zero`.
  - `hmul`: `rconv`; `Finset.mul_sum`; per `I₁ ∈ I.powerset` (`Finset.mem_powerset`), `torus_wt_disj`, `pow_add`, `ring`.
  - `hvar`: LHS `δ^{wt I w} polVar i I w`; RHS `rconv (polConst δ^{ω_i}) (polVar i) I w`, which is
    `δ^{ω_i} polVar i I w` (only `I₁ = ∅` contributes: `Finset.sum_eq_single ∅`, `polConst`, `Finset.sdiff_empty`).
    If `polVar i I w ≠ 0` then `I = {k}`, `w k = i` and `wt ω {k} w = ω i` (`Finset.sum_singleton`); else both `0`.
  - `hconst`: `polConst c I w ≠ 0` only for `I = ∅`, where `wt = 0` (`Finset.sum_empty`), `pow_zero`.
* `toPoly_scale`: `toPoly`, `torus_run_scale polyI`, `Interp.run_map polyI (scVarI polyI ω δ) (aeval f)` with
  `map_add`, `map_mul`, `MvPolynomial.aeval_X`, `MvPolynomial.aeval_C` (`algebraMap_eq`), `map_zero`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight is additive over a row subset: `wt I = wt I₁ + wt (I \ I₁)` for `I₁ ⊆ I`. -/
theorem torus_wt_disj {j : ℕ} (ω : ι → ℕ) {I I1 : Finset (Fin j)} (h : I1 ⊆ I) (w : Fin j → ι) :
    wt ω I w = wt ω I1 w + wt ω (I \ I1) w := by
  unfold wt
  rw [add_comm, Finset.sum_sdiff h]

/-- `polConst c` vanishes on every nonempty row set. -/
private lemma polConst_ne_empty {j : ℕ} (c : ℝ) (w : Fin j → ι) {I : Finset (Fin j)} (h : I ≠ ∅) :
    polConst c I w = 0 := by
  unfold polConst
  rw [if_neg h]

/-- `polConst c` at the empty row set is `c`. -/
private lemma polConst_empty_row {j : ℕ} (c : ℝ) (w : Fin j → ι) :
    polConst c (∅ : Finset (Fin j)) w = c := by
  unfold polConst
  rw [if_pos rfl]

/-- `polVar i` vanishes unless `I = {k}` with `w k = i`. -/
private lemma polVar_eq_zero {j : ℕ} (i : ι) (w : Fin j → ι) {I : Finset (Fin j)}
    (h : ¬ ∃ k, I = {k} ∧ w k = i) : polVar i I w = 0 := by
  unfold polVar
  rw [if_neg h]

/-- `polVar i` at the singleton `{k}` with `w k = i` is `1`. -/
private lemma polVar_single_eq {j : ℕ} (i : ι) (w : Fin j → ι) {k : Fin j} (hk : w k = i) :
    polVar i ({k} : Finset (Fin j)) w = 1 := by
  unfold polVar
  rw [if_pos ⟨k, rfl, hk⟩]

/-- Scaling the variable component: only the empty first factor of the row convolution survives. -/
private lemma scale_var {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (i : ι) (I : Finset (Fin j)) (w : Fin j → ι) :
    δ ^ wt ω I w * polVar i I w = rconv (polConst (δ ^ ω i)) (polVar i) I w := by
  by_cases h : ∃ k, I = {k} ∧ w k = i
  · obtain ⟨k, rfl, hk⟩ := h
    have hwt : wt ω ({k} : Finset (Fin j)) w = ω i := by
      unfold wt
      rw [Finset.sum_singleton, hk]
    rw [hwt, polVar_single_eq i w hk, rconv,
      Finset.sum_eq_single_of_mem (∅ : Finset (Fin j)) (Finset.empty_mem_powerset _)]
    · rw [polConst_empty_row, Finset.sdiff_empty, polVar_single_eq i w hk]
    · intro I1 _ hI1
      rw [polConst_ne_empty _ w hI1, zero_mul]
  · rw [polVar_eq_zero i w h, mul_zero, rconv]
    symm
    apply Finset.sum_eq_zero
    intro I1 _
    by_cases hI1 : I1 = ∅
    · rw [hI1, polConst_empty_row, Finset.sdiff_empty, polVar_eq_zero i w h, mul_zero]
    · rw [polConst_ne_empty _ w hI1, zero_mul]

/-- The row convolution commutes with the weight scaling (`wt I = wt I₁ + wt (I \ I₁)`). -/
private lemma scale_rconv {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (P Q : Finset (Fin j) → (Fin j → ι) → ℝ)
    (I : Finset (Fin j)) (w : Fin j → ι) :
    δ ^ wt ω I w * rconv P Q I w =
      rconv (fun I w => δ ^ wt ω I w * P I w) (fun I w => δ ^ wt ω I w * Q I w) I w := by
  unfold rconv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I1 hI1
  rw [Finset.mem_powerset] at hI1
  rw [torus_wt_disj ω hI1 w, pow_add]
  dsimp only
  ring

/-- Weight-scaling of a row-indexed tensor: `(I, w) ↦ δ^{wt I w} P I w`. -/
private noncomputable def scalePhi {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (P : Finset (Fin j) → (Fin j → ι) → ℝ) :
    Finset (Fin j) → (Fin j → ι) → ℝ :=
  fun I w => δ ^ wt ω I w * P I w

/-- `scalePhi` respects the addition of the polarised semantics. -/
private lemma scalePhi_add {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (P Q : Finset (Fin j) → (Fin j → ι) → ℝ) :
    scalePhi ω δ ((polI j).add P Q) = (scVarI (polI j) ω δ).add (scalePhi ω δ P) (scalePhi ω δ Q) := by
  funext I w
  unfold scalePhi
  exact mul_add _ _ _

/-- `scalePhi` respects the multiplication (row convolution) of the polarised semantics. -/
private lemma scalePhi_mul {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (P Q : Finset (Fin j) → (Fin j → ι) → ℝ) :
    scalePhi ω δ (rconv P Q) = rconv (scalePhi ω δ P) (scalePhi ω δ Q) := by
  funext I w
  exact scale_rconv ω δ P Q I w

/-- `scalePhi` sends the polarised variable to the scaled variable. -/
private lemma scalePhi_var {j : ℕ} (ω : ι → ℕ) (δ : ℝ) (i : ι) :
    scalePhi ω δ (polVar i : Finset (Fin j) → (Fin j → ι) → ℝ) =
      rconv (polConst (δ ^ ω i) : Finset (Fin j) → (Fin j → ι) → ℝ) (polVar i) := by
  funext I w
  exact scale_var ω δ i I w

/-- `scalePhi` fixes the polarised constants (only `I = ∅` contributes, with weight `0`). -/
private lemma scalePhi_const {j : ℕ} (ω : ι → ℕ) (δ c : ℝ) :
    scalePhi ω δ (polConst c : Finset (Fin j) → (Fin j → ι) → ℝ) = polConst c := by
  funext I w
  by_cases hI : I = ∅
  · subst hI
    have h0 : wt ω (∅ : Finset (Fin j)) w = 0 := by simp [wt]
    show δ ^ wt ω ∅ w * polConst c ∅ w = polConst c ∅ w
    rw [h0, pow_zero, one_mul]
  · show δ ^ wt ω I w * polConst c I w = polConst c I w
    rw [polConst_ne_empty c w hI, mul_zero]

/-- `scalePhi` sends the zero tensor to zero. -/
private lemma scalePhi_zero {j : ℕ} (ω : ι → ℕ) (δ : ℝ) :
    scalePhi ω δ (polI j).zero = (scVarI (polI j) ω δ).zero := by
  funext I w
  show δ ^ wt ω I w * 0 = 0
  rw [mul_zero]

/-- Lemma 1.2 for the output, polarised form: `P_j(C(δ)) = λ(δ)^{⊗j} P_j(C1)`. -/
theorem torus_polTensor_scale (C1 : Circuit ι) (ω : ι → ℕ) (δ : ℝ) (j : ℕ) :
    polTensor (scaleCirc C1 ω δ) j = scaleT ω δ (polTensor C1 j) := by
  unfold polTensor
  rw [torus_run_scale, Interp.run_map (polI j) (scVarI (polI j) ω δ) (scalePhi ω δ)
    (scalePhi_add ω δ) (scalePhi_mul ω δ) (fun i => scalePhi_var ω δ i)
    (fun c => scalePhi_const ω δ c) (scalePhi_zero ω δ) C1]
  rfl

/-- Lemma 1.2 for the formal polynomial: `p_{C(δ)} = p_{C1}(λ(δ) x)`. -/
theorem torus_toPoly_scale (C1 : Circuit ι) (ω : ι → ℕ) (δ : ℝ) :
    toPoly (scaleCirc C1 ω δ) =
      MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) (toPoly C1) := by
  have hadd : ∀ a b : MvPolynomial ι ℝ,
      MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) (a + b) =
        MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) a +
          MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) b :=
    fun a b => map_add _ a b
  have hmul : ∀ a b : MvPolynomial ι ℝ,
      MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) (a * b) =
        MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) a *
          MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i) b :=
    fun a b => map_mul _ a b
  have hvar : ∀ i : ι,
      MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i)
        (MvPolynomial.X i : MvPolynomial ι ℝ) =
        MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i :=
    fun i => MvPolynomial.aeval_X _ i
  have hconst : ∀ c : ℝ,
      MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i)
        (MvPolynomial.C c : MvPolynomial ι ℝ) = MvPolynomial.C c := by
    intro c
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  unfold toPoly
  rw [torus_run_scale, Interp.run_map polyI (scVarI polyI ω δ)
    (MvPolynomial.aeval (fun i => MvPolynomial.C (δ ^ ω i) * MvPolynomial.X i))
    hadd hmul hvar hconst (map_zero _) C1]

end GwExponent.Algebra
