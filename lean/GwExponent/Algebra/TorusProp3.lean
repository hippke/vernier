-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs
import GwExponent.Algebra.NuSymT

/-!
# Prop 3 (exact blow-up exponent of a torus degeneration), abstract core (package `TorusProp3`)

Source: DEBORDER.md Prop 3 and Cor 3'. Prop 3's lower bound: every feasible decomposition `t` of `P_j(δ)` in
`V_σ(C(δ)) = λ(δ)^{⊗j} V_σ(C1)` is `λ^{⊗j} t'` with `t'` feasible for `P_j(C1)` (Sym commutes with `λ^{⊗j}`), and
`‖t_σ‖ ≥ ‖π_0 t_σ‖ = ‖π_0 t'_σ‖` (`λ^{⊗j}` is the identity on weight `0`), so the cost is `≥ c_0`.
Here the spaces are abstract predicate families `V`, `V'` with `V' ⊆ λ(δ) V` (the circuit-level identity
`V(C(δ)) = λ(δ)^{⊗j} V(C1)`, DEBORDER Lemma 1.2 at the level of spine chains, is not formalised; see the report).

Statements.
* `torus_symT_scale`: `Sym` commutes with `λ(δ)^{⊗j}`.
* `torus_scale_inv`: `λ(δ⁻¹)^{⊗j} λ(δ)^{⊗j} T = T` for `δ ≠ 0`.
* `torus_prop3_lower` (**Prop 3, lower bound**): if every feasible `t'` for `(V, P)` has `∑_σ ‖π_0 t'_σ‖ ≥ c_0`, every
  feasible `t` for `(V', λ(δ)^{⊗j} P)` has cost `∑_σ ‖t_σ‖ ≥ c_0`.
* `torus_prop3_norm`: for `0 < δ ≤ 1`, if `P` vanishes on words of weight `< q_*`, then `‖λ(δ)^{⊗j} P‖ ≤ δ^{q_*} ‖P‖`.
  (Together: `ν_{C(δ)} / ‖P_j(δ)‖ ≥ c_0 δ^{-q_*} / ‖P_j(C1)‖`.) The order bound `q_* ≤ j ω_max` is `torus_wt_le`.

Proof plan.
* `symT_scale`: `symT`, `scaleT`; `wt ω univ (w ∘ π) = wt ω univ w` (`Equiv.sum_comp π`), `Finset.mul_sum`, `mul_div_assoc`.
* `scale_inv`: `← mul_assoc`, `← mul_pow`, `inv_mul_cancel₀`, `one_pow`, `one_mul`.
* `prop3_lower`: apply `hc0` to `t' σ := scaleT ω δ⁻¹ (t σ)`: membership from `hVV`; identity:
  `P = scaleT δ⁻¹ (scaleT δ P)` (`torus_scale_inv`), then `hP`, `torus_symT_scale`, linearity of `scaleT` over the
  finite sum (`Finset.mul_sum`). Then termwise `‖π_0 t'_σ‖ = ‖π_0 t_σ‖` (`wtComp ω 0 (scaleT ω δ⁻¹ T) = wtComp ω 0 T`:
  on weight `0`, `δ⁻¹^0 = 1`) and `‖π_0 T‖ ≤ ‖T‖` (`Real.sqrt_le_sqrt`, termwise `ite` square `≤` square),
  `Finset.sum_le_sum`.
* `prop3_norm`: square: `(δ^{wt w} P w)² ≤ (δ^{q_*})² (P w)²` termwise: if `P w = 0` trivial, else `q_* ≤ wt w` and
  `δ^{wt w} ≤ δ^{q_*}` (`pow_le_pow_of_le_one`), `mul_pow`, `sq_le_sq'`/`pow_le_pow_left`; `Real.sqrt_le_sqrt`,
  `Real.sqrt_mul'`, `Real.sqrt_sq`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Permuting the rows of a word does not change its total weight. -/
private theorem wt_comp_perm (ω : ι → ℕ) (w : Fin j → ι) (π : Equiv.Perm (Fin j)) :
    wt ω univ (w ∘ π) = wt ω univ w := by
  simp only [wt, Function.comp]
  exact Equiv.sum_comp π (fun k => ω (w k))

theorem torus_symT_scale (ω : ι → ℕ) (δ : ℝ) (T : (Fin j → ι) → ℝ) :
    symT (scaleT ω δ T) = scaleT ω δ (symT T) := by
  funext w
  simp only [symT, scaleT, wt_comp_perm]
  rw [mul_div_assoc', Finset.mul_sum]

theorem torus_scale_inv (ω : ι → ℕ) {δ : ℝ} (hδ : δ ≠ 0) (T : (Fin j → ι) → ℝ) :
    scaleT ω δ⁻¹ (scaleT ω δ T) = T := by
  funext w
  simp only [scaleT]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ, one_pow, one_mul]

/-- `λ(δ)^{⊗j}` is additive over finite sums of tensors. -/
private theorem scaleT_sum (ω : ι → ℕ) (δ : ℝ) {Ω : Type*} (s : Finset Ω) (t : Ω → (Fin j → ι) → ℝ) :
    scaleT ω δ (fun w' => ∑ σ ∈ s, t σ w') = fun w' => ∑ σ ∈ s, scaleT ω δ (t σ) w' := by
  funext w'
  simp only [scaleT, Finset.mul_sum]

/-- The weight-`0` component is not changed by `λ(δ)^{⊗j}` (since `δ^0 = 1`). -/
private theorem wtComp_zero_scale (ω : ι → ℕ) (δ : ℝ) (T : (Fin j → ι) → ℝ) :
    wtComp ω 0 (scaleT ω δ T) = wtComp ω 0 T := by
  funext w
  simp only [wtComp, scaleT]
  split_ifs with h <;> simp [h]

/-- Taking the weight-`0` component does not increase the coefficient norm. -/
private theorem tNorm_wtComp_le (ω : ι → ℕ) (q : ℕ) (T : (Fin j → ι) → ℝ) :
    tNorm (wtComp ω q T) ≤ tNorm T := by
  unfold tNorm tNormSq
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro w _
  unfold wtComp
  split_ifs
  · exact le_rfl
  · nlinarith [sq_nonneg (T w)]

theorem torus_prop3_lower {Ω : Type*} (s : Finset Ω) (V V' : Ω → ((Fin j → ι) → ℝ) → Prop) (ω : ι → ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hVV : ∀ σ T, V' σ T → V σ (scaleT ω δ⁻¹ T)) (P : (Fin j → ι) → ℝ) {c0 : ℝ}
    (hc0 : ∀ t' : Ω → (Fin j → ι) → ℝ, (∀ σ ∈ s, V σ (t' σ)) →
      (∀ w, P w = symT (fun w' => ∑ σ ∈ s, t' σ w') w) → c0 ≤ ∑ σ ∈ s, tNorm (wtComp ω 0 (t' σ)))
    (t : Ω → (Fin j → ι) → ℝ) (ht : ∀ σ ∈ s, V' σ (t σ))
    (hP : ∀ w, scaleT ω δ P w = symT (fun w' => ∑ σ ∈ s, t σ w') w) :
    c0 ≤ ∑ σ ∈ s, tNorm (t σ) := by
  have hPfun : scaleT ω δ P = symT (fun w' => ∑ σ ∈ s, t σ w') := funext hP
  have hkey : P = symT (fun w' => ∑ σ ∈ s, scaleT ω δ⁻¹ (t σ) w') := by
    calc P = scaleT ω δ⁻¹ (scaleT ω δ P) := (torus_scale_inv ω hδ.ne' P).symm
      _ = scaleT ω δ⁻¹ (symT (fun w' => ∑ σ ∈ s, t σ w')) := by rw [hPfun]
      _ = symT (scaleT ω δ⁻¹ (fun w' => ∑ σ ∈ s, t σ w')) := (torus_symT_scale ω δ⁻¹ _).symm
      _ = symT (fun w' => ∑ σ ∈ s, scaleT ω δ⁻¹ (t σ) w') := by rw [scaleT_sum]
  have hmem : ∀ σ ∈ s, V σ (scaleT ω δ⁻¹ (t σ)) := fun σ hσ => hVV σ (t σ) (ht σ hσ)
  have h1 := hc0 (fun σ => scaleT ω δ⁻¹ (t σ)) hmem (fun w => congrFun hkey w)
  refine le_trans h1 (Finset.sum_le_sum fun σ _ => ?_)
  show tNorm (wtComp ω 0 (scaleT ω δ⁻¹ (t σ))) ≤ tNorm (t σ)
  rw [wtComp_zero_scale]
  exact tNorm_wtComp_le ω 0 (t σ)

theorem torus_prop3_norm (ω : ι → ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {qs : ℕ} (P : (Fin j → ι) → ℝ)
    (hP : ∀ w, P w ≠ 0 → qs ≤ wt ω univ w) : tNorm (scaleT ω δ P) ≤ δ ^ qs * tNorm P := by
  have hpow : 0 ≤ δ ^ qs := pow_nonneg hδ0.le qs
  have hsq : tNormSq (scaleT ω δ P) ≤ (δ ^ qs) ^ 2 * tNormSq P := by
    unfold tNormSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    unfold scaleT
    by_cases h : P w = 0
    · simp [h]
    · have hd : δ ^ wt ω univ w ≤ δ ^ qs := pow_le_pow_of_le_one hδ0.le hδ1 (hP w h)
      have hd0 : 0 ≤ δ ^ wt ω univ w := pow_nonneg hδ0.le _
      calc (δ ^ wt ω univ w * P w) ^ 2 = (δ ^ wt ω univ w) ^ 2 * (P w) ^ 2 := mul_pow _ _ _
        _ ≤ (δ ^ qs) ^ 2 * (P w) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hd 2) (sq_nonneg _)
  calc tNorm (scaleT ω δ P) = Real.sqrt (tNormSq (scaleT ω δ P)) := rfl
    _ ≤ Real.sqrt ((δ ^ qs) ^ 2 * tNormSq P) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((δ ^ qs) ^ 2) * Real.sqrt (tNormSq P) := Real.sqrt_mul (sq_nonneg _) _
    _ = δ ^ qs * tNorm P := by rw [Real.sqrt_sq hpow]; rfl

end GwExponent.Algebra
