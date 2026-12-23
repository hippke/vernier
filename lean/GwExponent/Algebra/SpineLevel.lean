-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineShape
import GwExponent.Algebra.SpineChainSum

/-!
# Chain level set at one degree (package `SpineLevel`, MLS Thm 4.2)

For a circuit with `s` gates, `d ≥ 1`, `8 · 3^d ≤ j`, `τ > 0`: one exceptional set `E` of mass
`≤ (j+1)^d d s C0 / τ` (labels: frame bound `C0 h^{2ℓ}` for `ℓ ≥ 8`) such that off `E`
`|⟨P_j, μ_θ^{⊗j}⟩| ≤ (∑_{c ∈ Ch_d(j)} ‖T_c‖) h^j τ^{d/2}`. With MLS's `N''_j = ∑_c ‖T_c‖ / ‖P_j‖` this is Thm 4.2.

Proof plan. For `σ ∈ lists d j`: if some `c ∈ chains j d` has `shapeOf c = σ`, let `E_σ` be the set of `shape_level`
for that `c` (`Classical.choose`), else `∅`. `E := (lists d j).biUnion E_σ`; mass by `card_biUnion_le_real` and
`card_lists`. Off `E`: `chain_sum` (`2 · 3^d ≤ j`) and the triangle inequality (`tEval` is linear in `T`:
`Finset.sum_comm`, `Finset.abs_sum_le_sum_abs`); for each `c`, `chain_conj` gives `π` with
`c = permChain π (canonChain j (shapeOf c))`; `chainTerm_perm`, `tEval_comp_perm`, `tNorm_comp_perm` reduce to the
canonical chain, whose shape set `E_{shapeOf c}` (`shape_mem_lists`; the chosen chain has the same shape, hence the
same canonical chain) excludes `θ`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq ι] in
/-- `tEval` is additive in the tensor: the polynomial of a finite sum of tensors is the sum of the polynomials. -/
private lemma tEval_sum_chains {j : ℕ} {β : Type*} (s : Finset β) (F : β → (Fin j → ι) → ℝ) (y : ι → ℝ) :
    tEval (fun w => ∑ c ∈ s, F c w) y = ∑ c ∈ s, tEval (F c) y := by
  unfold tEval
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- A chain term is the row permutation of the term of the chain it is a permutation of: `T_c = T_{c'} ∘ π`. -/
private lemma chainTerm_eq_canon {j : ℕ} (C : Circuit ι) {c c' : List (Finset (Fin j))}
    (π : Equiv.Perm (Fin j)) (hc : c = permChain π c') :
    chainTerm C c = fun w => chainTerm C c' (w ∘ π) := by
  subst hc
  funext w
  exact chainTerm_perm C π c' w

theorem spine_level (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ)
    (C : Circuit ι) {j d : ℕ} (hd : 1 ≤ d) (hj : 8 * 3 ^ d ≤ j) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * spineMass j d C.size C0 τ ∧
      ∀ θ ∉ E, |tEval (polTensor C j) (μ θ)| ≤
        (∑ c ∈ chains j d, tNorm (chainTerm C c)) * h ^ j * Real.sqrt τ ^ d := by
  classical
  have hj2 : 2 * 3 ^ d ≤ j := by
    have h3 : 0 ≤ 3 ^ d := Nat.zero_le _
    nlinarith
  have hC0nn : (0 : ℝ) ≤ Fintype.card Θ * (d * C.size * C0 / τ) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC0) hτ.le)
  -- per-shape exceptional sets: the chain of shape `σ` (if realised) gives one set
  have hshape : ∀ σ : List ℕ, ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (d * C.size * C0 / τ) ∧
      ((∃ c ∈ chains j d, shapeOf c = σ) → ∀ θ ∉ E,
        |tEval (chainTerm C (canonChain j σ)) (μ θ)| ≤
          tNorm (chainTerm C (canonChain j σ)) * h ^ j * Real.sqrt τ ^ d) := by
    intro σ
    by_cases hex : ∃ c ∈ chains j d, shapeOf c = σ
    · obtain ⟨c0, hc0, hσ⟩ := hex
      obtain ⟨E, hE, hbound⟩ := shape_level μ hh hμ hC0 hF hτ C hd hj c0 hc0
      refine ⟨E, hE, fun _ => ?_⟩
      rw [← hσ]
      exact hbound
    · refine ⟨∅, ?_, fun h' => absurd h' hex⟩
      rw [Finset.card_empty, Nat.cast_zero]
      exact hC0nn
  choose E hEcard hEbound using hshape
  refine ⟨(lists d j).biUnion E, ?_, ?_⟩
  · -- mass: union bound over the at most (j+1)^d shapes
    have hcard := card_biUnion_le_real (lists d j) E (fun _ => (Fintype.card Θ : ℝ) * (d * C.size * C0 / τ))
      (fun σ _ => hEcard σ)
    refine hcard.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hlist : ((lists d j).card : ℝ) ≤ ((j : ℝ) + 1) ^ d := by
      have h1 : (lists d j).card ≤ (j + 1) ^ d := card_lists d j
      exact_mod_cast h1
    calc ((lists d j).card : ℝ) * (Fintype.card Θ * (d * C.size * C0 / τ))
        ≤ (((j : ℝ) + 1) ^ d) * (Fintype.card Θ * (d * C.size * C0 / τ)) :=
          mul_le_mul_of_nonneg_right hlist hC0nn
      _ = Fintype.card Θ * spineMass j d C.size C0 τ := by
          unfold spineMass
          ring
  · -- off the exceptional set: chain sum, triangle inequality, conjugation to the canonical chain
    intro θ hθ
    have hpoly : polTensor C j = fun w => ∑ c ∈ chains j d, chainTerm C c w := by
      funext w
      exact (chain_sum C hj2 w).symm
    rw [hpoly, tEval_sum_chains (chains j d) (chainTerm C)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c hc
    obtain ⟨π, hπ⟩ := chain_conj hc
    have hsh : shapeOf c ∈ lists d j := shape_mem_lists hc
    have hθc : θ ∉ E (shapeOf c) := fun h' => hθ (Finset.mem_biUnion.mpr ⟨shapeOf c, hsh, h'⟩)
    have key := hEbound (shapeOf c) ⟨c, hc, rfl⟩ θ hθc
    rw [chainTerm_eq_canon C π hπ, tEval_comp_perm (chainTerm C (canonChain j (shapeOf c))) π,
      tNorm_comp_perm (chainTerm C (canonChain j (shapeOf c))) π]
    exact key

end GwExponent.Algebra
