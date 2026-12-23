-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.SpineChainSum
import GwExponent.Algebra.SpineChainSpan
import GwExponent.Algebra.SpineConj
import GwExponent.Algebra.SpineBlocks

/-!
# (N) implies (N_opt); one chain per shape gives an all-chain decomposition (package `NuFeas`)

Source: NORMN.md Thm 1 proof "(Feasibility.)": by MLS Lemma 3.2, `T_{πc} = π_* T_c`, so
`∑_{c ∈ orbit(σ)} T_c` and `|orb σ| T_{c_σ}` have the same symmetrisation; `t_σ := |orb σ| T_{c_σ}` is feasible with
`∑_σ ‖t_σ‖ = ∑_c ‖T_c‖`. Hence MLS's (N) implies (N_opt), and the new theorem contains Spine's Thm 4.3.

Statements.
* `nu_feas_own`: `OwnDecomp C j d P_j (∑_c ‖T_c‖)` (multilinear output, `1 ≤ d`, `2 · 3^d ≤ j`).
* `nu_feas_scale`: Spine's (N) `∑_c ‖T_c‖ ≤ N ‖P_j‖` (for `P_j ≠ 0`) gives `OwnDecomp … (N √(j!) σ)`.
* `nu_ownDecomp_mono`: `OwnDecomp` is monotone in the cost bound.
* `nu_own_to_all`: `OwnDecomp C j d P N → AllDecomp C j d P N` (put `t_c = t_σ` on the canonical chain, `0` elsewhere).

Proof plan.
* `nu_feas_own`: `t σ := (#{c ∈ chains j d | shapeOf c = σ} : ℝ) * chainTerm C (canonChain j σ)`.
  Membership: `σ = shapeOf c0` for some chain (`Finset.mem_image`); `canonChain_mem`, `chains_length` (`σ ≠ []`),
  `canonChain j σ = iseg j σ_1 :: canonChain j σ.tail`; `chainTerm_inSpan` with `chain_sets_two` (`2 ≤ card`), and
  `InSpan` is closed under scalar multiples (scale `Q`).
  Identity: `P = symT P` (`nu_polTensor_eq_walshT`, `nu_symT_walshT`), `P = ∑_c T_c` (`chain_sum`), `symT` of a sum
  (`nu_symT_finsum`); for each chain `c`, `chain_conj` gives `π` with `c = permChain π (canonChain j (shapeOf c))`,
  so `T_c = T_{canon} ∘ (· ∘ π)` (`chainTerm_perm`) and `symT T_c = symT T_{canon}` (`nu_symT_comp_perm`); group the
  chain sum by shape (`Finset.sum_fiberwise_of_maps_to` / `Finset.sum_image'` with `shapeOf`), `Finset.sum_const`.
  Cost: `‖t σ‖ = # · ‖T_canon σ‖` (`nu_tNorm_smul`), `‖T_c‖ = ‖T_canon (shape c)‖` (`tNorm_comp_perm`), regroup.
* `nu_feas_scale`: if `P_j = 0`, `t = 0` (`symT 0 = 0`, `tNorm 0 = 0`: unfold, `Real.sqrt_zero`); else
  `nu_feas_own` + `nu_ownDecomp_mono` with `N ‖P_j‖ ≤ N √(j!) σ` (`nu_polTensor_eq_walshT`, `nu_tNorm_walshT_le`,
  `1 ≤ j` from `2 · 3^d ≤ j`).
* `nu_own_to_all`: `t' c := if c = canonChain j (shapeOf c) then t (shapeOf c) else 0`; `canonChain_mem`,
  `shapeOf_canonChain`; the chain sum of `t'` equals the shape sum of `t` (`Finset.sum_image` of `canonChain j` on
  `shapes j d`, injective by `shapeOf_canonChain`; other chains contribute `0`: `Finset.sum_subset`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaling a tensor by a constant keeps it in `InSpan U t A` (the row-independence witnesses are scaled too). -/
private theorem inSpan_smul_gen {j : ℕ} (U : ℕ → Finset (Fin j) → (Fin j → ι) → ℝ) (t : ℕ)
    (A : Finset (Fin j)) (k : ℝ) {T : (Fin j → ι) → ℝ} (hT : InSpan U t A T) :
    InSpan U t A (fun w => k * T w) := by
  obtain ⟨Q, hQ, hTQ⟩ := hT
  refine ⟨fun h w => k * Q h w, fun h w w' hw => ?_, fun w => ?_⟩
  · simp only [hQ h w w' hw]
  · simp only [hTQ w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

/-- A constant factor pulls out of the row symmetrisation. -/
private theorem symT_smul_gen {j : ℕ} (k : ℝ) (T : (Fin j → ι) → ℝ) (w : Fin j → ι) :
    symT (fun w' => k * T w') w = k * symT T w := by
  unfold symT
  simp only [← Finset.mul_sum]
  ring

/-- The zero tensor has norm zero. -/
private theorem tNorm_zero_fn {j : ℕ} : tNorm (0 : (Fin j → ι) → ℝ) = 0 := by
  simp [tNorm, tNormSq]

/-- Every chain is a row permutation of the canonical chain of its shape. -/
private theorem chainTerm_eq_perm {j d : ℕ} (C : Circuit ι) {c : List (Finset (Fin j))}
    (hc : c ∈ chains j d) :
    ∃ π : Equiv.Perm (Fin j), chainTerm C c = fun w => chainTerm C (canonChain j (shapeOf c)) (w ∘ π) := by
  obtain ⟨π, hπ⟩ := chain_conj hc
  refine ⟨π, funext fun w => ?_⟩
  conv_lhs => rw [hπ]
  exact chainTerm_perm C π _ w

/-- A chain and its canonical chain have the same row symmetrisation. -/
private theorem symT_chainTerm_canon {j d : ℕ} (C : Circuit ι) {c : List (Finset (Fin j))}
    (hc : c ∈ chains j d) :
    symT (chainTerm C c) = symT (chainTerm C (canonChain j (shapeOf c))) := by
  obtain ⟨π, hπ⟩ := chainTerm_eq_perm C hc
  rw [hπ, nu_symT_comp_perm]

/-- A chain and its canonical chain have the same coefficient norm. -/
private theorem tNorm_chainTerm_canon {j d : ℕ} (C : Circuit ι) {c : List (Finset (Fin j))}
    (hc : c ∈ chains j d) :
    tNorm (chainTerm C c) = tNorm (chainTerm C (canonChain j (shapeOf c))) := by
  obtain ⟨π, hπ⟩ := chainTerm_eq_perm C hc
  rw [hπ, tNorm_comp_perm]

/-- Every chain has a realised shape. -/
private theorem shapeOf_mem_shapes {j d : ℕ} {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    shapeOf c ∈ shapes j d :=
  Finset.mem_image_of_mem _ hc

/-- The canonical chain of a realised shape is a chain. -/
private theorem canonChain_mem_of_shapes {j d : ℕ} {σ : List ℕ} (hσ : σ ∈ shapes j d) :
    canonChain j σ ∈ chains j d := by
  rw [shapes, Finset.mem_image] at hσ
  obtain ⟨c0, hc0, rfl⟩ := hσ
  exact canonChain_mem hc0

/-- The canonical chain of a realised shape has that shape. -/
private theorem shapeOf_canonChain_of_shapes {j d : ℕ} {σ : List ℕ} (hσ : σ ∈ shapes j d) :
    shapeOf (canonChain j σ) = σ := by
  rw [shapes, Finset.mem_image] at hσ
  obtain ⟨c0, hc0, rfl⟩ := hσ
  exact shapeOf_canonChain hc0

/-- Grouping the chains by shape: the symmetrised chain sum is the shape sum of canonical terms,
each weighted by the number of chains of that shape. -/
private theorem symT_chain_fiber {j d : ℕ} (C : Circuit ι) (w : Fin j → ι) :
    ∑ c ∈ chains j d, symT (chainTerm C c) w
      = ∑ σ ∈ shapes j d, (((chains j d).filter (fun c => shapeOf c = σ)).card : ℝ)
          * symT (chainTerm C (canonChain j σ)) w := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := chains j d) (t := shapes j d) (g := shapeOf)
    (fun c hc => shapeOf_mem_shapes hc)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfib : ∀ c ∈ (chains j d).filter (fun c => shapeOf c = σ),
      symT (chainTerm C c) w = symT (chainTerm C (canonChain j σ)) w := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [symT_chainTerm_canon C hc.1, hc.2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]

/-- The canonical coefficient tensor of shape `σ`: the number of chains of shape `σ` times the
chain term of the canonical chain `canonChain j σ`. -/
private noncomputable def canonCoeff (C : Circuit ι) (j d : ℕ) (σ : List ℕ) : (Fin j → ι) → ℝ :=
  fun w => (((chains j d).filter (fun c => shapeOf c = σ)).card : ℝ) * chainTerm C (canonChain j σ) w

/-- The canonical coefficient tensor lies in the own space of its canonical chain. -/
private theorem canonCoeff_ownSpace {j d : ℕ} (C : Circuit ι) (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    {σ : List ℕ} (hσ : σ ∈ shapes j d) : ownSpace C (canonChain j σ) (canonCoeff C j d σ) := by
  have hc := canonChain_mem_of_shapes hσ
  have hne : canonChain j σ ≠ [] := by
    intro h
    have hlen := chains_length hc
    rw [h] at hlen
    simp at hlen
    omega
  obtain ⟨S, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hS : S ∈ canonChain j σ := by
    rw [hcons]
    exact List.mem_cons_self
  have h2 : 2 ≤ S.card := chain_sets_two hc hj S hS
  unfold ownSpace canonCoeff
  rw [hcons]
  exact inSpan_smul_gen _ _ _ _ (chainTerm_inSpan C h2 rest)

/-- Reindexing a sum over all chains through their canonical chains: one term per realised shape. -/
private theorem sum_canon_reindex {M : Type*} [AddCommMonoid M] (j d : ℕ) (g : List ℕ → M) :
    ∑ c ∈ chains j d, (if c = canonChain j (shapeOf c) then g (shapeOf c) else 0)
      = ∑ σ ∈ shapes j d, g σ := by
  have hfilt : (chains j d).filter (fun c => c = canonChain j (shapeOf c))
      = (shapes j d).image (canonChain j) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hc, hcan⟩
      exact ⟨shapeOf c, shapeOf_mem_shapes hc, hcan.symm⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨canonChain_mem_of_shapes hσ, by rw [shapeOf_canonChain_of_shapes hσ]⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_image]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [shapeOf_canonChain_of_shapes hσ]
  · intro σ hσ σ' hσ' h
    have h' := congrArg (shapeOf (j := j)) h
    rwa [shapeOf_canonChain_of_shapes hσ, shapeOf_canonChain_of_shapes hσ'] at h'

theorem nu_feas_own (C : Circuit ι) (hC : IsML (toPoly C)) {j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j) :
    OwnDecomp C j d (polTensor C j) (∑ c ∈ chains j d, tNorm (chainTerm C c)) := by
  have hcost : ∑ σ ∈ shapes j d, tNorm (canonCoeff C j d σ) = ∑ c ∈ chains j d, tNorm (chainTerm C c) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := chains j d) (t := shapes j d) (g := shapeOf)
      (fun c hc => shapeOf_mem_shapes hc)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfib : ∀ c ∈ (chains j d).filter (fun c => shapeOf c = σ),
        tNorm (chainTerm C c) = tNorm (chainTerm C (canonChain j σ)) := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [tNorm_chainTerm_canon C hc.1, hc.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
    unfold canonCoeff
    rw [nu_tNorm_smul, Nat.abs_cast]
  have hchain : polTensor C j = symT (fun w' => ∑ c ∈ chains j d, chainTerm C c w') := by
    have hP : polTensor C j = symT (polTensor C j) := by
      rw [nu_polTensor_eq_walshT hC j, nu_symT_walshT]
    have hfun : (fun w' => ∑ c ∈ chains j d, chainTerm C c w') = polTensor C j :=
      funext fun w' => chain_sum C hj w'
    rw [hfun]
    exact hP
  have hid : ∀ w, polTensor C j w = symT (fun w' => ∑ σ ∈ shapes j d, canonCoeff C j d σ w') w := by
    intro w
    calc polTensor C j w = symT (fun w' => ∑ c ∈ chains j d, chainTerm C c w') w := congrFun hchain w
      _ = ∑ c ∈ chains j d, symT (chainTerm C c) w := nu_symT_finsum _ _ _
      _ = ∑ σ ∈ shapes j d, (((chains j d).filter (fun c => shapeOf c = σ)).card : ℝ)
            * symT (chainTerm C (canonChain j σ)) w := symT_chain_fiber C w
      _ = ∑ σ ∈ shapes j d, symT (canonCoeff C j d σ) w :=
            Finset.sum_congr rfl fun σ _ => (symT_smul_gen _ _ _).symm
      _ = symT (fun w' => ∑ σ ∈ shapes j d, canonCoeff C j d σ w') w :=
            (nu_symT_finsum _ _ _).symm
  exact ⟨canonCoeff C j d, fun σ hσ => canonCoeff_ownSpace C hd hj hσ, hid, le_of_eq hcost⟩

theorem nu_ownDecomp_mono (C : Circuit ι) {j d : ℕ} {P : (Fin j → ι) → ℝ} {N N' : ℝ} (hNN : N ≤ N')
    (h : OwnDecomp C j d P N) : OwnDecomp C j d P N' := by
  obtain ⟨t, hmem, hP, hcost⟩ := h
  exact ⟨t, hmem, hP, le_trans hcost hNN⟩

theorem nu_feas_scale (C : Circuit ι) (hC : IsML (toPoly C)) {j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    {N : ℝ} (hN : 0 ≤ N)
    (hNorm : polTensor C j ≠ 0 → ∑ c ∈ chains j d, tNorm (chainTerm C c) ≤ N * tNorm (polTensor C j)) :
    OwnDecomp C j d (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by
  by_cases hP : polTensor C j = 0
  · refine ⟨fun _ => 0, fun σ _ => inSpan_zero _ _ _, ?_, ?_⟩
    · intro w
      simp [hP, symT]
    · show ∑ σ ∈ shapes j d, tNorm (0 : (Fin j → ι) → ℝ) ≤ _
      rw [tNorm_zero_fn, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hN (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · have h3 : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have hj1 : 1 ≤ j := by
      norm_num at h3
      omega
    have hbound : tNorm (polTensor C j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
      rw [nu_polTensor_eq_walshT hC j]
      exact nu_tNorm_walshT_le (cubeFn C) hj1
    have hle : ∑ c ∈ chains j d, tNorm (chainTerm C c)
        ≤ N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
      rw [mul_assoc]
      exact (hNorm hP).trans (mul_le_mul_of_nonneg_left hbound hN)
    exact nu_ownDecomp_mono C hle (nu_feas_own C hC hd hj)

theorem nu_own_to_all (C : Circuit ι) {j d : ℕ} {P : (Fin j → ι) → ℝ} {N : ℝ}
    (h : OwnDecomp C j d P N) : AllDecomp C j d P N := by
  obtain ⟨t, hmem, hP, hcost⟩ := h
  refine ⟨fun c => if c = canonChain j (shapeOf c) then t (shapeOf c) else 0, ?_, ?_, ?_⟩
  · intro c hc
    show ownSpace C c (if c = canonChain j (shapeOf c) then t (shapeOf c) else 0)
    by_cases hcan : c = canonChain j (shapeOf c)
    · rw [if_pos hcan]
      have h1 := hmem (shapeOf c) (shapeOf_mem_shapes hc)
      rw [← hcan] at h1
      exact h1
    · rw [if_neg hcan]
      exact inSpan_zero _ _ _
  · intro w
    have hfun : (fun w' => ∑ c ∈ chains j d,
        (if c = canonChain j (shapeOf c) then t (shapeOf c) else 0) w') = fun w' => ∑ σ ∈ shapes j d, t σ w' := by
      funext w'
      have := congrArg (fun F : (Fin j → ι) → ℝ => F w') (sum_canon_reindex (M := (Fin j → ι) → ℝ) j d t)
      rw [Finset.sum_apply, Finset.sum_apply] at this
      exact this
    rw [hfun]
    exact hP w
  · calc ∑ c ∈ chains j d, tNorm (if c = canonChain j (shapeOf c) then t (shapeOf c) else 0)
        = ∑ c ∈ chains j d, (if c = canonChain j (shapeOf c) then tNorm (t (shapeOf c)) else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs
          · rfl
          · exact tNorm_zero_fn
      _ = ∑ σ ∈ shapes j d, tNorm (t σ) := sum_canon_reindex j d (fun σ => tNorm (t σ))
      _ ≤ N := hcost

end GwExponent.Algebra
