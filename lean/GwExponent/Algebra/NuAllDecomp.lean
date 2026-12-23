-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuFrameMem
import GwExponent.Algebra.NuBondPerm
import GwExponent.Algebra.SpineConj

/-!
# An all-chain decomposition is an (N*) decomposition over the shape frames (package `NuAllDecomp`)

Source: NORMN.md Prop 2 (a), direction `ν_C ≤ ν^all` ("for `c = π(c_σ)`, `π^{-1}_* t_c ∈ V_{c_σ}` … cost
`≤ ∑_c ‖t_c‖`"), recast as a decomposition over the permutation-closed family `{π_* F_σ}` of NORMN Thm 3.

Statement `nu_all_decomp`: frames `Fr σ` indexed by the realised shapes, with
`ownSpace C (canonChain j σ) ⊆ V_{Fr σ}`; then `AllDecomp C j d P N → NuDecomp P Fr N 0`.

Proof plan. `obtain ⟨t, hmem, hP, hcost⟩`. For each `c ∈ chains j d` choose `π c` with
`c = permChain (π c) (canonChain j (shapeOf c))` (`chain_conj`; outside `chains` any value, e.g. via
`if h : c ∈ chains j d then Classical.choose (chain_conj h) else 1`). Put
`t' ρ π' := ∑_{c ∈ chains j d with shapeOf c = ρ.1 ∧ π c = π'} t c` and `Er = 0`.
* membership: `nu_mem_perm_iff` reduces `t c ∈ V_{π_* Fr ρ}` to `t c ∘ (· ∘ π⁻¹) ∈ V_{Fr ρ}`, which follows from
  `nu_ownSpace_perm` (with `hmem c`, rewritten along `chain_conj`) and `hFr`; sums by `nu_mem_finsum`.
* identity: `∑_ρ ∑_π' t' ρ π' = ∑_{c ∈ chains} t c` (double fibration of `chains j d` by `(shapeOf c, π c)`:
  `Finset.sum_fiberwise_of_maps_to` twice, `Finset.sum_subtype` for `ρ`; every chain's shape is in `shapes`).
  Then `hP`; `symT` identical; `+ 0` (`add_zero`).
* cost: `nu_tNorm_finsum_le` for each `t' ρ π'`, then the same regrouping; `tNorm 0 = 0 ≤ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Regrouping of a sum over `chains j d` by the fibres of `c ↦ (shapeOf c, pc c)`: summing over the realised
shapes `ρ` and all permutations `π` of the fibre sums returns the full sum over the chains. -/
private theorem allDecomp_fiber_sum {j d : ℕ} {β : Type*} [AddCommMonoid β]
    (pc : List (Finset (Fin j)) → Equiv.Perm (Fin j)) (f : List (Finset (Fin j)) → β) :
    ∑ ρ : {σ // σ ∈ shapes j d}, ∑ π : Equiv.Perm (Fin j),
        ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (ρ.1, π)), f c
      = ∑ c ∈ chains j d, f c := by
  have hmaps : ∀ c ∈ chains j d,
      (shapeOf c, pc c) ∈ shapes j d ×ˢ (univ : Finset (Equiv.Perm (Fin j))) :=
    fun c hc => Finset.mem_product.2 ⟨Finset.mem_image_of_mem shapeOf hc, Finset.mem_univ _⟩
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hmaps f)
  simp only [Finset.sum_product]
  exact Finset.sum_coe_sort (shapes j d) (fun σ => ∑ π : Equiv.Perm (Fin j),
    ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (σ, π)), f c)

theorem nu_all_decomp (C : Circuit ι) {j d : ℕ} {r : ℕ}
    (Fr : {σ // σ ∈ shapes j d} → TFrame ι j r)
    (hFr : ∀ ρ T, ownSpace C (canonChain j ρ.1) T → (Fr ρ).Mem T)
    {P : (Fin j → ι) → ℝ} {N : ℝ} (h : AllDecomp C j d P N) : NuDecomp P Fr N 0 := by
  obtain ⟨t, hmem, hP, hcost⟩ := h
  -- a permutation for each chain (arbitrary outside `chains j d`)
  have hpc0 : ∀ c : List (Finset (Fin j)), ∃ π : Equiv.Perm (Fin j),
      c ∈ chains j d → c = permChain π (canonChain j (shapeOf c)) := by
    intro c
    by_cases hc : c ∈ chains j d
    · obtain ⟨π, hπ⟩ := chain_conj hc
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨1, fun h' => absurd h' hc⟩
  choose pc hpc using hpc0
  refine ⟨fun ρ π' w => ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (ρ.1, π')), t c w,
    fun _ => 0, ?_, ?_, ?_, ?_⟩
  · -- membership of each fibre sum in the permuted frame
    intro ρ π'
    dsimp only
    rw [nu_mem_perm_iff]
    refine nu_mem_finsum (Fr ρ) _ (fun c w => t c (w ∘ π'.symm)) ?_
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcm, hsh⟩ := hc
    have h1 : shapeOf c = ρ.1 := congrArg Prod.fst hsh
    have h2 : pc c = π' := congrArg Prod.snd hsh
    have hc_eq : c = permChain π' (canonChain j ρ.1) := by
      have := hpc c hcm
      rw [h1, h2] at this
      exact this
    have hown : ownSpace C (permChain π' (canonChain j ρ.1)) (t c) := by
      rw [← hc_eq]
      exact hmem c hcm
    exact hFr ρ _ (nu_ownSpace_perm C π' (canonChain j ρ.1) (t c) hown)
  · -- the fibre regrouping gives back the symmetrised sum
    intro w
    have hfun : (fun w' => ∑ ρ : {σ // σ ∈ shapes j d}, ∑ π : Equiv.Perm (Fin j),
        ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (ρ.1, π)), t c w')
        = (fun w' => ∑ c ∈ chains j d, t c w') := by
      funext w'
      exact allDecomp_fiber_sum pc (fun c => t c w')
    dsimp only
    rw [add_zero, hP w, hfun]
  · -- cost: triangle inequality over each fibre, then regrouping
    calc ∑ ρ : {σ // σ ∈ shapes j d}, ∑ π : Equiv.Perm (Fin j),
          tNorm (fun w => ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (ρ.1, π)), t c w)
        ≤ ∑ ρ : {σ // σ ∈ shapes j d}, ∑ π : Equiv.Perm (Fin j),
            ∑ c ∈ (chains j d).filter (fun c => (shapeOf c, pc c) = (ρ.1, π)), tNorm (t c) :=
          Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun π _ => nu_tNorm_finsum_le _ t
      _ = ∑ c ∈ chains j d, tNorm (t c) := allDecomp_fiber_sum pc (fun c => tNorm (t c))
      _ ≤ N := hcost
  · simp [tNorm, tNormSq]

end GwExponent.Algebra
