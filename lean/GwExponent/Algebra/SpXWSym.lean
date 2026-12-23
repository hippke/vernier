-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXWSupp

/-!
# Equivariance of weighted chains under row permutations (SPINE2 Lemma 2.3 (d)) (package `SpXWSym`)

For every permutation `π` of the rows: `T^{w ∘ π⁻¹}_{π c} = π_* T^w_c` and `π` maps `Ch^w_d` onto `Ch^{w∘π⁻¹}_d`.
Relabelling rows moves weights and row sets together and preserves every heavy-path decision; left/right is a
property of the circuit, not of the rows, so the tie rule is preserved. This is what makes one exceptional set per
orbit of (pattern, chain) data possible (SPINE2 Lemma 2.6).

Proof plan. As `SpineSym` (proved): `run_map (spIW wt) (spIW (wt ∘ π.symm)) Φ_π` with
`Φ_π p = (I w ↦ p.1 (I.map π⁻¹) (w ∘ π), …)`; `wsum (wt ∘ π.symm) (S.map π) = wsum wt S`
(`Finset.sum_map`, `Equiv.symm_apply_apply`); reindex `∑_{I1 ⊆ I}` by `π` (`Finset.sum_map`, `powerset_map`).
Chains: induction on `d` through `chainsFromW` (`Finset.mem_biUnion`, `mem_image`, `map_subset_map`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The weight of a row set under `wt ∘ π⁻¹` is the weight of its image under `π⁻¹` for `wt`. -/
private theorem wsum_comp_symm (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (Y : Finset (Fin j)) :
    wsum (wt ∘ π.symm) Y = wsum wt (Y.map π.symm.toEmbedding) := by
  simp [wsum, Finset.sum_map]

theorem wsum_perm (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (S : Finset (Fin j)) :
    wsum (wt ∘ π.symm) (S.map π.toEmbedding) = wsum wt S := by
  simp [wsum, Finset.sum_map]

/-- The total weight is invariant under the row permutation. -/
private theorem wsum_perm_univ (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) :
    wsum (wt ∘ π.symm) univ = wsum wt univ := by
  have h := wsum_perm wt π univ
  rwa [Finset.map_univ_equiv] at h

/-- Mapping a row set by `π` and back by `π⁻¹` is the identity. -/
private theorem wsym_map_symm_map (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) :
    (I.map π.toEmbedding).map π.symm.toEmbedding = I := by
  ext x; simp [Finset.mem_map_equiv]

/-- Mapping a row set by `π⁻¹` and back by `π` is the identity. -/
private theorem wsym_map_map_symm (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) :
    (I.map π.symm.toEmbedding).map π.toEmbedding = I := by
  ext x; simp [Finset.mem_map_equiv]

/-- A row set is mapped by `π⁻¹` to a singleton exactly when it is the singleton of the image point. -/
private theorem wsym_map_symm_eq_singleton (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) (k : Fin j) :
    I.map π.symm.toEmbedding = {k} ↔ I = {π k} := by
  constructor
  · intro h
    have h' : I.map π.symm.toEmbedding = ({π k} : Finset (Fin j)).map π.symm.toEmbedding := by
      rw [h]; simp
    exact Finset.map_injective _ h'
  · rintro rfl
    simp

/-- Reindexing a sum over the powerset of an image by `J ↦ J.map π⁻¹`. -/
private theorem wsym_sum_powerset_map {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin j))
    (I : Finset (Fin j)) (F : Finset (Fin j) → M) :
    ∑ I1 ∈ (I.map π.symm.toEmbedding).powerset, F I1 =
      ∑ J ∈ I.powerset, F (J.map π.symm.toEmbedding) := by
  refine Finset.sum_nbij' (fun I1 => I1.map π.toEmbedding) (fun J => J.map π.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro I1 hI1
    rw [Finset.mem_powerset] at hI1 ⊢
    have := (Finset.map_subset_map (f := π.toEmbedding)).2 hI1
    rwa [wsym_map_map_symm] at this
  · intro J hJ
    rw [Finset.mem_powerset] at hJ ⊢
    exact (Finset.map_subset_map (f := π.symm.toEmbedding)).2 hJ
  · intro I1 _
    exact wsym_map_symm_map π I1
  · intro J _
    exact wsym_map_map_symm π J
  · intro I1 _
    rw [wsym_map_symm_map]

/-- Row permutation `Φ_π` of a chain semantics value: components read at the preimage row sets and the
permuted word. The weights do not enter. -/
private noncomputable def wsym_phi (π : Equiv.Perm (Fin j)) (v : SpVal ι j) : SpVal ι j :=
  (fun I w => v.1 (I.map π.symm.toEmbedding) (w ∘ π),
    fun I n0 ch w => v.2 (I.map π.symm.toEmbedding) n0 (ch.map (fun S => S.map π.symm.toEmbedding)) (w ∘ π))

/-- Chain values of `wsym_phi π p` are the chain values of `p` at the preimage data. -/
private theorem spv_wsym_phi (π : Equiv.Perm (Fin j)) (p : SpVal ι j) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (w : Fin j → ι) :
    spv (wsym_phi π p) I n0 ch w = spv p (I.map π.symm.toEmbedding) n0
      (ch.map (fun S => S.map π.symm.toEmbedding)) (w ∘ π) := by
  cases ch <;> rfl

/-- The heavy-factor contribution commutes with the row permutation; the weight `wsum (wt ∘ π⁻¹) H` becomes
`wsum wt (H.map π⁻¹)`, so the heavy-path tests agree. -/
private theorem spStopW_wsym_phi (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (p : SpVal ι j) (H S : Finset (Fin j))
    (n0 : ℕ) (rest : List (Finset (Fin j))) (w : Fin j → ι) :
    spStopW (wt ∘ π.symm) (wsym_phi π p) H n0 S rest w = spStopW wt p (H.map π.symm.toEmbedding) n0
      (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π) := by
  unfold spStopW
  simp only [wsum_comp_symm, Finset.map_inj]
  split_ifs with h1 h2
  · rfl
  · subst h2
    exact spv_wsym_phi π p _ _ rest w
  · rfl

/-- `wsym_phi` respects the weighted product: the heavy-factor tests of `spMulW wt` at the preimage row sets are
the tests of `spMulW (wt ∘ π⁻¹)` at the row sets themselves, because `wsum (wt ∘ π⁻¹)` is `wsum wt` of the image. -/
private theorem wsym_phi_spMulW (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (p q : SpVal ι j) :
    wsym_phi π (spMulW wt p q) = spMulW (wt ∘ π.symm) (wsym_phi π p) (wsym_phi π q) := by
  refine Prod.ext ?_ ?_
  · funext I w
    show ∑ I1 ∈ (I.map π.symm.toEmbedding).powerset, p.1 I1 (w ∘ π) *
        q.1 ((I.map π.symm.toEmbedding) \ I1) (w ∘ π) = _
    rw [wsym_sum_powerset_map π I]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.map_sdiff]
    rfl
  · funext I n0 ch w
    cases ch with
    | nil => rfl
    | cons S rest =>
      show (∑ I1 ∈ (I.map π.symm.toEmbedding).powerset,
          (if wsum wt ((I.map π.symm.toEmbedding) \ I1) ≤ wsum wt I1 then
              spStopW wt p I1 n0 (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π) *
                q.1 ((I.map π.symm.toEmbedding) \ I1) (w ∘ π)
            else p.1 I1 (w ∘ π) * spStopW wt q ((I.map π.symm.toEmbedding) \ I1) n0
              (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π))) =
          ∑ J ∈ I.powerset,
            (if wsum (wt ∘ π.symm) (I \ J) ≤ wsum (wt ∘ π.symm) J then
                spStopW (wt ∘ π.symm) (wsym_phi π p) J n0 S rest w * (wsym_phi π q).1 (I \ J) w
              else (wsym_phi π p).1 J w * spStopW (wt ∘ π.symm) (wsym_phi π q) (I \ J) n0 S rest w)
      rw [wsym_sum_powerset_map π I]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.map_sdiff]
      simp only [wsum_comp_symm, spStopW_wsym_phi]
      rfl

/-- `wsym_phi` fixes the variables, up to the relabelling of the singleton row sets. -/
private theorem wsym_phi_var (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (i : ι) :
    wsym_phi π ((spIW (ι := ι) wt).var i) = (spIW (ι := ι) (wt ∘ π.symm)).var i := by
  refine Prod.ext ?_ rfl
  funext I w
  show polVar i (I.map π.symm.toEmbedding) (w ∘ π) = polVar i I w
  unfold polVar
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk, hw⟩
    rw [wsym_map_symm_eq_singleton] at hk
    exact ⟨π k, hk, hw⟩
  · rintro ⟨k, hk, hw⟩
    refine ⟨π.symm k, (wsym_map_symm_eq_singleton π I _).2 (by simp [hk]), by simpa using hw⟩

/-- `wsym_phi` fixes the constants. -/
private theorem wsym_phi_const (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) (c : ℝ) :
    wsym_phi π ((spIW (ι := ι) wt).const c) = (spIW (ι := ι) (wt ∘ π.symm)).const c := by
  refine Prod.ext ?_ rfl
  funext I w
  show polConst c (I.map π.symm.toEmbedding) (w ∘ π) = polConst c I w
  unfold polConst
  congr 1
  apply propext
  rw [Finset.map_eq_empty]

/-- Chain permutation `c ↦ π c` (the image of a chain). -/
private theorem permChain_symm (π : Equiv.Perm (Fin j)) (ch : List (Finset (Fin j))) :
    (permChain π ch).map (fun T => T.map π.symm.toEmbedding) = ch := by
  unfold permChain
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ch]
  congr 1
  funext T
  simp [wsym_map_symm_map]

theorem spvW_run_perm (wt : Fin j → ℕ) (C : Circuit ι) (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (w : Fin j → ι) :
    spv ((spIW (wt ∘ π.symm)).run C) (I.map π.toEmbedding) n0 (permChain π ch) w =
      spv ((spIW wt).run C) I n0 ch (w ∘ π) := by
  have key : (spIW (wt ∘ π.symm)).run C = wsym_phi π ((spIW wt).run C) :=
    Interp.run_map (spIW wt) (spIW (wt ∘ π.symm)) (wsym_phi π) (fun _ _ => rfl)
      (fun a b => wsym_phi_spMulW wt π a b) (fun i => wsym_phi_var wt π i)
      (fun c => wsym_phi_const wt π c) rfl C
  rw [key, spv_wsym_phi, wsym_map_symm_map, permChain_symm]

theorem chainTermW_perm (wt : Fin j → ℕ) (C : Circuit ι) (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j)))
    (w : Fin j → ι) : chainTermW (wt ∘ π.symm) C (permChain π c) w = chainTermW wt C c (w ∘ π) := by
  have h := spvW_run_perm wt C π univ (wsum wt univ) c w
  rw [Finset.map_univ_equiv] at h
  unfold chainTermW
  rw [wsum_perm_univ]
  exact h

/-- Chains of the weighted recursion are mapped by `π` onto chains of the recursion for `wt ∘ π⁻¹`, below the
image of the row set. -/
private theorem chainsFromW_perm (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) :
    ∀ (d n0 : ℕ) (U : Finset (Fin j)) (c : List (Finset (Fin j))), c ∈ chainsFromW wt d n0 U →
      permChain π c ∈ chainsFromW (wt ∘ π.symm) d n0 (U.map π.toEmbedding)
  | 0, n0, U, c, hc => by
    simp only [chainsFromW, Finset.mem_singleton] at hc ⊢
    subst hc
    rfl
  | d + 1, n0, U, c, hc => by
    simp only [chainsFromW] at hc ⊢
    obtain ⟨S, hS, hcS⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨hSU, hS1, hS2⟩ := Finset.mem_filter.1 hS
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hcS
    refine Finset.mem_biUnion.2 ⟨S.map π.toEmbedding, ?_, Finset.mem_image.2 ⟨permChain π c', ?_, rfl⟩⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hSU)),
        ?_, ?_⟩
      · rw [wsum_perm]; exact hS1
      · rw [wsum_perm]; exact hS2
    · rw [wsum_perm]
      exact chainsFromW_perm wt π d _ S c' hc'

theorem chainsW_perm (wt : Fin j → ℕ) (π : Equiv.Perm (Fin j)) {d : ℕ} {c : List (Finset (Fin j))}
    (hc : c ∈ chainsW wt d) : permChain π c ∈ chainsW (wt ∘ π.symm) d := by
  unfold chainsW at hc ⊢
  have h := chainsFromW_perm wt π d (wsum wt univ) univ c hc
  rw [Finset.map_univ_equiv] at h
  rw [wsum_perm_univ]
  exact h

end GwExponent.Algebra
