-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDefs
import GwExponent.Algebra.SpineSym

/-!
# Row symmetry of the bond generators and of the circuit's own spaces (package `NuBondPerm`)

Source: NORMN.md Prop 2 (a) proof ("`π^{-1}_* t_c ∈ π^{-1}_* V_c = V_{c_σ}` (Lemma 3.2 for `W`, and the `H`-factor is
permuted along)"); MLS Lemma 3.2 for the gate values, not only for the output.

Statements.
* `nu_bondGen_perm`: `A^{π c, t}_h = π_* A^{c,t}_h`, i.e.
  `bondGen C (S.map π) (permChain π rest) h w = bondGen C S rest h (w ∘ π)`.
* `nu_ownSpace_perm`: `T ∈ V_{π c}` implies `T ∘ (· ∘ π⁻¹) ∈ V_c`.

Proof plan.
* `nu_bondGen_perm`: the same argument as `spv_run_perm` (SpineSym), applied to `(spI j).val C.gates h` instead of the
  output: the map `Φ_π p := (fun I w => p.1 (I.map π) (w ∘ π⁻¹) …)` is an interpretation homomorphism
  `spI j → spI j` (check `add`, `mul = spMul` by reindexing `∑_{I1 ⊆ I}` along `π`, `var = polVar`, `const`);
  `val_map`-type lemma from CircInterp (as used in SpineSym; if SpineSym has a public general lemma for `val`, use it).
  `(S.map π).card = S.card` (`Finset.card_map`).
* `nu_ownSpace_perm`: unfold `ownSpace InSpan`; `(permChain π c).headD ∅ = (c.headD ∅).map π` (cases on `c`;
  `Finset.map_empty`) and `(permChain π c).tail = permChain π c.tail` (`List.map_tail`); given `Q`, use
  `Q' h w = Q h (w ∘ π.symm)`; the generator rewrites by `nu_bondGen_perm` at `w ∘ π.symm`
  (`(w ∘ π.symm) ∘ π = w`, `Equiv.symm_comp_self`); `RowsDep` of `Q'` on `Sᶜ`: for `c' ∉ S.map π`,
  `π.symm c' ∉ S` (`Finset.mem_map_equiv`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The image of a row set under `π⁻¹`, as the mapping used on row sets throughout this file. -/
private theorem map_symm_map_set (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) :
    (I.map π.toEmbedding).map π.symm.toEmbedding = I := by
  ext x; simp [Finset.mem_map_equiv]

private theorem map_map_symm_set (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) :
    (I.map π.symm.toEmbedding).map π.toEmbedding = I := by
  ext x; simp [Finset.mem_map_equiv]

/-- A singleton is mapped by `π⁻¹` to the singleton of the preimage. -/
private theorem map_symm_eq_singleton_iff (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) (k : Fin j) :
    I.map π.symm.toEmbedding = {k} ↔ I = {π k} := by
  constructor
  · intro h
    have h' : I.map π.symm.toEmbedding = ({π k} : Finset (Fin j)).map π.symm.toEmbedding := by
      rw [h]; simp
    exact Finset.map_injective _ h'
  · rintro rfl
    simp

/-- Reindexing the powerset sum by `J ↦ J.map π⁻¹`. -/
private theorem sum_powerset_map {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin j))
    (I : Finset (Fin j)) (F : Finset (Fin j) → M) :
    ∑ I1 ∈ (I.map π.symm.toEmbedding).powerset, F I1 =
      ∑ J ∈ I.powerset, F (J.map π.symm.toEmbedding) := by
  refine Finset.sum_nbij' (fun I1 => I1.map π.toEmbedding) (fun J => J.map π.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro I1 hI1
    rw [Finset.mem_powerset] at hI1 ⊢
    have := (Finset.map_subset_map (f := π.toEmbedding)).2 hI1
    rwa [map_map_symm_set] at this
  · intro J hJ
    rw [Finset.mem_powerset] at hJ ⊢
    exact (Finset.map_subset_map (f := π.symm.toEmbedding)).2 hJ
  · intro I1 _
    exact map_symm_map_set π I1
  · intro J _
    exact map_map_symm_set π J
  · intro I1 _
    rw [map_symm_map_set]

/-- Row permutation of a chain value: `(Φ v)` of the proof plan. -/
private noncomputable def permPhi (π : Equiv.Perm (Fin j)) (v : SpVal ι j) : SpVal ι j :=
  (fun I w => v.1 (I.map π.symm.toEmbedding) (w ∘ π),
    fun I n0 ch w => v.2 (I.map π.symm.toEmbedding) n0 (ch.map (fun S => S.map π.symm.toEmbedding)) (w ∘ π))

/-- Componentwise description of `permPhi` on the chain values. -/
private theorem spv_permPhi (π : Equiv.Perm (Fin j)) (p : SpVal ι j) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (w : Fin j → ι) :
    spv (permPhi π p) I n0 ch w = spv p (I.map π.symm.toEmbedding) n0
      (ch.map (fun S => S.map π.symm.toEmbedding)) (w ∘ π) := by
  cases ch <;> rfl

/-- Row permutation of the stopping rule. -/
private theorem spStop_permPhi (π : Equiv.Perm (Fin j)) (p : SpVal ι j) (H S : Finset (Fin j)) (n0 : ℕ)
    (rest : List (Finset (Fin j))) (w : Fin j → ι) :
    spStop (permPhi π p) H n0 S rest w = spStop p (H.map π.symm.toEmbedding) n0
      (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π) := by
  unfold spStop
  rw [Finset.card_map]
  by_cases h : 2 * n0 < 3 * H.card
  · simp [h, permPhi]
  · by_cases hHS : H = S
    · subst hHS
      simp [h, spv_permPhi, Finset.card_map]
    · have hne : H.map π.symm.toEmbedding ≠ S.map π.symm.toEmbedding :=
        fun h' => hHS (Finset.map_injective _ h')
      simp [h, hHS, hne]

/-- `permPhi` respects the product of the chain semantics. -/
private theorem permPhi_spMul (π : Equiv.Perm (Fin j)) (p q : SpVal ι j) :
    permPhi π (spMul p q) = spMul (permPhi π p) (permPhi π q) := by
  refine Prod.ext ?_ ?_
  · funext I w
    show ∑ I1 ∈ (I.map π.symm.toEmbedding).powerset, p.1 I1 (w ∘ π) *
        q.1 ((I.map π.symm.toEmbedding) \ I1) (w ∘ π) = _
    rw [sum_powerset_map π I]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.map_sdiff]
    rfl
  · funext I n0 ch w
    cases ch with
    | nil => rfl
    | cons S rest =>
      show ∑ I1 ∈ ((I.map π.symm.toEmbedding)).powerset,
          (if ((I.map π.symm.toEmbedding) \ I1).card ≤ I1.card then
              spStop p I1 n0 (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π) *
                q.1 ((I.map π.symm.toEmbedding) \ I1) (w ∘ π)
            else p.1 I1 (w ∘ π) * spStop q ((I.map π.symm.toEmbedding) \ I1) n0
              (S.map π.symm.toEmbedding) (rest.map (fun T => T.map π.symm.toEmbedding)) (w ∘ π)) = _
      rw [sum_powerset_map π I]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.map_sdiff, spStop_permPhi, spStop_permPhi, Finset.card_map, Finset.card_map]
      rfl

/-- `permPhi` fixes the variables of the chain semantics. -/
private theorem permPhi_var (π : Equiv.Perm (Fin j)) (i : ι) :
    permPhi π ((spI j).var i) = (spI j).var i := by
  refine Prod.ext ?_ rfl
  funext I w
  show polVar i (I.map π.symm.toEmbedding) (w ∘ π) = polVar i I w
  unfold polVar
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk, hw⟩
    rw [map_symm_eq_singleton_iff] at hk
    exact ⟨π k, hk, hw⟩
  · rintro ⟨k, hk, hw⟩
    refine ⟨π.symm k, (map_symm_eq_singleton_iff π I _).2 (by simp [hk]), by simpa using hw⟩

/-- `permPhi` fixes the constants of the chain semantics. -/
private theorem permPhi_const (π : Equiv.Perm (Fin j)) (c : ℝ) :
    permPhi π ((spI (ι := ι) j).const c) = (spI (ι := ι) j).const c := by
  refine Prod.ext ?_ rfl
  funext I w
  show polConst c (I.map π.symm.toEmbedding) (w ∘ π) = polConst c I w
  unfold polConst
  congr 1
  apply propext
  rw [Finset.map_eq_empty]

/-- Permuting the rows of a chain circuit's chain semantics (`Φ` of the proof plan). -/
private theorem permChain_symm (π : Equiv.Perm (Fin j)) (ch : List (Finset (Fin j))) :
    (permChain π ch).map (fun T => T.map π.symm.toEmbedding) = ch := by
  unfold permChain
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ch]
  congr 1
  funext T
  simp [map_symm_map_set]


/-- Row permutation of a gate value: the identity of `spv_run_perm` for `Interp.val` (via `Interp.val_map`). -/
private theorem val_perm (C : Circuit ι) (π : Equiv.Perm (Fin j)) (h : ℕ) :
    (spI j).val C.gates h = permPhi π ((spI j).val C.gates h) :=
  Interp.val_map (spI j) (spI j) (permPhi π) (fun _ _ => rfl) (fun a b => permPhi_spMul π a b)
    (fun i => permPhi_var π i) (fun c => permPhi_const π c) rfl C.gates h

/-- The row-set argument of the own-space chain: `(π c).headD ∅ = π (c.headD ∅)`. -/
private theorem headD_permChain (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j))) :
    (permChain π c).headD ∅ = (c.headD ∅).map π.toEmbedding := by
  cases c <;> simp [permChain]

/-- The tail of a permuted chain is the permuted tail. -/
private theorem tail_permChain (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j))) :
    (permChain π c).tail = permChain π c.tail := by
  cases c <;> simp [permChain]

theorem nu_bondGen_perm (C : Circuit ι) (π : Equiv.Perm (Fin j)) (S : Finset (Fin j))
    (rest : List (Finset (Fin j))) (h : ℕ) (w : Fin j → ι) :
    bondGen C (S.map π.toEmbedding) (permChain π rest) h w = bondGen C S rest h (w ∘ π) := by
  have key : spv ((spI j).val C.gates h) (S.map π.toEmbedding) S.card (permChain π rest) w =
      spv (permPhi π ((spI j).val C.gates h)) (S.map π.toEmbedding) S.card (permChain π rest) w :=
    congrArg (fun v => spv v (S.map π.toEmbedding) S.card (permChain π rest) w) (val_perm C π h)
  rw [spv_permPhi, map_symm_map_set, permChain_symm] at key
  unfold bondGen
  rw [Finset.card_map]
  exact key

theorem nu_ownSpace_perm (C : Circuit ι) (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j)))
    (T : (Fin j → ι) → ℝ) (hT : ownSpace C (permChain π c) T) :
    ownSpace C c (fun w => T (w ∘ π.symm)) := by
  unfold ownSpace InSpan at hT ⊢
  dsimp only at hT ⊢
  rw [headD_permChain, tail_permChain] at hT
  obtain ⟨Q, hQ, hTQ⟩ := hT
  refine ⟨fun h w => Q h (w ∘ π.symm), fun h => ?_, fun w => ?_⟩
  · intro w w' hww'
    refine hQ h (w ∘ π.symm) (w' ∘ π.symm) fun x hx => ?_
    have hi : π.symm x ∈ (c.headD ∅)ᶜ := by
      simpa [Finset.mem_map_equiv] using hx
    exact hww' (π.symm x) hi
  · rw [hTQ (w ∘ π.symm)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : (w ∘ π.symm) ∘ π = w := by
      funext k
      simp
    rw [nu_bondGen_perm, hc]

end GwExponent.Algebra
