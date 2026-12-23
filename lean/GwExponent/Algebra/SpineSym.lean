-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineChainSupp

/-!
# Row symmetry of the chain terms (package `SpineSym`, MLS Lemma 3.2)

For a permutation `π` of the rows: `T_{π(c)}(w) = T_c(w ∘ π)`, where `π(c)` maps every chain set by `π`.
The response and the norm are invariant under `w ↦ w ∘ π`.

Proof plan. `spI_run_perm`: `Interp.run_map (spI j) (spI j) Φ` with
`Φ v := (fun I w => v.1 (I.map π⁻¹) (w ∘ π), fun I n0 ch w => v.2 (I.map π⁻¹) n0 (ch.map (·.map π⁻¹)) (w ∘ π))`
(with `π⁻¹` as an embedding, `Equiv.Perm` coercions). Obligations: add, zero, const (`polConst`: `I.map π⁻¹ = ∅ ↔ I = ∅`),
var (`polVar`: `I.map π⁻¹ = {k} ↔ I = {π k}`), mul: reindex `∑_{I1 ⊆ I}` by `I1 ↦ I1.map π⁻¹`
(`Finset.map_powerset`-type bijection, `Finset.sum_map`), `Finset.card_map` (heavy-side decisions and thresholds
only compare sizes), `Finset.map_sdiff`, `Finset.map_inj` for the test `H = S`. Then specialise to `I = univ`
(`Finset.map_univ_equiv`). `tEval_comp_perm`, `tNormSq_comp_perm`: `Equiv.sum_comp` with the equivalence
`w ↦ w ∘ π` (`Equiv.arrowCongr`), and `Equiv.prod_comp` for `∏_c y (w (π c))`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- Reindexing a sum over words by `w ↦ w ∘ π`. -/
private theorem sum_words_comp (π : Equiv.Perm (Fin j)) (F : (Fin j → ι) → ℝ) :
    ∑ w : Fin j → ι, F (w ∘ π) = ∑ w : Fin j → ι, F w := by
  have hb : Function.Bijective (fun w : Fin j → ι => w ∘ π) :=
    ⟨fun a b h => funext fun k => by simpa using congrFun h (π.symm k),
      fun b => ⟨b ∘ π.symm, funext fun k => by simp⟩⟩
  exact Fintype.sum_bijective (fun w => w ∘ π) hb _ _ (fun _ => rfl)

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

theorem spv_run_perm (C : Circuit ι) (π : Equiv.Perm (Fin j)) (I : Finset (Fin j)) (n0 : ℕ)
    (ch : List (Finset (Fin j))) (w : Fin j → ι) :
    spv ((spI j).run C) (I.map π.toEmbedding) n0 (permChain π ch) w = spv ((spI j).run C) I n0 ch (w ∘ π) := by
  have key : (spI j).run C = permPhi π ((spI j).run C) :=
    Interp.run_map (spI j) (spI j) (permPhi π) (fun _ _ => rfl) (fun a b => permPhi_spMul π a b)
      (fun i => permPhi_var π i) (fun c => permPhi_const π c) rfl C
  have h := congrArg (fun v => spv v (I.map π.toEmbedding) n0 (permChain π ch) w) key
  rw [spv_permPhi, map_symm_map_set, permChain_symm] at h
  exact h

theorem chainTerm_perm (C : Circuit ι) (π : Equiv.Perm (Fin j)) (c : List (Finset (Fin j))) (w : Fin j → ι) :
    chainTerm C (permChain π c) w = chainTerm C c (w ∘ π) := by
  have h := spv_run_perm C π univ j c w
  rw [Finset.map_univ_equiv] at h
  exact h

theorem tEval_comp_perm (T : (Fin j → ι) → ℝ) (π : Equiv.Perm (Fin j)) (y : ι → ℝ) :
    tEval (fun w => T (w ∘ π)) y = tEval T y := by
  unfold tEval
  refine Fintype.sum_bijective (fun w => w ∘ π) ?_ _ _ (fun w => ?_)
  · exact ⟨fun a b h => funext fun k => by simpa using congrFun h (π.symm k),
      fun b => ⟨b ∘ π.symm, funext fun k => by simp⟩⟩
  · congr 1
    exact (Equiv.prod_comp π (fun a => y (w a))).symm

theorem tNorm_comp_perm (T : (Fin j → ι) → ℝ) (π : Equiv.Perm (Fin j)) :
    tNorm (fun w => T (w ∘ π)) = tNorm T := by
  unfold tNorm tNormSq
  congr 1
  exact sum_words_comp π (fun w => T w ^ 2)

end GwExponent.Algebra
