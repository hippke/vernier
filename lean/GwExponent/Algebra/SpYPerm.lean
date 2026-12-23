-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYDefs
import GwExponent.Algebra.SpXWSym

/-!
# Position permutations act on configurations (package `SpYPerm`)

Source: SPINE2.md Lemma 2.3 (d) and Lemma 2.6 ("the orbit statement follows from Lemma 2.3 (d), the S_D-symmetry of
P_D and the fact that E_t is determined by local types"). For `π : Perm (Fin D)`, with `T ∘ π.symm` the pushed tensor:
- `patLam_permPat`: `Λ_{πP}(T) = Λ_P(T ∘ (· ∘ π.symm))`;
- `cblk_permChain`: the train blocks of `π c` are the images of those of `c`;
- `contrPC_permPat`: contraction commutes with the action;
- `patWF_permPat`, `sameLocal_permPat`, `wsum_univ_perm`.
Proof plan. `patLam_permPat`: `blkF μ v (B.map π) e = blkF μ (v ∘ π) B e` (unfold, `Finset.forall_mem_map`), then
reindex the word sum by `v ↦ v ∘ π` (`Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl ι))` or as `tEval_comp_perm`).
`cblk_permChain`: induction on `c` (`Finset.map_sdiff`). `contrPC_permPat`: `IsTrace (permChain π c) (B.map π, e) ↔
IsTrace c (B, e)` (`cblk_permChain`, `Finset.map_subset_map`), `List.filter_map`, then induction on the trace list
with the one-step identity `contr1 i0 (Z.map π) T v = contr1 i0 Z (T ∘ (· ∘ π.symm)) (v ∘ π)` (unfold; the inner
function is `x ↦ if x ∈ π Z then l else v x`, `Equiv.apply_symm_apply`). `patWF_permPat`: `List.pairwise_map`,
`Finset.disjoint_map`, `wsum_perm` (SpXWSym). `sameLocal_permPat`: `locPart (πP) (π X) = (locPart P X).image (π × id)`
(`Finset.map_inter`, `Finset.map_nonempty`, `List.filter_map`), and `cblk_permChain`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- Block factor of the image block `B.map π`: relabelling the positions by `π` is relabelling the word `i`. -/
private lemma blkF_map_perm (μ : ι → ℝ) (i : Fin D → ι) (π : Equiv.Perm (Fin D)) (B : Finset (Fin D)) (e : ℕ) :
    blkF μ i (B.map π.toEmbedding) e = blkF μ (i ∘ π) B e := by
  unfold blkF
  refine Finset.sum_congr rfl (fun l _ => ?_)
  congr 1
  apply propext
  constructor
  · intro h a ha
    exact h _ (Finset.mem_map_of_mem _ ha)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact h a ha

/-- A pattern and its image under `π` have the same word factor, read through `π`. -/
private lemma patF_permPat (μ : ι → ℝ) (i : Fin D → ι) (π : Equiv.Perm (Fin D))
    (P : List (Finset (Fin D) × ℕ)) : patF μ i (permPat π P) = patF μ (i ∘ π) P := by
  unfold patF permPat
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro Be _
  exact blkF_map_perm μ i π Be.1 Be.2

theorem patLam_permPat (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) (T : (Fin D → ι) → ℝ)
    (μ : ι → ℝ) : patLam (permPat π P) T μ = patLam P (fun u => T (u ∘ π.symm)) μ := by
  unfold patLam
  simp only [patF_permPat]
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl ι)) _ _ (fun x => ?_)
  have he : (Equiv.arrowCongr π.symm (Equiv.refl ι)) x = x ∘ π := rfl
  have hc : (x ∘ π) ∘ π.symm = x := by
    funext y
    simp
  rw [he, hc]

/-- Shifting a chain-train block by `π` commutes with the initial-segment cut `cblk` (general base). -/
private lemma cblk_map_permChain (π : Equiv.Perm (Fin D)) (c : List (Finset (Fin D))) (U : Finset (Fin D)) :
    cblk (U.map π.toEmbedding) (permChain π c) = (cblk U c).map (Finset.map π.toEmbedding) := by
  induction c generalizing U with
  | nil => simp [cblk, permChain]
  | cons S rest ih =>
    have hp : permChain π (S :: rest) = S.map π.toEmbedding :: permChain π rest := rfl
    rw [hp]
    simp only [cblk, List.map_cons]
    rw [Finset.map_sdiff, ih S]

theorem cblk_permChain (π : Equiv.Perm (Fin D)) (c : List (Finset (Fin D))) :
    cblk univ (permChain π c) = (cblk univ c).map (Finset.map π.toEmbedding) := by
  have h := cblk_map_permChain π c univ
  rwa [Finset.map_univ_equiv] at h

/-- One contraction commutes with the relabelling: `contr1` of the image trace set. -/
private lemma contr1_map_perm (i0 : ι) (π : Equiv.Perm (Fin D)) (Z : Finset (Fin D)) (T : (Fin D → ι) → ℝ)
    (v : Fin D → ι) :
    contr1 i0 (Z.map π.toEmbedding) T v = contr1 i0 Z (fun u => T (u ∘ π.symm)) (v ∘ π) := by
  unfold contr1
  have hc : (∀ a ∈ Z.map π.toEmbedding, v a = i0) ↔ (∀ a ∈ Z, (v ∘ π) a = i0) := by
    constructor
    · intro h a ha
      exact h _ (Finset.mem_map_of_mem _ ha)
    · intro h b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      exact h a ha
  by_cases h : ∀ a ∈ Z, (v ∘ π) a = i0
  · rw [if_pos h, if_pos (hc.2 h)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    funext b
    simp [Finset.mem_map_equiv]
  · rw [if_neg h, if_neg (fun h' => h (hc.1 h'))]

/-- Successive contraction of the trace blocks of a list, relabelled by `π`. -/
private lemma foldr_contr1_map_perm (i0 : ι) (π : Equiv.Perm (Fin D)) (T : (Fin D → ι) → ℝ)
    (L : List (Finset (Fin D) × ℕ)) (v : Fin D → ι) :
    (L.foldr (fun Be T' => contr1 i0 (Be.1.map π.toEmbedding) T') T) v =
      (L.foldr (fun Be T' => contr1 i0 Be.1 T') (fun u => T (u ∘ π.symm))) (v ∘ π) := by
  induction L generalizing v with
  | nil =>
    show T v = T ((v ∘ π) ∘ π.symm)
    congr 1
    funext x
    simp
  | cons Be L ih =>
    have hfun : (fun u => (L.foldr (fun Be T' => contr1 i0 (Be.1.map π.toEmbedding) T') T) (u ∘ π.symm)) =
        L.foldr (fun Be T' => contr1 i0 Be.1 T') (fun u => T (u ∘ π.symm)) := by
      funext u
      have hcomp : (u ∘ π.symm) ∘ π = u := by
        funext x
        simp
      rw [ih, hcomp]
    simp only [List.foldr_cons]
    rw [contr1_map_perm]
    exact congrArg (fun F => contr1 i0 Be.1 F (v ∘ π)) hfun

/-- Relabelling a trace block: `IsTrace` is preserved by `π` on both pattern and chain. -/
private lemma isTrace_permChain (π : Equiv.Perm (Fin D)) (c : List (Finset (Fin D)))
    (Be : Finset (Fin D) × ℕ) :
    IsTrace (permChain π c) (Be.1.map π.toEmbedding, Be.2) ↔ IsTrace c Be := by
  unfold IsTrace
  rw [cblk_permChain]
  simp only [List.mem_map]
  constructor
  · rintro ⟨he, Y, ⟨X, hX, rfl⟩, hsub⟩
    exact ⟨he, X, hX, Finset.map_subset_map.1 hsub⟩
  · rintro ⟨he, X, hX, hsub⟩
    exact ⟨he, X.map π.toEmbedding, ⟨X, hX, rfl⟩, Finset.map_subset_map.2 hsub⟩

theorem contrPC_permPat (i0 : ι) (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ))
    (c : List (Finset (Fin D))) (T : (Fin D → ι) → ℝ) (v : Fin D → ι) :
    contrPC i0 (permPat π P) (permChain π c) T v = contrPC i0 P c (fun u => T (u ∘ π.symm)) (v ∘ π) := by
  classical
  have hf : (permPat π P).filter (fun Be => decide (IsTrace (permChain π c) Be)) =
      (P.filter (fun Be => decide (IsTrace c Be))).map (fun Be => (Be.1.map π.toEmbedding, Be.2)) := by
    unfold permPat
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro Be _
    exact decide_eq_decide.2 (isTrace_permChain π c Be)
  unfold contrPC
  rw [hf, List.foldr_map]
  exact foldr_contr1_map_perm i0 π T _ v

theorem patWF_permPat (π : Equiv.Perm (Fin D)) {P : List (Finset (Fin D) × ℕ)} {wt : Fin D → ℕ}
    (hP : PatWF P wt) : PatWF (permPat π P) (wt ∘ π.symm) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Be hBe
    unfold permPat at hBe
    obtain ⟨Be', hBe', rfl⟩ := List.mem_map.1 hBe
    exact Finset.map_nonempty.2 (h1 Be' hBe')
  · have hmap : (permPat π P).map Prod.fst = (P.map Prod.fst).map (fun B => B.map π.toEmbedding) := by
      unfold permPat
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact List.Pairwise.map _ (fun A B hAB => (Finset.disjoint_map π.toEmbedding).2 hAB) h2
  · intro a
    obtain ⟨Be, hBe, ha⟩ := h3 (π.symm a)
    exact ⟨(Be.1.map π.toEmbedding, Be.2), List.mem_map_of_mem hBe, Finset.mem_map_equiv.2 ha⟩
  · intro a
    exact h4 (π.symm a)
  · intro Be hBe
    unfold permPat at hBe
    obtain ⟨Be', hBe', rfl⟩ := List.mem_map.1 hBe
    show wsum (wt ∘ π.symm) (Be'.1.map π.toEmbedding) = Be'.2
    rw [wsum_perm]
    exact h5 Be' hBe'

/-- Local pieces of an image train block are the images of the local pieces. -/
private lemma locPart_permPat (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) (X : Finset (Fin D)) :
    locPart (permPat π P) (X.map π.toEmbedding) =
      (locPart P X).image (fun p => (p.1.map π.toEmbedding, p.2)) := by
  have key : ∀ B : Finset (Fin D),
      (B.map π.toEmbedding ∩ X.map π.toEmbedding).Nonempty ↔ (B ∩ X).Nonempty := by
    intro B
    rw [← Finset.map_inter, Finset.map_nonempty]
  unfold locPart permPat
  simp [List.filter_map, Function.comp_def, Finset.map_inter, List.toFinset_map, Finset.image_image, key]

theorem sameLocal_permPat (π : Equiv.Perm (Fin D)) (P P' : List (Finset (Fin D) × ℕ))
    (c : List (Finset (Fin D))) :
    SameLocal (permPat π P) (permPat π P') (permChain π c) ↔ SameLocal P P' c := by
  have hinj : Function.Injective (fun p : Finset (Fin D) × Bool => (p.1.map π.toEmbedding, p.2)) := by
    rintro ⟨A, a⟩ ⟨B, b⟩ h
    simp only [Prod.mk.injEq] at h
    rw [Finset.map_inj] at h
    simp [h.1, h.2]
  unfold SameLocal
  rw [cblk_permChain]
  constructor
  · intro h Y hY
    have := h (Y.map π.toEmbedding) (List.mem_map_of_mem hY)
    rw [locPart_permPat, locPart_permPat] at this
    exact (Finset.image_injective hinj) this
  · intro h X hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
    rw [locPart_permPat, locPart_permPat, h Y hY]

theorem wsum_univ_perm (π : Equiv.Perm (Fin D)) (wt : Fin D → ℕ) :
    wsum (wt ∘ π.symm) univ = wsum wt univ := by
  have h := wsum_perm wt π univ
  rwa [Finset.map_univ_equiv] at h

end GwExponent.Algebra
