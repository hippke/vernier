-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XdGrade
import GwExponent.Algebra.XdSliceEval

/-!
# Xd: the number of reached weights at size `k` is at most `dim srClosure k` (package `XdBlocksDim`)

Source: MSR.md sect. 3, Lemma 3.1 (a): `dim U^δ([k]) ≥ N_k := #{w(τ) : τ reached, |τ| = k}`.

Statement (`xd_blocks_le_dim`). Let `cr : Perm (Fin J) → Finset (DLet J)` and `s` a set of permutations such
that `XdWit δ b jhi Q e k (cr σ)` for every `σ ∈ s`. Then the number of distinct weights `dbarBlock (cr σ)`,
`σ ∈ s`, is at most `finrank ℝ (srClosure δ b jhi Q k)`. (This is the form consumed by `dbar_flow`.)

Proof plan (about 80 lines).
* Let `B := s.image (fun σ => dbarBlock (cr σ))`. For `β ∈ B` choose `σ_β ∈ s` with `dbarBlock (cr σ_β) = β`
  (`Finset.mem_image`, `choose`; use `Classical.choose` on `∀ β, ∃ σ, β ∈ B → …`), and from `XdWit` the closure
  member `g_β`, set function `G_β`. Let `w_β` be an injective word of length `k` with image `e (cr σ_β)`
  (`xd_enum _ (by rw [card_map]; exact hw.1)`).
* Apply `xd_grade_card_le (srClosure δ b jhi Q k) B g w`:
  - `g_β (w_β) = G_β (e (cr σ_β)) ≠ 0` (`SetForm`, `w_β` injective).
  - for `β ≠ β'`: `g_β' (w_β) = G_β' (e (cr σ_β))` (same); if it were `≠ 0`, the homogeneity clause of the witness
    of `β'` (at `S = e (cr σ_β)`, `|S| = k`) gives `τ'` with `e τ' = e (cr σ_β)` and `dbarBlock τ' = β'`;
    `Finset.map_inj` gives `τ' = cr σ_β`, so `β = β'`, contradiction.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}

theorem xd_blocks_le_dim {δ : Finset ι → SrDatum ι} {b jhi : ℕ} {Q : (j : ℕ) → (Fin j → ι) → ℝ}
    {e : DLet J ↪ ι} (k : ℕ) (cr : Equiv.Perm (Fin J) → Finset (DLet J))
    (s : Finset (Equiv.Perm (Fin J))) (hw : ∀ σ ∈ s, XdWit δ b jhi Q e k (cr σ)) :
    (s.image (fun σ => dbarBlock (cr σ))).card ≤ Module.finrank ℝ (srClosure δ b jhi Q k) := by
  classical
  set B := s.image (fun σ => dbarBlock (cr σ)) with hB
  -- a permutation of `s` for every block of `B`
  have hσ : ∀ x : {β // β ∈ B}, ∃ σ, σ ∈ s ∧ dbarBlock (cr σ) = x.1 := by
    intro x
    obtain ⟨σ, hσs, hβ⟩ := Finset.mem_image.mp x.2
    exact ⟨σ, hσs, hβ⟩
  choose σf hσfs hσfβ using hσ
  -- the witness data of `XdWit` at `σf x`
  have hdata : ∀ x : {β // β ∈ B}, ∃ g ∈ srClosure δ b jhi Q k, ∃ G : Finset ι → ℝ,
      SetForm g G ∧ G ((cr (σf x)).map e) ≠ 0 ∧
      (∀ S : Finset ι, S.card = k → G S ≠ 0 → XdHom e x.1 S) ∧ (cr (σf x)).card = k := by
    intro x
    obtain ⟨hc, g, hg, G, hGs, hGne, hhom⟩ := hw (σf x) (hσfs x)
    refine ⟨g, hg, G, hGs, hGne, fun S hS hG => ?_, hc⟩
    have h := hhom S hS hG
    rwa [hσfβ x] at h
  choose gf hgU Gf hGs hGne hhom hcard using hdata
  -- a word of length `k` enumerating the letters of `(cr (σf x)).map e`
  have hwex : ∀ x : {β // β ∈ B}, ∃ w : Fin k → ι,
      Function.Injective w ∧ univ.image w = (cr (σf x)).map e :=
    fun x => xd_enum ((cr (σf x)).map e) (n := k) (by rw [card_map]; exact hcard x)
  choose w hwinj hwimg using hwex
  -- evaluation of the witness of `x` at the word of `y`
  have key : ∀ x y : {β // β ∈ B}, gf x (w y) = Gf x ((cr (σf y)).map e) := by
    intro x y
    rw [hGs x (w y), if_pos (hwinj y), hwimg y]
  have hd : ∀ x ∈ (univ : Finset {β // β ∈ B}), gf x (w x) ≠ 0 := by
    intro x _
    rw [key x x]
    exact hGne x
  have ho : ∀ x ∈ (univ : Finset {β // β ∈ B}), ∀ x' ∈ (univ : Finset {β // β ∈ B}),
      x ≠ x' → gf x' (w x) = 0 := by
    intro x _ x' _ hne
    by_contra hG
    have hG' : Gf x' ((cr (σf x)).map e) ≠ 0 := by
      rwa [key x' x] at hG
    obtain ⟨τ', hτ'eq, -, hτ'β⟩ := hhom x' ((cr (σf x)).map e) (by rw [card_map]; exact hcard x) hG'
    have hτ : τ' = cr (σf x) := Finset.map_inj.mp hτ'eq.symm
    rw [hτ, hσfβ x] at hτ'β
    exact hne (Subtype.ext hτ'β)
  have hmain := xd_grade_card_le (srClosure δ b jhi Q k) (univ : Finset {β // β ∈ B}) gf w
    (fun x _ => hgU x) hd ho
  simpa using hmain

end GwExponent.Algebra
