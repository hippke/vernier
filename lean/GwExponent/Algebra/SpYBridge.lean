-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpYShape
import GwExponent.Algebra.SpYPerm
import GwExponent.Algebra.SpYWBlk
import GwExponent.Algebra.SpXWSym

/-!
# The bridge for one local type on any weighted chain (package `SpYBridge`)

Source: SPINE2.md Lemma 2.4 with Lemma 2.3 (d) (the chain is moved to an initial-segment chain by a position
permutation). For a 0/1 weight with `w(univ) ≥ 8·3^d`, a weighted chain `c ∈ chainsW wt d` (`d ≥ 1`) and a
reference configuration `P0`: one exceptional set of mass `≤ |Θ| d s C0/τ` serving every well-formed `P` with the
local restrictions of `P0`: `|Λ_P(T^w_c)(μ_θ)| ≤ ‖C_{P,c} T^w_c‖ h^{w(univ)} τ^{d/2}`.
Proof plan. `wchain_conj` gives `c = permChain π c0`, `c0 = prefChain D ℓ (d-1)`, `pl ℓ (d-1) + b = D`. Put
`wt0 = wt ∘ π` (so `wt = wt0 ∘ π.symm`), `P0' = permPat π.symm P0`. Hypotheses of `shape_bridge` at `(wt0, c0, P0')`:
`hblk` from `wchain_blocks_ge` at `c` transported by `cblk_permChain` and `wsum_perm` (SpXWSym); `PatWF` by
`patWF_permPat`. For `P`: `P' = permPat π.symm P` is well-formed for `wt0` and `SameLocal P' P0' c0`
(`sameLocal_permPat`, `permChain π.symm (permChain π c0) = c0`). Transport: `chainTermW_perm` (SpXWSym) gives
`chainTermW wt C c u = chainTermW wt0 C c0 (u ∘ π)`; `patLam_permPat` and `contrPC_permPat` (SpYPerm),
`tNorm_comp_perm` (SpineSym), `wsum_univ_perm`; `permPat π (permPat π.symm P) = P` (`List.map_map`, `Finset.map_map`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Relabelling a pattern by `π⁻¹` and then by `π` gives the pattern back. -/
private lemma permPat_permPat_symm {D : ℕ} (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) :
    permPat π (permPat π.symm P) = P := by
  unfold permPat
  rw [List.map_map]
  conv_rhs => rw [← List.map_id P]
  congr 1
  funext Be
  obtain ⟨A, b⟩ := Be
  simp only [Function.comp_apply, id, Prod.mk.injEq, and_true]
  ext x
  simp [Finset.mem_map_equiv]

/-- Relabelling a pattern by `π` and then by `π⁻¹` gives the pattern back. -/
private lemma permPat_symm_permPat {D : ℕ} (π : Equiv.Perm (Fin D)) (P : List (Finset (Fin D) × ℕ)) :
    permPat π.symm (permPat π P) = P := by
  have h := permPat_permPat_symm π.symm P
  rwa [Equiv.symm_symm] at h

omit [Fintype ι] [DecidableEq ι] in
/-- Pulling a function of the position tuple back along `π` and then pushing it forward again. -/
private lemma comp_perm_cancel {D : ℕ} (π : Equiv.Perm (Fin D)) (T0 : (Fin D → ι) → ℝ) :
    (fun u : Fin D → ι => (fun v : Fin D → ι => T0 (v ∘ π)) (u ∘ π.symm)) = T0 := by
  funext u
  show T0 ((u ∘ π.symm) ∘ π) = T0 u
  congr 1
  funext x
  simp

/-- Pattern functional of a permuted pattern at a permuted term (`patLam_permPat` for `T0 ∘ π`). -/
private lemma patLam_permPat_comp {D : ℕ} (π : Equiv.Perm (Fin D)) (Q : List (Finset (Fin D) × ℕ))
    (T0 : (Fin D → ι) → ℝ) (μ : ι → ℝ) :
    patLam (permPat π Q) (fun u => T0 (u ∘ π)) μ = patLam Q T0 μ := by
  rw [patLam_permPat, comp_perm_cancel]

/-- Contraction of a permuted pattern at a permuted term, read as a function of the position tuple. -/
private lemma contrPC_permPat_comp {D : ℕ} (i0 : ι) (π : Equiv.Perm (Fin D)) (Q : List (Finset (Fin D) × ℕ))
    (c : List (Finset (Fin D))) (T0 : (Fin D → ι) → ℝ) :
    contrPC i0 (permPat π Q) (permChain π c) (fun u => T0 (u ∘ π)) =
      fun v => contrPC i0 Q c T0 (v ∘ π) := by
  funext v
  rw [contrPC_permPat, comp_perm_cancel]

theorem chain_bridge (μ : Θ → ι → ℝ) {h C0 τ : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ k, 8 ≤ k → FrameBound μ k (C0 * h ^ (2 * k))) (hτ : 0 < τ) (i0 : ι)
    (C : Circuit ι) {D d : ℕ} (hd : 1 ≤ d) (wt : Fin D → ℕ) (hW : 8 * 3 ^ d ≤ wsum wt univ)
    {c : List (Finset (Fin D))} (hc : c ∈ chainsW wt d) (P0 : List (Finset (Fin D) × ℕ)) (hP0 : PatWF P0 wt) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (d * C.size * C0 / τ) ∧
      ∀ θ ∉ E, ∀ P : List (Finset (Fin D) × ℕ), PatWF P wt → SameLocal P P0 c →
        |patLam P (chainTermW wt C c) (μ θ)| ≤
          tNorm (contrPC i0 P c (chainTermW wt C c)) * h ^ wsum wt univ * Real.sqrt τ ^ d := by
  -- move the chain to an initial-segment chain by a position permutation `π`
  obtain ⟨π, ℓ, b, hD, hceq⟩ := wchain_conj wt hd hc
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hD hceq
  subst hceq
  have hwt : (wt ∘ π) ∘ π.symm = wt := by
    funext i
    simp
  have hW0 : wsum (wt ∘ π) univ = wsum wt univ := by
    have h := wsum_univ_perm π.symm wt
    rwa [Equiv.symm_symm] at h
  -- the train blocks of the initial-segment chain have weight `≥ 8`
  have hblk : ∀ X ∈ (cblk univ (prefChain D ℓ n)).tail, 8 ≤ wsum (wt ∘ π) X := by
    intro X hX
    have hY : X.map π.toEmbedding ∈ (cblk univ (permChain π (prefChain D ℓ n))).tail := by
      rw [cblk_permChain, ← List.map_tail]
      exact List.mem_map_of_mem hX
    have h8 := wchain_blocks_ge wt hc hW _ hY
    have hs : wsum (wt ∘ π) X = wsum wt (X.map π.toEmbedding) := by
      simp [wsum, Finset.sum_map]
    rw [hs]
    exact h8
  have hP0' : PatWF (permPat π.symm P0) (wt ∘ π) := by
    have h := patWF_permPat π.symm hP0
    rwa [Equiv.symm_symm] at h
  obtain ⟨E, hEcard, hE⟩ :=
    shape_bridge μ hh hμ hC0 hF hτ i0 C (wt := wt ∘ π) ℓ hD hblk (permPat π.symm P0) hP0'
  refine ⟨E, ?_, ?_⟩
  · push_cast
    exact hEcard
  · intro θ hθ P hP hSL
    -- write the pattern as the image of a pattern on the initial-segment chain
    obtain ⟨Q, rfl⟩ : ∃ Q, P = permPat π Q := ⟨permPat π.symm P, (permPat_permPat_symm π P).symm⟩
    have hQ : PatWF Q (wt ∘ π) := by
      have h := patWF_permPat π.symm hP
      rw [Equiv.symm_symm, permPat_symm_permPat] at h
      exact h
    have hSL0 : SameLocal (permPat π Q) (permPat π (permPat π.symm P0)) (permChain π (prefChain D ℓ n)) := by
      rw [permPat_permPat_symm]
      exact hSL
    have hSL' : SameLocal Q (permPat π.symm P0) (prefChain D ℓ n) :=
      (sameLocal_permPat π Q (permPat π.symm P0) (prefChain D ℓ n)).1 hSL0
    have hmain := hE θ hθ Q hQ hSL'
    -- transport the term and the contraction along `π`
    have hT : chainTermW wt C (permChain π (prefChain D ℓ n)) =
        fun u => chainTermW (wt ∘ π) C (prefChain D ℓ n) (u ∘ π) := by
      funext u
      have h := chainTermW_perm (wt ∘ π) C π (prefChain D ℓ n) u
      rw [hwt] at h
      exact h
    rw [hT, patLam_permPat_comp, contrPC_permPat_comp]
    rw [hW0] at hmain
    have hnorm : tNorm (fun v => contrPC i0 Q (prefChain D ℓ n) (chainTermW (wt ∘ π) C (prefChain D ℓ n)) (v ∘ π)) =
        tNorm (contrPC i0 Q (prefChain D ℓ n) (chainTermW (wt ∘ π) C (prefChain D ℓ n))) :=
      tNorm_comp_perm _ π
    rw [hnorm]
    exact hmain

end GwExponent.Algebra
