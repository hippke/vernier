-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TcMain

/-!
# Tf package `TfInstCount` (instance: bank counts for every shift)

Statement: a finite set of points of the shifted A3* lattice `O + A (bccHom j + s)` inside the padded box
`[lo - pad, hi + pad]` has at most `NB` elements when the Voronoi packing bound
`Π_d (hi_d - lo_d + 2 pad_d + 2 toSupp(A_d)) / (4 |det A|)` is below `NB + 1` (`planner_shapes._region_box_bound`).

Proof plan (~80 lines). Choose indices: `Bs ⊆ (S.image f)` with `f j = O + A *ᵥ (bccHom j + s)` and
`S := Bs.preimage f (injOn)` or `S := Finset.univ.filter`-free construction: by `hBs` choose `j v` for `v ∈ Bs`
(`Classical.choose`), `S := Bs.attach.image (fun v => j v)`; `Bs.card = S.card` since `v ↦ j v` is injective
(`v = f (j v)`). Apply `tc_parity_count A hA O s (lo - pad) (hi + pad) (hbox) S hS'` (box ordering from `hlohi`,
`hpad`), so `S.card * (4 |det A|) ≤ Π_d ((hi d + pad d) - (lo d - pad d) + 2 toSupp ..)`; `ring_nf` the side lengths;
with `hNB`, `(S.card : ℝ) < NB + 1` (`lt_of_mul_lt_mul_right`, `4 |det A| > 0`), `Nat.lt_succ_iff` after `exact_mod_cast`.
-/

open Matrix Finset

namespace GwPaper.Ct

theorem tf_card_le (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O s lo hi pad : Fin 3 → ℝ)
    (hlohi : ∀ d, lo d ≤ hi d) (hpad : ∀ d, 0 ≤ pad d) (Bs : Finset (Fin 3 → ℝ))
    (hBs : ∀ v ∈ Bs, ∃ j : Fin 3 → ℤ, v = O + A *ᵥ (bccHom j + s) ∧
      ∀ d, v d ∈ Set.Icc (lo d - pad d) (hi d + pad d))
    (NB : ℕ) (hNB : ∏ d, (hi d - lo d + 2 * pad d + 2 * toSupp (fun e => A d e)) < ((NB : ℝ) + 1) * (4 * |A.det|)) :
    Bs.card ≤ NB := by
  choose! g hg using hBs
  have hbox : ∀ d, lo d - pad d ≤ hi d + pad d := fun d => by
    linarith [hlohi d, hpad d]
  have hS : ∀ k ∈ Bs.image g, ∀ d, O d + (A.mulVec (bccHom k + s)) d ∈
      Set.Icc (lo d - pad d) (hi d + pad d) := by
    intro k hk d
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h1, h2⟩ := hg v hv
    have := h2 d
    rw [h1] at this
    simpa using this
  have hc := tc_parity_count A hA O s (fun d => lo d - pad d) (fun d => hi d + pad d) hbox
    (Bs.image g) hS
  have hle : Bs.card ≤ (Bs.image g).card := by
    apply Finset.card_le_card_of_injOn g
    · intro v hv; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g hv)
    · intro v hv w hw hvw
      have h1 := (hg v hv).1
      have h2 := (hg w hw).1
      rw [h1, h2]
      simp only [hvw]
  have hpos : 0 < 4 * |A.det| := by
    have : 0 < |A.det| := abs_pos.mpr hA
    linarith
  have hprod : ∏ d, ((hi d + pad d) - (lo d - pad d) + 2 * toSupp (fun e => A d e)) =
      ∏ d, (hi d - lo d + 2 * pad d + 2 * toSupp (fun e => A d e)) := by
    apply Finset.prod_congr rfl; intro d _; ring
  rw [hprod] at hc
  have hlt : ((Bs.image g).card : ℝ) * (4 * |A.det|) < ((NB : ℝ) + 1) * (4 * |A.det|) :=
    lt_of_le_of_lt hc hNB
  have hlt2 : ((Bs.image g).card : ℝ) < (NB : ℝ) + 1 := lt_of_mul_lt_mul_right hlt hpos.le
  have hlt3 : (Bs.image g).card < NB + 1 := by exact_mod_cast hlt2
  omega

end GwPaper.Ct
