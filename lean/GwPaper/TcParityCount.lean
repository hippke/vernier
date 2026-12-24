-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcCellBox
import GwPaper.TbMain

/-!
# TcParityCount: shifted A3* lattice points in a box, for every shift (package of Tc, group Ct)

Statement `tc_parity_count_aux` (restated as the headline `tc_parity_count` in `TcMain`): the points
`O + A (bccHom k + s)` inside `[blo, bhi]` number `N` with `N · 4 |det A| ≤ ∏_d (bhi_d - blo_d + 2 toSupp(A d ·))`,
for every shift `s` (Voronoi packing bound). For row `smb-b2500_It_1Ct_wopt` this bound, applied to the R2-padded box,
equals the row's bank counts `NB_0 = 2.506413418e21`, `NB_1 = 3.717134201e24` to 15 digits.

Proof plan (40-70 lines).
1. `obtain ⟨F, hF, hFm, hsub, -⟩ := tb_exists_fundCell`; `have hvol := tb_volume_fundCell F hF hFm` (`= 4`).
2. The mapped cells `cellImg A O s F k`, `k ∈ S`, are measurable, pairwise disjoint (`tc_cell_volume`,
   `tc_cell_disjoint`) and each lies in the enlarged box `Bx = Icc (blo - h) (bhi + h)` (`tc_cell_box` with `hS k hk`;
   rewrite `A.mulVec` as `A *ᵥ`).
3. `∑_{k ∈ S} volume (cellImg k) = volume (⋃_{k ∈ S} cellImg k)` (`MeasureTheory.measure_biUnion_finset`, pairwise
   disjointness on `↑S` from `tc_cell_disjoint`) `≤ volume Bx` (`measure_mono`, `Set.iUnion₂_subset`)
   `= ∏ d, ofReal (bhi d - blo d + 2 h_d)` (`Real.volume_Icc_pi`; `(bhi d + h) - (blo d - h) = …` by `ring`).
4. LHS `= S.card • (ofReal |det A| * 4)` (`Finset.sum_const`, `nsmul_eq_mul`). Convert to `ℝ`: the right side is
   `ofReal (∏ d, w_d)` with `w_d ≥ 0` (`hbox d`, `tc_toSupp_nonneg`; `ENNReal.ofReal_prod_of_nonneg`); the left side is
   `ofReal (S.card * (4 |det A|))` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ofNat`); then
   `(ENNReal.ofReal_le_ofReal_iff (by positivity)).1`.
-/

open MeasureTheory Matrix

namespace GwPaper.Ct

theorem tc_parity_count_aux (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O s blo bhi : Fin 3 → ℝ)
    (hbox : ∀ d, blo d ≤ bhi d) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ k ∈ S, ∀ d, O d + (A.mulVec (bccHom k + s)) d ∈ Set.Icc (blo d) (bhi d)) :
    (S.card : ℝ) * (4 * |A.det|) ≤ ∏ d, (bhi d - blo d + 2 * toSupp (fun e => A d e)) := by
  obtain ⟨F, hF, hFm, hsub, -⟩ := tb_exists_fundCell
  have hvol := tb_volume_fundCell F hF hFm
  set h : Fin 3 → ℝ := fun d => toSupp (fun e => A d e) with hh
  have hbox' : ∀ d, 0 ≤ bhi d - blo d + 2 * toSupp (fun e => A d e) := fun d => by
    have := tc_toSupp_nonneg (fun e => A d e)
    have := hbox d
    linarith
  have hcell : ∀ k ∈ S, cellImg A O s F k ⊆
      Set.Icc (fun d => blo d - h d) (fun d => bhi d + h d) := fun k hk =>
    tc_cell_box A O s blo bhi F hsub k (hS k hk)
  have hmeas : ∀ k ∈ S, MeasurableSet (cellImg A O s F k) := fun k _ =>
    (tc_cell_volume A hA O s F hFm k).1
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin 3 → ℤ)) (cellImg A O s F) := by
    intro k _ k' _ hkk
    exact tc_cell_disjoint A hA O s F hF k k' hkk
  have h1 : ∑ k ∈ S, volume (cellImg A O s F k) = volume (⋃ k ∈ S, cellImg A O s F k) :=
    (measure_biUnion_finset hdisj hmeas).symm
  have h2 : volume (⋃ k ∈ S, cellImg A O s F k) ≤
      volume (Set.Icc (fun d => blo d - h d) (fun d => bhi d + h d)) :=
    measure_mono (Set.iUnion₂_subset hcell)
  have h3 : ∑ k ∈ S, volume (cellImg A O s F k) =
      (S.card : ENNReal) * (ENNReal.ofReal |A.det| * 4) := by
    rw [Finset.sum_congr rfl (fun k _ => by rw [(tc_cell_volume A hA O s F hFm k).2, hvol])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Real.volume_Icc_pi] at h2
  have h4 : (S.card : ENNReal) * (ENNReal.ofReal |A.det| * 4) ≤
      ∏ d, ENNReal.ofReal (bhi d + h d - (blo d - h d)) := by
    rw [← h3, h1]; exact h2
  have h5 : ∏ d, ENNReal.ofReal (bhi d + h d - (blo d - h d)) =
      ENNReal.ofReal (∏ d, (bhi d - blo d + 2 * toSupp (fun e => A d e))) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun d _ => by
      have := hbox' d; have e : h d = toSupp (fun e => A d e) := rfl; linarith)]
    refine Finset.prod_congr rfl (fun d _ => ?_)
    have e : h d = toSupp (fun e => A d e) := rfl
    congr 1; rw [e]; ring
  have h6 : (S.card : ENNReal) * (ENNReal.ofReal |A.det| * 4) =
      ENNReal.ofReal ((S.card : ℝ) * (4 * |A.det|)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    ring
  rw [h5, h6] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg (fun d _ => hbox' d))).1 h4

end GwPaper.Ct
