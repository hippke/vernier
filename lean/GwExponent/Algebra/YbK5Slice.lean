-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbTriple
import GwExponent.Algebra.YbFubini
import GwExponent.Algebra.YbSlice
import GwExponent.Algebra.YbStripCover
import GwExponent.Algebra.YbStripArea

/-!
# Yb: the `k = 5` slice bound at a fixed free pair (`YbK5Slice`)

Mathematics. Fix the free pair `(u, v) = (x₃, x₄)`. The slice `S_{u,v} = {t : Fin 3 → ℝ | snoc (snoc t u) v ∈ piece}` lies
in the `k = 3` piece (`yb_piece_snoc` twice), and `yeF ε (snoc (snoc t u) v) = w + yeF ε' t` with
`w = ε₄ p(v) + ε₃ p(u)` (`yb_yeF_snoc` twice, `add_assoc`). Every output of the slice lies in
`T_{u,v} = {y | (u, v) ∈ ybStrip ε R c δ y.1}` (`yb_strip_cover`). Hence by `yb_triple_bound`
  `∫_t 1_piece(snoc (snoc t u) v) φ(yeF ε ·) ≤ 4/(δR³) ∫_y 1[(u, v) ∈ ybStrip(y.1)] φ(y)`.

Proof plan (about 70 lines).
1. `S := (fun t => (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ)) ⁻¹' yePiece 0 1 2 R c δ`; measurable via
   `yb_measurable_snoc` (twice, composed with `measurable_id.prodMk measurable_const`) and `yb_measurableSet_yePiece`.
2. LHS `= ∫⁻ t in S, φ (yeF ε (snoc (snoc t u) v))` (`← lintegral_indicator hS`, `Set.indicator` unfolding:
   `Set.indicator_comp_of_zero`/`funext` + `by_cases`, `Set.mem_preimage`).
3. Rewrite `yeF ε (snoc (snoc t u) v) = w + yeF (fun i => ε (castSucc (castSucc i))) t` (`yb_yeF_snoc` twice; `w` is
   independent of `t`; normalise `Fin.castSucc` compositions by `rfl`).
4. Apply `yb_triple_bound` with `T := {y | (u, v) ∈ ybStrip ε R c δ y.1}` (measurable: preimage of
   `yb_measurable_strip_ind`-type set; or prove directly with `measurableSet_le` atoms), `hSP` from `yb_piece_snoc`
   (`n = 1` then `n = 0`), `hST` from `yb_strip_cover` (with `Fin.snoc` evaluation at `3`, `4`:
   `(Fin.snoc (Fin.snoc t u) v) 3 = u`, `... 4 = v`, by `rfl`/`simp [Fin.snoc]`) and step 3.
5. RHS: `∫⁻ y in T, φ y = ∫⁻ y, (ybStrip ε R c δ y.1).indicator (fun _ => φ y) (u, v)` (`← lintegral_indicator`,
   pointwise `Set.indicator` on `T` versus on the strip: both are `φ y` iff `(u, v) ∈ ybStrip ...`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- The `k = 5` slice bound at a fixed free pair `(u, v)`. -/
theorem yb_k5_slice (ε : Fin 5 → Bool) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) (u v : ℝ) :
    ∫⁻ t : Fin 3 → ℝ, (yePiece (0 : Fin 5) 1 2 R c δ).indicator (fun x => φ (yeF ε x))
        (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) ≤
      ENNReal.ofReal (4 / (δ * R ^ 3)) *
        ∫⁻ y, (ybStrip ε R c δ y.1).indicator (fun _ => φ y) (u, v) := by
  set S : Set (Fin 3 → ℝ) :=
    (fun t => (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ)) ⁻¹' yePiece (0 : Fin 5) 1 2 R c δ with hSdef
  have hsnoc : Measurable fun t : Fin 3 → ℝ => (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) :=
    (yb_measurable_snoc (n := 4)).comp
      ((yb_measurable_snoc (n := 3)).comp (measurable_id.prodMk measurable_const) |>.prodMk measurable_const)
  have hS : MeasurableSet S := hsnoc (yb_measurableSet_yePiece _ _ _ R c δ)
  set w : ℝ × ℝ × ℝ := yeSgn (ε (Fin.last 4)) • cubicp v + yeSgn (ε (Fin.castSucc (Fin.last 3))) • cubicp u with hw
  set ε' : Fin 3 → Bool := fun i => ε (Fin.castSucc (Fin.castSucc i)) with hε'
  have hF : ∀ t : Fin 3 → ℝ, yeF ε (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) = w + yeF ε' t := by
    intro t
    rw [yb_yeF_snoc, yb_yeF_snoc, hw, add_assoc]
  set T : Set (ℝ × ℝ × ℝ) := {y | (u, v) ∈ ybStrip ε R c δ y.1} with hT
  have hTm : MeasurableSet T := by
    have h1 : Measurable fun y : ℝ × ℝ × ℝ =>
        (ybStrip ε R c δ y.1).indicator (fun _ => (1 : ℝ≥0∞)) (u, v) :=
      (yb_measurable_strip_ind ε R c δ).comp
        (f := fun y : ℝ × ℝ × ℝ => (y, ((u, v) : ℝ × ℝ))) (measurable_id.prodMk measurable_const)
    have : T = (fun y : ℝ × ℝ × ℝ => (ybStrip ε R c δ y.1).indicator (fun _ => (1 : ℝ≥0∞)) (u, v)) ⁻¹' {1} := by
      ext y
      simp only [hT, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      by_cases h : (u, v) ∈ ybStrip ε R c δ y.1 <;> simp [Set.indicator, h]
    rw [this]
    exact h1 (measurableSet_singleton _)
  have hSP : S ⊆ yePiece (0 : Fin 3) 1 2 R c δ := by
    intro t ht
    have h1 := (yb_piece_snoc (n := 1) (t := (Fin.snoc t u : Fin 4 → ℝ)) (u := v) ht).1
    exact (yb_piece_snoc (n := 0) (t := t) (u := u) h1).1
  have hST : ∀ t ∈ S, w + yeF ε' t ∈ T := by
    intro t ht
    rw [← hF]
    have h := yb_strip_cover ε ht
    have e3 : (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) 3 = u := rfl
    have e4 : (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) 4 = v := rfl
    rw [e3, e4] at h
    exact h
  have key := yb_triple_bound ε' hR hδ hS hSP w hTm hST φ hφ
  have hL : ∫⁻ t : Fin 3 → ℝ, (yePiece (0 : Fin 5) 1 2 R c δ).indicator (fun x => φ (yeF ε x))
        (Fin.snoc (Fin.snoc t u : Fin 4 → ℝ) v : Fin 5 → ℝ) = ∫⁻ t in S, φ (w + yeF ε' t) := by
    rw [← lintegral_indicator hS]
    congr 1
    funext t
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ yePiece (0 : Fin 5) 1 2 R c δ from h), hF]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ yePiece (0 : Fin 5) 1 2 R c δ from h)]
  have hR' : ∫⁻ y, (ybStrip ε R c δ y.1).indicator (fun _ => φ y) (u, v) = ∫⁻ y in T, φ y := by
    rw [← lintegral_indicator hTm]
    congr 1
  rw [hL, hR']
  exact key

end GwExponent.Algebra
