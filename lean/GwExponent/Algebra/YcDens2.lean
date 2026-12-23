-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcPieceDens
import GwExponent.Algebra.YcBox2Alg
import GwExponent.Algebra.YcBox2Count
import GwExponent.Algebra.YcMeas

/-!
# Yc package `YcDens2`: density of the sum of two points of one class (the `L⁴` test)

Statements (`3 ≤ k ≤ 5`, `yeNet ε ≠ 0`, distinct `a, b, m`, `R > 0`, `0 < δ ≤ 1/2`, `D = ycD k R δ`, `V = ycV k R δ`):
* `yc_pair_piece`: for pieces `P j`, `P l` and measurable `ψ ≥ 0`:
  `∫⁻_{x∈P j} ∫⁻_{x'∈P l} ψ(F x + F x') ≤ D V ∫⁻ ψ` (`sup(ρ_j * ρ_l) ≤ |P j| sup ρ_l`).
* `yc_class_density2`: with `ν = volume.restrict (ycClass a b m R δ J)`, for measurable `φ ≥ 0`:
  `∫⁻ φ(F p.1 + F p.2) d(ν ⊗ ν) ≤ ycN2 · D · V · ∫⁻ φ`.

Source: architect plan step 3 (EXTENSION.md B2 pair sums; Fubini + translation invariance).

Proof plan:
* `yc_pair_piece`: for fixed `x`, the inner integral is `∫⁻_{x'∈P l} ψ'(F x')` with `ψ' y = ψ (F x + y)` (measurable:
  `hψ.comp (measurable_const_add _)`), so by `yc_piece_density` it is `≤ ofReal D * ∫⁻ y, ψ (F x + y)`
  `= ofReal D * ∫⁻ ψ` (`lintegral_add_left_eq_self`; `volume` on `ℝ × ℝ × ℝ` is add-left-invariant,
  `Measure.prod.instIsAddLeftInvariant`). Then `lintegral_mono` and `setLIntegral_const`:
  `∫⁻_{P j} c = c * volume (P j) ≤ c * ofReal V` (`yc_piece_vol`, `mul_le_mul_left'`); `ENNReal.ofReal_mul`
  (`ycD_nonneg`) to merge constants.
* `yc_class_density2`: `Q = ycClass ..`, `S = Finset.Icc (-J) J`, `P j = yePiece a b m R (jR) δ`,
  `B j l = ycBox2 ε R j l`.
  1. `lintegral_prod _ (by measurability: (hφ.comp ((yc_yeF_measurable ε).comp measurable_fst |>.add
     ((yc_yeF_measurable ε).comp measurable_snd))).aemeasurable)`: the integral is
     `∫⁻_{x∈Q} ∫⁻_{x'∈Q} φ(F x + F x')`.
  2. Inner: `yc_lintegral_biUnion_le` gives `≤ ∑_{l∈S} ∫⁻_{x'∈P l} φ(F x + F x')`; outer: `lintegral_mono` then
     `yc_lintegral_biUnion_le` and `lintegral_finsetSum` (measurability of `x ↦ ∫⁻_{x'∈P l} ...`:
     `Measurable.lintegral_prod_right'` or `Measurable.setLIntegral`-style lemmas), giving
     `≤ ∑_{j∈S} ∑_{l∈S} ∫⁻_{x∈P j} ∫⁻_{x'∈P l} φ(F x + F x')`.
  3. For each `(j, l)`: on `P j × P l` the integrand equals `(B j l).indicator φ (F x + F x')` (`yc_box2_mem hk5 ε hε hR`,
     `Set.indicator_of_mem`, two nested `setLIntegral_congr_fun` with `yc_piece_measurableSet`), so by
     `yc_pair_piece` it is `≤ ofReal (D V) * ∫⁻ (B j l).indicator φ` (measurable: `hφ.indicator (yc_box2_measurableSet ..)`).
  4. `∑_{j,l} ofReal(DV) ∫⁻ (B j l).indicator φ = ofReal(DV) ∫⁻ ∑_{(j,l) ∈ S ×ˢ S} (B j l).indicator φ`
     (`Finset.sum_product'`, `Finset.mul_sum`, `lintegral_finsetSum`); pointwise
     `∑_{(j,l)} (B j l).indicator φ y ≤ φ y * ofReal ycN2` (`yc_box2_sum` with `S ×ˢ S`); `lintegral_mono`,
     `lintegral_mul_const`; merge constants with `ENNReal.ofReal_mul` (`ycN2 ≥ 0`, `ycD_nonneg`, `ycV_nonneg`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_pair_piece {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0)
    {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (c c' : ℝ) (ψ : ℝ × ℝ × ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x in yePiece a b m R c δ, ∫⁻ x' in yePiece a b m R c' δ, ψ (yeF ε x + yeF ε x') ≤
      ENNReal.ofReal (ycD k R δ * ycV k R δ) * ∫⁻ y, ψ y := by
  have hD := ycD_nonneg k hR hδ
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    inferInstanceAs (Measure.prod volume (Measure.prod volume volume)).IsAddLeftInvariant
  calc ∫⁻ x in yePiece a b m R c δ, ∫⁻ x' in yePiece a b m R c' δ, ψ (yeF ε x + yeF ε x')
      ≤ ∫⁻ _x in yePiece a b m R c δ, ENNReal.ofReal (ycD k R δ) * ∫⁻ y, ψ y := by
        refine lintegral_mono fun x => ?_
        have h := yc_piece_density hk3 hk5 ε hε hab ham hbm (c := c') hR hδ hδ2
          (fun y => ψ (yeF ε x + y)) (hψ.comp (measurable_const_add _))
        rwa [lintegral_add_left_eq_self (fun y => ψ y) (yeF ε x)] at h
    _ = volume (yePiece a b m R c δ) * (ENNReal.ofReal (ycD k R δ) * ∫⁻ y, ψ y) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ENNReal.ofReal (ycV k R δ) * (ENNReal.ofReal (ycD k R δ) * ∫⁻ y, ψ y) :=
        by gcongr; exact yc_piece_vol hk3 hk5 hab ham hbm hR hδ hδ2
    _ = _ := by
        rw [ENNReal.ofReal_mul hD, mul_comm (ENNReal.ofReal (ycD k R δ)) (ENNReal.ofReal (ycV k R δ)),
          mul_assoc]

theorem yc_class_density2 {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0)
    {a b m : Fin k} (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (J : ℕ) (φ : ℝ × ℝ × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p, φ (yeF ε p.1 + yeF ε p.2) ∂((volume.restrict (ycClass a b m R δ J)).prod
        (volume.restrict (ycClass a b m R δ J))) ≤
      ENNReal.ofReal (ycN2 * ycD k R δ * ycV k R δ) * ∫⁻ y, φ y := by
  classical
  set S : Finset ℤ := Finset.Icc (-(J : ℤ)) (J : ℤ) with hS
  set P : ℤ → Set (Fin k → ℝ) := fun j => yePiece a b m R ((j : ℝ) * R) δ with hP
  set B : ℤ × ℤ → Set (ℝ × ℝ × ℝ) := fun p => ycBox2 ε R p.1 p.2 with hB
  have hQ : ycClass a b m R δ J = ⋃ j ∈ S, P j := rfl
  have hFm := yc_yeF_measurable ε
  have hG : Measurable fun p : (Fin k → ℝ) × (Fin k → ℝ) => φ (yeF ε p.1 + yeF ε p.2) :=
    hφ.comp ((hFm.comp measurable_fst).add (hFm.comp measurable_snd))
  have hD := ycD_nonneg k hR hδ
  have hV := ycV_nonneg k hR.le hδ.le
  have hN : (0 : ℝ) ≤ ycN2 := by norm_num [ycN2]
  -- Step 1: Fubini
  rw [lintegral_prod _ hG.aemeasurable, hQ]
  -- Step 2: union bounds
  have step2 : ∫⁻ x in ⋃ j ∈ S, P j, ∫⁻ x' in ⋃ l ∈ S, P l, φ (yeF ε x + yeF ε x') ≤
      ∑ j ∈ S, ∑ l ∈ S, ∫⁻ x in P j, ∫⁻ x' in P l, φ (yeF ε x + yeF ε x') := by
    calc ∫⁻ x in ⋃ j ∈ S, P j, ∫⁻ x' in ⋃ l ∈ S, P l, φ (yeF ε x + yeF ε x')
        ≤ ∫⁻ x in ⋃ j ∈ S, P j, ∑ l ∈ S, ∫⁻ x' in P l, φ (yeF ε x + yeF ε x') :=
          lintegral_mono fun x => yc_lintegral_biUnion_le _ S P _
      _ ≤ ∑ j ∈ S, ∫⁻ x in P j, ∑ l ∈ S, ∫⁻ x' in P l, φ (yeF ε x + yeF ε x') :=
          yc_lintegral_biUnion_le _ S P _
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_finsetSum]
          intro l _
          exact (Measurable.lintegral_prod_right' (ν := volume.restrict (P l)) hG)
  -- Step 3: each pair of pieces
  have step3 : ∀ j ∈ S, ∀ l ∈ S, ∫⁻ x in P j, ∫⁻ x' in P l, φ (yeF ε x + yeF ε x') ≤
      ENNReal.ofReal (ycD k R δ * ycV k R δ) * ∫⁻ y, (B (j, l)).indicator φ y := by
    intro j _ l _
    have hind : Measurable ((B (j, l)).indicator φ) := hφ.indicator (yc_box2_measurableSet ε R j l)
    refine le_trans (le_of_eq ?_) (yc_pair_piece hk3 hk5 ε hε hab ham hbm hR hδ hδ2
      ((j : ℝ) * R) ((l : ℝ) * R) _ hind)
    refine setLIntegral_congr_fun (yc_piece_measurableSet a b m R _ δ) fun x hx => ?_
    refine setLIntegral_congr_fun (yc_piece_measurableSet a b m R _ δ) fun x' hx' => ?_
    rw [Set.indicator_of_mem (yc_box2_mem hk5 ε hε hR j l hx hx')]
  -- Step 4: overlap count
  calc _ ≤ ∑ j ∈ S, ∑ l ∈ S, ∫⁻ x in P j, ∫⁻ x' in P l, φ (yeF ε x + yeF ε x') := step2
    _ ≤ ∑ j ∈ S, ∑ l ∈ S, ENNReal.ofReal (ycD k R δ * ycV k R δ) * ∫⁻ y, (B (j, l)).indicator φ y :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => step3 j hj l hl
    _ = ENNReal.ofReal (ycD k R δ * ycV k R δ) * ∫⁻ y, ∑ p ∈ S ×ˢ S, (B p).indicator φ y := by
        rw [← Finset.sum_product' (f := fun j l => ENNReal.ofReal (ycD k R δ * ycV k R δ) *
          ∫⁻ y, (B (j, l)).indicator φ y), ← Finset.mul_sum,
          lintegral_finsetSum _ (fun p _ => hφ.indicator (yc_box2_measurableSet ε R p.1 p.2))]
    _ ≤ ENNReal.ofReal (ycD k R δ * ycV k R δ) * ∫⁻ y, φ y * ENNReal.ofReal ycN2 := by
        gcongr with y
        have h1 : ∑ p ∈ S ×ˢ S, (B p).indicator φ y =
            φ y * ∑ p ∈ S ×ˢ S, (B p).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hy : y ∈ B p <;> simp [Set.indicator, hy]
        rw [h1]
        exact mul_le_mul_right (yc_box2_sum ε hε R y (S ×ˢ S)) _
    _ = _ := by
        rw [lintegral_mul_const _ hφ, show ycN2 * ycD k R δ * ycV k R δ =
          ycN2 * (ycD k R δ * ycV k R δ) by ring, ENNReal.ofReal_mul hN]
        ring

end GwExponent.Algebra
