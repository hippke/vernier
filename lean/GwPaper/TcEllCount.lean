-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcSuppImage
import GwPaper.TcCellImage
import GwPaper.TcEllCover

/-!
# TcEllCount: child count of a `minkowski_ellipsoid` window for every shift (package of Tc, group Ct)

Statement `tc_ellipsoid_count`: in the child's c space (child lattice `bccHom N + s`, any shift `s`), the lattice
points `q` with `q - y ∈ E` (support form, `E = E_c` of `children.c`, centred at the parent's child coordinates `y`)
number at most `(π/3) |det R|`, where `R Rᵀ` dominates the outer ellipsoid `(1 + 1/t) E + (1 + t)(5/4) I` of
`E ⊕ (covering ball of the child cell)`. This is the packing argument of `twins_bank.children_bound`
(`m_max = ⌊vol/cell⌋ + 1`, `conform_children`): the child cells `q + F` are disjoint, have volume 4 each, and lie
in `y + E ⊕ truncOct ⊆ y + R · ball`, of volume `(4π/3) |det R|`. For row `smb-b2500_It_1Ct_wopt` (stage 1):
`det((1 + 1/t) E + (1 + t) 1.25 I) = 1.19347e7` at `t = 12.115`, bound `3617.7`, below the plan's
`m_max = 4290`; the box form via `tc_parity_count` would give only `7014`.

Proof plan (40-80 lines).
1. `obtain ⟨F, hF, hFm, hsub, -⟩ := tb_exists_fundCell`; `tb_volume_fundCell` gives `volume F = 4`.
2. For `k ∈ S` and `x ∈ F`: `z = bccHom k + s + x - y` satisfies, for all `a`, `⟨a, z⟩² ≤ qform (R Rᵀ) a`:
   `tc_ellipsoid_sum_aux` with `x' = bccHom k + s - y` (`hS k hk`) and `y' = x`
   (`tc_truncOct_ellip 1 x (hsub hx)`, `Matrix.one_mulVec`, `Matrix.mul_one`, `Matrix.transpose_one`:
   `qform ((5/4) • 1) a = 5/4 · sqn a`, via `tc_qform_eq_dot`), then `tc_qform_add_smul` and `hdom a`.
3. So `cellImg 1 (-y) s F k ⊆ (fun v => R *ᵥ v) '' {v | sqn v ≤ 1}` (`tc_supp_image R hR z`; `cellImg` with `A = 1`,
   `O = -y`: `-y + 1 *ᵥ (bccHom k + s + x) = z`).
4. Volumes: `volume (R '' ball) = ofReal |det R| * ofReal (4π/3)` (`MeasureTheory.Measure.addHaar_image_linearMap`
   with `Matrix.toLin' R`, `LinearMap.det_toLin'`; `tb_ball_volume 1`, `one_pow`, `sqn` ball `{sqn v ≤ 1 ^ 2}`).
   Each cell has volume `4` (`tc_cell_volume` with `A = 1`, `det_one`); disjoint (`tc_cell_disjoint`);
   `measure_biUnion_finset` + `measure_mono` give `S.card * 4 ≤ ofReal |det R| * ofReal (4π/3)` in `ℝ≥0∞`.
5. Convert to `ℝ` (`ENNReal.ofReal_mul`, `ENNReal.ofReal_le_ofReal_iff`, `Real.pi_pos`) and rearrange
   (`4π/3 |det R| = π/3 · 4 |det R|`; the statement is `card * 4 ≤ 4π/3 · |det R|`).
-/

open Matrix MeasureTheory Real

namespace GwPaper.Ct

theorem tc_ellipsoid_count (E R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.det ≠ 0) (t : ℝ) (ht : 0 < t)
    (hdom : ∀ a : Fin 3 → ℝ, (1 + 1 / t) * qform E a + (1 + t) * (5 / 4 * sqn a) ≤ qform (R * R.transpose) a)
    (y s : Fin 3 → ℝ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ k ∈ S, ∀ a : Fin 3 → ℝ, (∑ i, a i * (bccHom k + s - y) i) ^ 2 ≤ qform E a) :
    (S.card : ℝ) * 4 ≤ 4 * π / 3 * |R.det| := by
  obtain ⟨F, hF, hFm, hsub, -⟩ := tb_exists_fundCell
  have hvolF : volume F = 4 := tb_volume_fundCell F hF hFm
  set B : Set (Fin 3 → ℝ) := {v | sqn v ≤ (1 : ℝ) ^ 2} with hB
  set U : Set (Fin 3 → ℝ) := (fun v => R *ᵥ v) '' B with hU
  have hcell : ∀ k ∈ S, cellImg 1 (-y) s F k ⊆ U := by
    intro k hk
    rintro w ⟨x, hx, rfl⟩
    have hz : ∀ a : Fin 3 → ℝ, (∑ i, a i * ((bccHom k + s - y) + x) i) ^ 2 ≤
        qform (R * R.transpose) a := by
      have h0 := tc_ellipsoid_sum_aux E ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (bccHom k + s - y) x
        (hS k hk) (by
          intro a
          have := tc_truncOct_ellip 1 x (hsub hx) a
          simpa [Matrix.one_mulVec, Matrix.mul_one, Matrix.transpose_one] using this) t ht
      intro a
      refine (h0 a).trans ?_
      rw [tc_qform_add_smul]
      have h2 : qform ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a = 5 / 4 * sqn a := by
        rw [tc_qform_eq_dot]
        simp [sqn, dotProduct, sq, Matrix.smul_mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h3 := hdom a
      rw [h2]
      exact h3
    obtain ⟨h1, h2⟩ := tc_supp_image R hR _ hz
    refine ⟨R⁻¹ *ᵥ ((bccHom k + s - y) + x), ?_, ?_⟩
    · simpa [hB] using h1
    · simp only [h2]
      rw [Matrix.one_mulVec]
      abel
  have hdet1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by simp
  have hcv : ∀ k, MeasurableSet (cellImg 1 (-y) s F k) ∧ volume (cellImg 1 (-y) s F k) = 4 := by
    intro k
    obtain ⟨h1, h2⟩ := tc_cell_volume 1 hdet1 (-y) s F hFm k
    refine ⟨h1, ?_⟩
    rw [h2, hvolF]
    simp
  have hpd : (↑S : Set (Fin 3 → ℤ)).PairwiseDisjoint (fun k => cellImg 1 (-y) s F k) := by
    intro k _ k' _ hkk
    exact tc_cell_disjoint 1 hdet1 (-y) s F hF k k' hkk
  have hUvol : volume U = ENNReal.ofReal |R.det| * ENNReal.ofReal (4 * π / 3) := by
    have h1 := MeasureTheory.Measure.addHaar_image_linearMap (volume : Measure (Fin 3 → ℝ))
      (Matrix.toLin' R) B
    have h2 : (⇑(Matrix.toLin' R)) '' B = U := by
      rw [hU]; rfl
    rw [h2, LinearMap.det_toLin'] at h1
    rw [h1, hB, tb_ball_volume 1 zero_le_one]
    norm_num
  have hle : volume (⋃ k ∈ S, cellImg 1 (-y) s F k) ≤ volume U :=
    measure_mono (Set.iUnion₂_subset hcell)
  rw [measure_biUnion_finset hpd (fun k _ => (hcv k).1)] at hle
  have hsum : ∑ k ∈ S, volume (cellImg 1 (-y) s F k) = (S.card : ENNReal) * 4 := by
    rw [Finset.sum_congr rfl (fun k _ => (hcv k).2)]
    simp
  rw [hsum, hUvol] at hle
  have hpi : 0 ≤ 4 * π / 3 := by positivity
  have hle2 : ENNReal.ofReal ((S.card : ℝ) * 4) ≤ ENNReal.ofReal (|R.det| * (4 * π / 3)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
    have : ENNReal.ofReal (S.card : ℝ) = (S.card : ENNReal) := by simp
    rw [this]
    simpa using hle
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle2
  linarith

end GwPaper.Ct
