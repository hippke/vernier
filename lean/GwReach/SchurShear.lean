-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwReach.Shift

/-!
# Best-over-f ("Schur-projected", sheared) lineage on a rectangular (f, fd, fdd) lattice

Certified by an offline certification tool. A progressive-span SC stage (Vernier COH_SEGCOMB on an fftgrid child lattice with
steps `δ, s₁, s₂` in f, fd, fdd) is certified block by block: block `g` (centre `t_g`, length `T_g`) sees the
frequency offset `e + s t_g + q (t_g² / 2 + c_g)` at its centre (`c_g = T_g² / 40`: the linear part of the in-block
cubic), with `(e, s, q)` the offsets of the stage's rule template from the source. The certified law takes the
NEAREST node, i.e. `(e, s, q)` uniform on the centred box, and charges `|q| (t_g² / 2 + c_g)` in full.

The best-over-f lineage keeps the nearest fd and fdd node but picks the f node that minimises `|e + κ q|`
(`κ` a design constant of the stage). Its offset lies in the sheared cell `shearCell` below, which is a fundamental
cell of the SAME rectangular lattice (`isFundCell_shear`), so with the bank's uniform cell shift the offset is
uniform on it for every source (`shear_offset_uniform`, from `GwReach.map_offset_unif`). Then
`e + s t + q (h - 0) = (e + κ q) + s t + q (h - κ)` (`block_offset_shear`) and the block offset obeys the interval
bound the certifier evaluates (`sheared_freq_bound`). The child window of the next stage must cover the larger f
offset `|e| ≤ δ / 2 + |κ| s₂ / 2` (`child_offset_bound`).

* `isFundCell_shear`: `{(a, b, c) : b ∈ [b₀, b₀ + s₁), c ∈ [c₀, c₀ + s₂), a + κ c ∈ [a₀, a₀ + δ)}` is a fundamental cell of
  `δ ℤ × s₁ ℤ × s₂ ℤ` (every `κ`).
* `shear_offset_uniform`: shift uniform on the lattice box `[0, δ) × [0, s₁) × [0, s₂)`: the best-over-f offset of
  any source is uniform on the centred sheared cell.
* `block_offset_shear`, `sheared_freq_bound`, `child_offset_bound`: the identity and the two bounds used by the law.
-/

open MeasureTheory Set

namespace GwReach

/-- The rectangular lattice `δ ℤ × s₁ ℤ × s₂ ℤ` in (f, fd, fdd). -/
noncomputable def lat3 (δ s₁ s₂ : ℝ) : ℤ × ℤ × ℤ →+ ℝ × ℝ × ℝ :=
  (grid δ).prodMap ((grid s₁).prodMap (grid s₂))

lemma lat3_apply (δ s₁ s₂ : ℝ) (i j k : ℤ) : lat3 δ s₁ s₂ (i, j, k) = (i • δ, j • s₁, k • s₂) := rfl

/-- The sheared cell with corners `a₀, b₀, c₀` and shear `κ` (the nearest-node box for `κ = 0`). -/
def shearCell (δ s₁ s₂ κ a₀ b₀ c₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Ico b₀ (b₀ + s₁) ∧ p.2.2 ∈ Ico c₀ (c₀ + s₂) ∧ p.1 + κ * p.2.2 ∈ Ico a₀ (a₀ + δ)}

/-- **The sheared cell is a fundamental cell of the rectangular lattice**, for every shear `κ`. -/
theorem isFundCell_shear {δ s₁ s₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (κ a₀ b₀ c₀ : ℝ) :
    IsFundCell (lat3 δ s₁ s₂) (shearCell δ s₁ s₂ κ a₀ b₀ c₀) := by
  rintro ⟨x, y, z⟩
  obtain ⟨k, hk, hku⟩ := existsUnique_sub_zsmul_mem_Ico h₂ z c₀
  obtain ⟨j, hj, hju⟩ := existsUnique_sub_zsmul_mem_Ico h₁ y b₀
  obtain ⟨i, hi, hiu⟩ := existsUnique_sub_zsmul_mem_Ico hδ (x + κ * (z - k • s₂)) a₀
  refine ⟨(i, j, k), ?_, ?_⟩
  · show y - j • s₁ ∈ Ico b₀ (b₀ + s₁) ∧ z - k • s₂ ∈ Ico c₀ (c₀ + s₂) ∧
      x - i • δ + κ * (z - k • s₂) ∈ Ico a₀ (a₀ + δ)
    refine ⟨hj, hk, ?_⟩
    rw [show x - i • δ + κ * (z - k • s₂) = x + κ * (z - k • s₂) - i • δ by ring]
    exact hi
  · rintro ⟨i', j', k'⟩ hmem
    change y - j' • s₁ ∈ Ico b₀ (b₀ + s₁) ∧ z - k' • s₂ ∈ Ico c₀ (c₀ + s₂) ∧
      x - i' • δ + κ * (z - k' • s₂) ∈ Ico a₀ (a₀ + δ) at hmem
    obtain ⟨hj', hk', hi'⟩ := hmem
    have ek : k' = k := hku k' hk'
    have ej : j' = j := hju j' hj'
    subst ek ej
    have ei : i' = i := hiu i' (by
      show x + κ * (z - k' • s₂) - i' • δ ∈ Ico a₀ (a₀ + δ)
      rw [show x + κ * (z - k' • s₂) - i' • δ = x - i' • δ + κ * (z - k' • s₂) by ring]
      exact hi')
    subst ei
    rfl

lemma measurableSet_shearCell (δ s₁ s₂ κ a₀ b₀ c₀ : ℝ) : MeasurableSet (shearCell δ s₁ s₂ κ a₀ b₀ c₀) := by
  have hb : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_snd.fst
  have hc : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.snd
  have ha : Measurable fun p : ℝ × ℝ × ℝ => p.1 + κ * p.2.2 := measurable_fst.add (measurable_const.mul hc)
  exact (hb measurableSet_Ico).inter ((hc measurableSet_Ico).inter (ha measurableSet_Ico))

/-- Lebesgue measure on `ℝ × ℝ × ℝ` is translation and negation invariant (instance search does not find these
through the nested product: the Haar instance is obtained by unfolding the outer product, negation invariance from
Mathlib's finite-dimensional Haar instance). -/
instance volume3_isAddHaarMeasure : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

instance volume3_negInvariant : (volume : Measure (ℝ × ℝ × ℝ)).IsNegInvariant := inferInstance

/-- **Best-over-f offset is uniform on the sheared cell.** The bank shift `u` is uniform on the lattice box
`[0, δ) × [0, s₁) × [0, s₂)` (the shear-free cell with corners 0); for every source `θ`, the offset of `θ` from
the shifted lattice point whose centred SHEARED cell contains it is uniform on that cell. -/
theorem shear_offset_uniform {δ s₁ s₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (κ : ℝ) (θ : ℝ × ℝ × ℝ) :
    (cellUnif volume (shearCell δ s₁ s₂ 0 0 0 0)).map
        (fun u => cellRep (isFundCell_shear hδ h₁ h₂ κ (-(δ / 2)) (-(s₁ / 2)) (-(s₂ / 2))) (θ - u)) =
      cellUnif volume (shearCell δ s₁ s₂ κ (-(δ / 2)) (-(s₁ / 2)) (-(s₂ / 2))) :=
  map_offset_unif volume (isFundCell_shear hδ h₁ h₂ κ _ _ _) (isFundCell_shear hδ h₁ h₂ 0 0 0 0)
    (measurableSet_shearCell _ _ _ _ _ _ _) (measurableSet_shearCell _ _ _ _ _ _ _) θ

/-- The block frequency offset split by the shear constant (any `κ`). -/
lemma block_offset_shear (e s q t c κ : ℝ) :
    e + s * t + q * (t ^ 2 / 2 + c) = (e + κ * q) + s * t + q * (t ^ 2 / 2 + c - κ) := by ring

/-- **Interval bound of the sheared block offset** (offline certification tool, `schur_wsum`: `lo`, `hi`, `xm`): with
`e' ∈ [e₁, e₂]` (the cell in the sheared f coordinate), `a = s t ∈ [a₁, a₂]` (the fd cell times `t`) and
`|q| ≤ dd`, the offset `e' + a + q (h - κ)` is at most `max |e₁ + a₁ - dd |h - κ|| |e₂ + a₂ + dd |h - κ||` in modulus. -/
theorem sheared_freq_bound {e a q h κ e₁ e₂ a₁ a₂ dd : ℝ} (he : e ∈ Icc e₁ e₂) (ha : a ∈ Icc a₁ a₂)
    (hq : |q| ≤ dd) :
    |e + a + q * (h - κ)| ≤ max (abs (e₁ + a₁ - dd * abs (h - κ))) (abs (e₂ + a₂ + dd * abs (h - κ))) := by
  have hm : |q * (h - κ)| ≤ dd * |h - κ| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have h1 := neg_abs_le (q * (h - κ))
  have h2 := le_abs_self (q * (h - κ))
  apply abs_le_max_abs_abs <;> linarith [he.1, he.2, ha.1, ha.2]

/-- **Child window offset.** The source sits within `dₐ / 2` (in f) of its lineage parent; its best-over-f child
at shear `κ` has `|e + κ q| ≤ δ / 2` and `|q| ≤ s₂ / 2`, so the child's f offset from the source is
`|e| ≤ δ / 2 + |κ| s₂ / 2`, and from the parent at most `(dₐ + δ + |κ| s₂) / 2`. -/
theorem child_offset_bound {p e q κ dₐ δ s₂ : ℝ} (hp : |p| ≤ dₐ / 2) (he : |e + κ * q| ≤ δ / 2)
    (hq : |q| ≤ s₂ / 2) : |p + e| ≤ (dₐ + δ + |κ| * s₂) / 2 := by
  have hkq : |κ * q| ≤ |κ| * (s₂ / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h3 : |e| ≤ δ / 2 + |κ| * (s₂ / 2) := by
    have : e = (e + κ * q) - κ * q := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  calc |p + e| ≤ |p| + |e| := abs_add_le _ _
    _ ≤ (dₐ + δ + |κ| * s₂) / 2 := by linarith

end GwReach
