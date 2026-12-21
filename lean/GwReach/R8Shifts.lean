-- SPDX-License-Identifier: GPL-3.0-or-later
import GwReach.Shift

/-!
# Internal shift randomness gives uniform, independent offsets for every source

A two-stage StackSlide chain draws, independently of the
data and of each other:
* `w0 ~ U[0, δ0)`, `w1 ~ U[0, δ1)`: shifts of the stage-0 and stage-1 frequency grids (`δ_i` the grid spacings);
* `v ~ U[0, n D1)`: one shift common to the nested fd grids (stage 0 spacing `D0 = n D1`, stage 1 spacing `D1`);
* `u_s ~ U[0, 1)`, `s < M`: one sub-bin shift per segment (in bins).
The stage-`i` offsets of a source are: the frequency offset to the nearest stage-`i` grid point, the fd offset to
the centre of the fd cell containing the source, and per segment the residual `X_s(w_i, v) - u_s` mod 1 to the
nearest bin, where `X_s(w_i, v)` is ANY measurable function of the stage's shifts (the rule template's local
frequency on segment `s` in bins).

`the accompanying analysis`, `the accompanying analysis`: for every source (every `θf`, `θfd`, every `X`) the stage's offsets have
the law `U[-δ_i/2, δ_i/2) ⊗ U[-D_i/2, D_i/2) ⊗ U[-1/2, 1/2)^M` (independent, uniform).
These discharge the hypothesis `hmap` of `design_guarantee` for the two-stage shift structure.
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace GwReach

/-- `[a, a + n δ)` is tiled by the `n` grid translates `[a, a + δ) + j δ`, `j < n`. -/
theorem tile_Ico {δ : ℝ} (hδ : 0 < δ) (a : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ Ico a (a + n * δ) ↔
      ∃ j ∈ (Finset.range n).image (fun i : ℕ => (i : ℤ)), x - grid δ j ∈ Ico a (a + δ) := by
  simp only [grid_apply, zsmul_eq_mul, Finset.mem_image, Finset.mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have ht0 : 0 ≤ (x - a) / δ := div_nonneg (by linarith) hδ.le
    have htn : (x - a) / δ < n := by
      rw [div_lt_iff₀ hδ]
      linarith
    refine ⟨(⌊(x - a) / δ⌋₊ : ℤ), ⟨⌊(x - a) / δ⌋₊, (Nat.floor_lt ht0).2 htn, rfl⟩, ?_, ?_⟩
    · have h3 := Nat.floor_le ht0
      rw [le_div_iff₀ hδ] at h3
      push_cast
      linarith
    · have h3 := Nat.lt_floor_add_one ((x - a) / δ)
      rw [div_lt_iff₀ hδ] at h3
      push_cast
      linarith
  · rintro ⟨j, ⟨i, hi, rfl⟩, h1, h2⟩
    push_cast at h1 h2
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : ((i : ℝ) + 1) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hi' hδ.le
    have h5 : 0 ≤ (i : ℝ) * δ := mul_nonneg hi0 hδ.le
    constructor
    · linarith
    · nlinarith

lemma volume_Ico_ne_zero {a b : ℝ} (h : a < b) : volume (Ico a b) ≠ 0 := by
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 h) |>.ne'

lemma volume_Ico_ne_top (a b : ℝ) : volume (Ico a b) ≠ ∞ := by
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_ne_top

lemma cellUnif_Ico_isProb {a b : ℝ} (h : a < b) : IsProbabilityMeasure (cellUnif volume (Ico a b)) :=
  cellUnif_isProb volume (volume_Ico_ne_zero h) (volume_Ico_ne_top a b)

/-- **Nested fd grids.** A shift `v ~ U[0, n D)` (uniform on a cell of the coarse grid `nD ℤ`): the offset of any
fixed point to the centre of its cell in the FINE grid `D ℤ` is uniform on `[-D/2, D/2)`. -/
theorem grid_offset_uniform_nested {D : ℝ} (hD : 0 < D) (n : ℕ) (hn : 0 < n) (θ : ℝ) :
    (cellUnif volume (Ico 0 (n * D))).map (fun v => cellRep (isFundCell_Ico hD (-(D / 2))) (θ - v)) =
      cellUnif volume (Ico (-(D / 2)) (-(D / 2) + D)) := by
  have hnD : 0 < (n : ℝ) * D := mul_pos (Nat.cast_pos.2 hn) hD
  have hF0' : IsFundCell (grid ((n : ℝ) * D)) (Ico 0 ((n : ℝ) * D)) := by
    have := isFundCell_Ico hnD 0
    simpa using this
  have hF0 := isFundCell_Ico hnD (-(D / 2))
  have he : ∀ i : ℤ, grid ((n : ℝ) * D) i = grid D ((n : ℤ) * i) := by
    intro i
    simp only [grid_apply, zsmul_eq_mul]
    push_cast
    ring
  have hmap := map_offset_coarse volume (fun i => (n : ℤ) * i) he (isFundCell_Ico hD (-(D / 2))) hF0 hF0'
    measurableSet_Ico measurableSet_Ico measurableSet_Ico _ (tile_Ico hD (-(D / 2)) n) θ
  have hcard : ((Finset.range n).image (fun i : ℕ => (i : ℤ))).card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  unfold cellUnif
  rw [Measure.map_smul _ (measurable_offset _ measurableSet_Ico θ).aemeasurable, hmap, hcard, smul_smul]
  congr 1
  rw [Real.volume_Ico, Real.volume_Ico, sub_zero, ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast, show -(D / 2) + D - -(D / 2) = D by ring]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hnt), mul_comm (n : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hn0 hnt, mul_one]

/-- offset of `θ` to the centre of its cell in the grid `δ ℤ + w` -/
noncomputable def gridOff {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ℝ → ℝ :=
  fun w => cellRep (isFundCell_Ico hδ (-(δ / 2))) (θ - w)

lemma measurable_gridOff {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : Measurable (gridOff hδ θ) :=
  measurable_offset _ measurableSet_Ico θ

/-- per-segment sub-bin residuals relative to the reference `X x` (in bins) -/
noncomputable def subbin (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) : ℝ × ℝ → (Fin M → ℝ) → (Fin M → ℝ) :=
  fun x us s => cellRep (isFundCell_Ico one_pos (-(1 / 2))) (X x s - us s)

/-- The offsets of one stage: frequency offset, fd offset (fine grid, common coarse shift), per-segment
sub-bin residuals relative to the stage-dependent reference `X (w, v)`. -/
noncomputable def stageOffset {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (M : ℕ) (θf θfd : ℝ)
    (X : ℝ × ℝ → Fin M → ℝ) : (ℝ × ℝ) × (Fin M → ℝ) → (ℝ × ℝ) × (Fin M → ℝ) :=
  fun p => (Prod.map (gridOff hδ θf) (gridOff hD θfd) p.1, subbin M X p.1 p.2)

/-- The uniform offset law of one stage. -/
noncomputable def stageOffsetLaw (δ D : ℝ) (M : ℕ) : Measure ((ℝ × ℝ) × (Fin M → ℝ)) :=
  ((cellUnif volume (Ico (-(δ / 2)) (-(δ / 2) + δ))).prod (cellUnif volume (Ico (-(D / 2)) (-(D / 2) + D)))).prod
    (Measure.pi fun _ : Fin M => cellUnif volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)))

lemma measurable_subbin (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) (hX : Measurable X) :
    Measurable fun p : (ℝ × ℝ) × (Fin M → ℝ) => subbin M X p.1 p.2 := by
  refine measurable_pi_iff.mpr fun s => ?_
  have h1 : Measurable fun p : (ℝ × ℝ) × (Fin M → ℝ) => X p.1 s :=
    (measurable_pi_apply s).comp (hX.comp measurable_fst)
  have h2 : Measurable fun p : (ℝ × ℝ) × (Fin M → ℝ) => p.2 s := (measurable_pi_apply s).comp measurable_snd
  exact (measurable_rep _ measurableSet_Ico).comp (h1.sub h2)

lemma measurable_stageOffset {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (M : ℕ) (θf θfd : ℝ)
    (X : ℝ × ℝ → Fin M → ℝ) (hX : Measurable X) : Measurable (stageOffset hδ hD M θf θfd X) :=
  (((measurable_gridOff hδ θf).prodMap (measurable_gridOff hD θfd)).comp measurable_fst).prodMk
    (measurable_subbin M X hX)

/-- frequency and fd offsets: independent and uniform -/
lemma law_freq_fd {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) (θf θfd : ℝ) :
    ((cellUnif volume (Ico 0 δ)).prod (cellUnif volume (Ico 0 ((n : ℝ) * D)))).map
      (Prod.map (gridOff hδ θf) (gridOff hD θfd)) =
      (cellUnif volume (Ico (-(δ / 2)) (-(δ / 2) + δ))).prod
        (cellUnif volume (Ico (-(D / 2)) (-(D / 2) + D))) := by
  have hnD : 0 < (n : ℝ) * D := mul_pos (Nat.cast_pos.2 hn) hD
  have i1 := cellUnif_Ico_isProb hδ
  have i2 := cellUnif_Ico_isProb hnD
  rw [← Measure.map_prod_map _ _ (measurable_gridOff hδ θf) (measurable_gridOff hD θfd)]
  unfold gridOff
  rw [grid_offset_uniform hδ θf, grid_offset_uniform_nested hD n hn θfd]

/-- per-segment sub-bin residuals: independent and uniform, for every value of the reference -/
lemma law_subbin (M : ℕ) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) :
    (Measure.pi fun _ : Fin M => cellUnif volume (Ico (0 : ℝ) 1)).map (subbin M X x) =
      Measure.pi fun _ : Fin M => cellUnif volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) := by
  have h0 : IsFundCell (grid 1) (Ico (0 : ℝ) 1) := by
    have := isFundCell_Ico one_pos (0 : ℝ)
    simpa using this
  exact pi_offsets volume (fun _ => grid 1) (fun _ => Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1))
    (fun _ => Ico (0 : ℝ) 1) (fun _ => isFundCell_Ico one_pos (-(1 / 2))) (fun _ => h0)
    (fun _ => measurableSet_Ico) (fun _ => measurableSet_Ico)
    (fun _ => volume_Ico_ne_zero (by norm_num)) (fun _ => volume_Ico_ne_top _ _) (X x)

/-- **One stage**: frequency shift `w ~ U[0, δ)`, fd shift `v ~ U[0, Lv)` with `Lv = n D`, sub-bin shifts
`u ~ U[0,1)^M`, all independent: the stage's offsets have the product uniform law, for every source. -/
theorem stageOffset_law {δ D Lv : ℝ} (hδ : 0 < δ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) (hLv : Lv = n * D)
    (M : ℕ) (θf θfd : ℝ) (X : ℝ × ℝ → Fin M → ℝ) (hX : Measurable X) :
    (((cellUnif volume (Ico 0 δ)).prod (cellUnif volume (Ico 0 Lv))).prod
      (Measure.pi fun _ : Fin M => cellUnif volume (Ico (0 : ℝ) 1))).map (stageOffset hδ hD M θf θfd X) =
    stageOffsetLaw δ D M := by
  subst hLv
  have hnD : 0 < (n : ℝ) * D := mul_pos (Nat.cast_pos.2 hn) hD
  have i1 := cellUnif_Ico_isProb hδ
  have i2 := cellUnif_Ico_isProb hnD
  have i3 : IsProbabilityMeasure (cellUnif volume (Ico (0 : ℝ) 1)) := cellUnif_Ico_isProb one_pos
  have i4 : IsProbabilityMeasure (cellUnif volume (Ico (-(δ / 2)) (-(δ / 2) + δ))) :=
    cellUnif_Ico_isProb (by linarith)
  have i5 : IsProbabilityMeasure (cellUnif volume (Ico (-(D / 2)) (-(D / 2) + D))) :=
    cellUnif_Ico_isProb (by linarith)
  have i6 : IsProbabilityMeasure (cellUnif volume (Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1))) :=
    cellUnif_Ico_isProb (by norm_num)
  unfold stageOffset stageOffsetLaw
  exact map_skew _ _ _ _ (Prod.map (gridOff hδ θf) (gridOff hD θfd)) (subbin M X)
    ((measurable_gridOff hδ θf).prodMap (measurable_gridOff hD θfd)) (measurable_subbin M X hX)
    (law_freq_fd hδ hD n hn θf θfd) (law_subbin M X)

/-! ## The two stages of a two-stage chain on one shift space -/

/-- Internal shift randomness for a two-stage chain: `((w0, w1), v)` and the per-segment sub-bin shifts. -/
noncomputable def r8ShiftLaw (δ0 δ1 Lv : ℝ) (M : ℕ) : Measure (((ℝ × ℝ) × ℝ) × (Fin M → ℝ)) :=
  (((cellUnif volume (Ico 0 δ0)).prod (cellUnif volume (Ico 0 δ1))).prod (cellUnif volume (Ico 0 Lv))).prod
    (Measure.pi fun _ : Fin M => cellUnif volume (Ico (0 : ℝ) 1))

/-- the shifts used by stage 0: `((w0, v), u)` -/
def proj0 {M : ℕ} : ((ℝ × ℝ) × ℝ) × (Fin M → ℝ) → (ℝ × ℝ) × (Fin M → ℝ) :=
  Prod.map (Prod.map Prod.fst id) id

/-- the shifts used by stage 1: `((w1, v), u)` -/
def proj1 {M : ℕ} : ((ℝ × ℝ) × ℝ) × (Fin M → ℝ) → (ℝ × ℝ) × (Fin M → ℝ) :=
  Prod.map (Prod.map Prod.snd id) id

lemma law_proj0 {δ0 δ1 Lv : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hLv : 0 < Lv) (M : ℕ) :
    (r8ShiftLaw δ0 δ1 Lv M).map proj0 =
      ((cellUnif volume (Ico 0 δ0)).prod (cellUnif volume (Ico 0 Lv))).prod
        (Measure.pi fun _ : Fin M => cellUnif volume (Ico (0 : ℝ) 1)) := by
  have i1 := cellUnif_Ico_isProb h0
  have i2 := cellUnif_Ico_isProb h1
  have i3 := cellUnif_Ico_isProb hLv
  have i4 : IsProbabilityMeasure (cellUnif volume (Ico (0 : ℝ) 1)) := cellUnif_Ico_isProb one_pos
  unfold r8ShiftLaw proj0
  rw [← Measure.map_prod_map _ _ (measurable_fst.prodMap measurable_id) measurable_id,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.map_id, Measure.map_id]

lemma law_proj1 {δ0 δ1 Lv : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hLv : 0 < Lv) (M : ℕ) :
    (r8ShiftLaw δ0 δ1 Lv M).map proj1 =
      ((cellUnif volume (Ico 0 δ1)).prod (cellUnif volume (Ico 0 Lv))).prod
        (Measure.pi fun _ : Fin M => cellUnif volume (Ico (0 : ℝ) 1)) := by
  have i1 := cellUnif_Ico_isProb h0
  have i2 := cellUnif_Ico_isProb h1
  have i3 := cellUnif_Ico_isProb hLv
  have i4 : IsProbabilityMeasure (cellUnif volume (Ico (0 : ℝ) 1)) := cellUnif_Ico_isProb one_pos
  unfold r8ShiftLaw proj1
  rw [← Measure.map_prod_map _ _ (measurable_snd.prodMap measurable_id) measurable_id,
    ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_id, Measure.map_id]

/-- **Stage 0 of a two-stage chain** (fd spacing `D0 = n D1`, the shift cell of `v`): uniform independent offsets for
every source. -/
theorem r8_offsets_stage0 {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ) (hn : 0 < n)
    (M : ℕ) (θf θfd : ℝ) (X : ℝ × ℝ → Fin M → ℝ) (hX : Measurable X) :
    (r8ShiftLaw δ0 δ1 (n * D1) M).map
        (fun u => stageOffset h0 (mul_pos (Nat.cast_pos.2 hn) hD1) M θf θfd X (proj0 u)) =
      stageOffsetLaw δ0 (n * D1) M := by
  have hnD : 0 < (n : ℝ) * D1 := mul_pos (Nat.cast_pos.2 hn) hD1
  have hp : Measurable (@proj0 M) := (measurable_fst.prodMap measurable_id).prodMap measurable_id
  rw [show (fun u => stageOffset h0 hnD M θf θfd X (proj0 u)) = stageOffset h0 hnD M θf θfd X ∘ proj0 from rfl,
    ← Measure.map_map (measurable_stageOffset h0 hnD M θf θfd X hX) hp, law_proj0 h0 h1 hnD M]
  exact stageOffset_law h0 hnD 1 one_pos (by simp) M θf θfd X hX

/-- **Stage 1 of a two-stage chain** (fine fd grid `D1`, the same shift `v ~ U[0, n D1)`). -/
theorem r8_offsets_stage1 {δ0 δ1 D1 : ℝ} (h0 : 0 < δ0) (h1 : 0 < δ1) (hD1 : 0 < D1) (n : ℕ) (hn : 0 < n)
    (M : ℕ) (θf θfd : ℝ) (X : ℝ × ℝ → Fin M → ℝ) (hX : Measurable X) :
    (r8ShiftLaw δ0 δ1 (n * D1) M).map (fun u => stageOffset h1 hD1 M θf θfd X (proj1 u)) =
      stageOffsetLaw δ1 D1 M := by
  have hnD : 0 < (n : ℝ) * D1 := mul_pos (Nat.cast_pos.2 hn) hD1
  have hp : Measurable (@proj1 M) := (measurable_snd.prodMap measurable_id).prodMap measurable_id
  rw [show (fun u => stageOffset h1 hD1 M θf θfd X (proj1 u)) = stageOffset h1 hD1 M θf θfd X ∘ proj1 from rfl,
    ← Measure.map_map (measurable_stageOffset h1 hD1 M θf θfd X hX) hp, law_proj1 h0 h1 hnD M]
  exact stageOffset_law h1 hD1 n hn rfl M θf θfd X hX

end GwReach
