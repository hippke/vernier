-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# Random shifts — the offset of a fixed source in a randomly shifted lattice is uniform

Setting: an additive group `G` with a translation- and negation-invariant measure `μ` (Lebesgue measure on `ℝ` or
`ℝ^d`), a lattice given by an additive map `L : ι →+ G` from a countable group `ι` (`ℤ`, `ℤ^d`), and a fundamental
cell `F` of it (`IsFundCell L F`: every point has exactly one lattice translate in `F`; for a grid of spacing `δ` on
`ℝ`, `F = [-δ/2, δ/2)` is the cell of the nearest grid point; for a 3-d lattice the half-open Voronoi cell).

A search shifts its grid by an internal random vector `u` drawn uniformly on a (possibly different) fundamental cell
`F'`. The rule template of a source `θ` is the shifted grid point `u + L i` whose cell contains `θ`; its offset
`θ - u - L i` is `cellRep hF (θ - u)`.

* `map_offset`: `(μ|F').map (u ↦ cellRep hF (θ - u)) = μ|F` for EVERY `θ` (no prior on the source position).
* `map_offset_unif`: the same for the normalised uniform laws `cellUnif`.
* `map_rep_tile`, `map_offset_coarse`: the shift is uniform on a cell of a COARSER lattice (nested grids sharing
 one shift, e.g. the spin-down grids of successive stages): the offset in the fine grid is still uniform on the fine cell.
* `pi_offsets`: independent shifts per component (stage, segment) give independent uniform offsets: the joint law of
 the offsets is the product of the uniform laws on the cells.
* `map_skew`: a skew product — the offsets of the second block may be taken relative to reference points that depend
 on the first block (e.g. the sub-bin residual of segment `s` taken relative to `X_s(w, v)`, a function of the
 stage's frequency and spin-down shifts); if for every value of the first block the conditional law is the same, the joint
 law is the product (independence).
* `map_fst_comp`: marginalisation (a stage's offsets do not use the other stages' shifts).
* `lintegral_offset`: the average of any function of the offset over the shifts equals its average over the uniform
 offset law — so the power for every source equals the average over offsets.
* `isFundCell_Ico`: the 1-d grid `δ ℤ` has every `[a, a + δ)` as fundamental cell.
-/

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace GwReach

section Lattice

variable {G : Type*} [AddCommGroup G] {ι : Type*} [AddCommGroup ι]

/-- `F` is a fundamental cell of the lattice `L`: every point has exactly one lattice translate in `F`. -/
def IsFundCell (L : ι →+ G) (F : Set G) : Prop := ∀ g : G, ∃! i : ι, g - L i ∈ F

variable {L : ι →+ G} {F : Set G}

/-- index of the lattice translate that brings `g` into `F` -/
noncomputable def cellIdx (hF : IsFundCell L F) (g : G) : ι := (hF g).exists.choose

/-- the representative of `g` in `F` (the offset of `g` from the lattice point whose cell contains it) -/
noncomputable def cellRep (hF : IsFundCell L F) (g : G) : G := g - L (cellIdx hF g)

lemma cellRep_mem (hF : IsFundCell L F) (g : G) : cellRep hF g ∈ F := (hF g).exists.choose_spec

lemma cellIdx_eq (hF : IsFundCell L F) {g : G} {i : ι} (h : g - L i ∈ F) : cellIdx hF g = i :=
  (hF g).unique (cellRep_mem hF g) h

lemma cellRep_eq (hF : IsFundCell L F) {g : G} {i : ι} (h : g - L i ∈ F) : cellRep hF g = g - L i := by
  unfold cellRep
  rw [cellIdx_eq hF h]

/-- The representative is lattice invariant. -/
lemma cellRep_sub_lattice (hF : IsFundCell L F) (g : G) (i : ι) : cellRep hF (g - L i) = cellRep hF g := by
  have h : g - L i - L (cellIdx hF g - i) ∈ F := by
    have : g - L i - L (cellIdx hF g - i) = cellRep hF g := by
      unfold cellRep
      rw [map_sub]
      abel
    rw [this]
    exact cellRep_mem hF g
  rw [cellRep_eq hF h]
  unfold cellRep
  rw [map_sub]
  abel

lemma preimage_rep (hF : IsFundCell L F) (A : Set G) :
    cellRep hF ⁻¹' A = ⋃ i, (fun x => x - L i) ⁻¹' (F ∩ A) := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_inter_iff]
  constructor
  · intro h
    exact ⟨cellIdx hF x, cellRep_mem hF x, h⟩
  · rintro ⟨i, hiF, hiA⟩
    rw [cellRep_eq hF hiF]
    exact hiA

lemma preimage_offset (hF : IsFundCell L F) (θ : G) (A : Set G) :
    (fun u => cellRep hF (θ - u)) ⁻¹' A = ⋃ i, (fun u => θ - u - L i) ⁻¹' (F ∩ A) := by
  ext u
  have := congrArg (fun S => (θ - u) ∈ S) (preimage_rep hF A)
  simp only [mem_preimage, mem_iUnion, mem_inter_iff] at this ⊢
  exact Iff.of_eq this

variable [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G] [MeasurableSub₂ G] [Countable ι]

lemma measurable_rep (hF : IsFundCell L F) (hFm : MeasurableSet F) : Measurable (cellRep hF) := by
  intro A hA
  rw [preimage_rep hF A]
  exact MeasurableSet.iUnion fun i => (measurable_id.sub measurable_const) (hFm.inter hA)

lemma measurable_offset (hF : IsFundCell L F) (hFm : MeasurableSet F) (θ : G) :
    Measurable (fun u => cellRep hF (θ - u)) :=
  (measurable_rep hF hFm).comp (measurable_const.sub measurable_id)

variable (μ : Measure G) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- **Offset lemma.** If the shift `u` is distributed as `μ` restricted to a fundamental cell `F'`, the offset
`cellRep hF (θ - u)` of any fixed point `θ` is distributed as `μ` restricted to the cell `F`. -/
theorem map_offset {F' : Set G} (hF : IsFundCell L F) (hF' : IsFundCell L F') (hFm : MeasurableSet F)
    (hF'm : MeasurableSet F') (θ : G) :
    (μ.restrict F').map (fun u => cellRep hF (θ - u)) = μ.restrict F := by
  ext A hA
  have hpre := (measurable_offset hF hFm θ) hA
  rw [Measure.map_apply (measurable_offset hF hFm θ) hA, Measure.restrict_apply hpre,
    Measure.restrict_apply hA, preimage_offset hF θ A, iUnion_inter]
  -- the pieces `P i` (shifts whose rule template is the `i`-th grid point and whose offset lies in `A`)
  set P : ι → Set G := fun i => (fun u => θ - u - L i) ⁻¹' (F ∩ A) ∩ F' with hP
  -- and their images `Q i` under the measure-preserving involution `x ↦ θ - L i - x`
  set Q : ι → Set G := fun i => (F ∩ A) ∩ (fun x => θ - x - L i) ⁻¹' F' with hQ
  have hmeasP : ∀ i, MeasurableSet (P i) := fun i =>
    ((measurable_const.sub measurable_id).sub measurable_const (hFm.inter hA)).inter hF'm
  have hmeasQ : ∀ i, MeasurableSet (Q i) := fun i =>
    (hFm.inter hA).inter (((measurable_const.sub measurable_id).sub measurable_const) hF'm)
  have hdisjP : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.2 fun u hu hu' => hij ?_
    exact (hF (θ - u)).unique hu.1.1 hu'.1.1
  have hdisjQ : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hx hx' => hij ?_
    exact (hF' (θ - x)).unique hx.2 hx'.2
  have hPQ : ∀ i, μ (P i) = μ (Q i) := by
    intro i
    have hpres := Measure.measurePreserving_sub_left μ (θ - L i)
    have hset : Q i = (fun x => (θ - L i) - x) ⁻¹' (P i) := by
      ext x
      simp only [hP, hQ, mem_preimage, mem_inter_iff]
      have e1 : θ - (θ - L i - x) - L i = x := by abel
      have e2 : θ - L i - x = θ - x - L i := by abel
      rw [e1, e2]
    rw [hset, hpres.measure_preimage (hmeasP i).nullMeasurableSet]
  have hcover : (⋃ i, Q i) = F ∩ A := by
    ext x
    simp only [hQ, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨i, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨i, hi, _⟩ := hF' (θ - x)
      exact ⟨i, hx, hi⟩
  calc μ (⋃ i, P i) = ∑' i, μ (P i) := measure_iUnion hdisjP hmeasP
    _ = ∑' i, μ (Q i) := by simp_rw [hPQ]
    _ = μ (⋃ i, Q i) := (measure_iUnion hdisjQ hmeasQ).symm
    _ = μ (A ∩ F) := by rw [hcover, inter_comm]

/-- Two fundamental cells have the same measure. -/
theorem measure_fundCell_eq {F' : Set G} (hF : IsFundCell L F) (hF' : IsFundCell L F') (hFm : MeasurableSet F)
    (hF'm : MeasurableSet F') : μ F' = μ F := by
  have h := congrArg (fun m : Measure G => m univ) (map_offset μ hF hF' hFm hF'm 0)
  beta_reduce at h
  rwa [Measure.map_apply (measurable_offset hF hFm 0) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h

/-- The uniform law on a cell. -/
noncomputable def cellUnif (F : Set G) : Measure G := (μ F)⁻¹ • μ.restrict F

lemma cellUnif_isProb {F : Set G} (h0 : μ F ≠ 0) (hfin : μ F ≠ ∞) : IsProbabilityMeasure (cellUnif μ F) := by
  constructor
  simp only [cellUnif, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 hfin

/-- **Offset lemma, uniform laws.** -/
theorem map_offset_unif {F' : Set G} (hF : IsFundCell L F) (hF' : IsFundCell L F') (hFm : MeasurableSet F)
    (hF'm : MeasurableSet F') (θ : G) :
    (cellUnif μ F').map (fun u => cellRep hF (θ - u)) = cellUnif μ F := by
  unfold cellUnif
  rw [Measure.map_smul _ (measurable_offset hF hFm θ).aemeasurable, map_offset μ hF hF' hFm hF'm θ,
    measure_fundCell_eq μ hF hF' hFm hF'm]

/-- A set tiled by the lattice translates `F + L j`, `j ∈ S`: the representative map pushes `μ` on the tile to
`|S|` times `μ` on the cell. -/
theorem map_rep_tile (hF : IsFundCell L F) (hFm : MeasurableSet F) {T : Set G} (hTm : MeasurableSet T)
    (S : Finset ι) (hT : ∀ x, x ∈ T ↔ ∃ j ∈ S, x - L j ∈ F) :
    (μ.restrict T).map (cellRep hF) = (S.card : ℝ≥0∞) • μ.restrict F := by
  ext A hA
  have hpre := (measurable_rep hF hFm) hA
  rw [Measure.map_apply (measurable_rep hF hFm) hA, Measure.restrict_apply hpre, Measure.smul_apply,
    Measure.restrict_apply hA, smul_eq_mul]
  have hset : cellRep hF ⁻¹' A ∩ T = ⋃ j ∈ S, (fun x => x - L j) ⁻¹' (F ∩ A) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxA, hxT⟩
      obtain ⟨j, hj, hjF⟩ := (hT x).1 hxT
      refine ⟨j, hj, hjF, ?_⟩
      rw [← cellRep_eq hF hjF]
      exact hxA
    · rintro ⟨j, hj, hjF, hjA⟩
      refine ⟨?_, (hT x).2 ⟨j, hj, hjF⟩⟩
      rw [cellRep_eq hF hjF]
      exact hjA
  have hdisj : (S : Set ι).PairwiseDisjoint (fun j => (fun x => x - L j) ⁻¹' (F ∩ A)) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x hx hx' => hij ?_
    exact (hF x).unique hx.1 hx'.1
  have hmeas : ∀ j ∈ S, MeasurableSet ((fun x => x - L j) ⁻¹' (F ∩ A)) := fun j _ =>
    (measurable_id.sub measurable_const) (hFm.inter hA)
  rw [hset, measure_biUnion_finset hdisj hmeas]
  have htr : ∀ j, μ ((fun x => x - L j) ⁻¹' (F ∩ A)) = μ (A ∩ F) := by
    intro j
    have : (fun x => x - L j) = (fun x => -L j + x) := by
      funext x
      abel
    rw [this, measure_preimage_add, inter_comm]
  simp_rw [htr]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **Nested grids.** The shift is uniform on a fundamental cell `F0'` of a coarse lattice `L0` (a sublattice of
`L`: every `L0 i` is some `L (e i)`), and some fundamental cell `F0` of `L0` is tiled by the `|S|` fine cells
`F + L j`. Then the offset of any fixed point with respect to the FINE lattice is uniform on the fine cell. -/
theorem map_offset_coarse {L0 : ι →+ G} {F0 F0' : Set G} (e : ι → ι) (he : ∀ i, L0 i = L (e i))
    (hF : IsFundCell L F) (hF0 : IsFundCell L0 F0) (hF0' : IsFundCell L0 F0') (hFm : MeasurableSet F)
    (hF0m : MeasurableSet F0) (hF0'm : MeasurableSet F0')
    (S : Finset ι) (hT : ∀ x, x ∈ F0 ↔ ∃ j ∈ S, x - L j ∈ F) (θ : G) :
    (μ.restrict F0').map (fun u => cellRep hF (θ - u)) = (S.card : ℝ≥0∞) • μ.restrict F := by
  have hfac : (fun u => cellRep hF (θ - u)) = cellRep hF ∘ (fun u => cellRep hF0 (θ - u)) := by
    funext u
    show cellRep hF (θ - u) = cellRep hF (cellRep hF0 (θ - u))
    have h1 : cellRep hF0 (θ - u) = (θ - u) - L (e (cellIdx hF0 (θ - u))) := by
      unfold cellRep
      rw [he]
    rw [h1, cellRep_sub_lattice]
  rw [hfac, ← Measure.map_map (measurable_rep hF hFm) (measurable_offset hF0 hF0m θ),
    map_offset μ hF0 hF0' hF0m hF0'm θ, map_rep_tile μ hF hFm hF0m S hT]

end Lattice

/-! ## Independence: products, skew products, marginals -/

section Indep

/-- Independent components: the offsets of independent uniform shifts are independent and uniform. -/
theorem pi_offsets {J : Type*} [Fintype J] {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    [MeasurableNeg G] [MeasurableSub₂ G] {ι : Type*} [AddCommGroup ι] [Countable ι]
    (μ : Measure G) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : J → ι →+ G) (F F' : J → Set G) (hF : ∀ j, IsFundCell (L j) (F j)) (hF' : ∀ j, IsFundCell (L j) (F' j))
    (hFm : ∀ j, MeasurableSet (F j)) (hF'm : ∀ j, MeasurableSet (F' j))
    (h0 : ∀ j, μ (F j) ≠ 0) (hfin : ∀ j, μ (F j) ≠ ∞) (θ : J → G) :
    (Measure.pi fun j => cellUnif μ (F' j)).map (fun u j => cellRep (hF j) (θ j - u j)) =
      Measure.pi fun j => cellUnif μ (F j) := by
  have : ∀ j, SigmaFinite ((cellUnif μ (F' j)).map (fun u => cellRep (hF j) (θ j - u))) := by
    intro j
    rw [map_offset_unif μ (hF j) (hF' j) (hFm j) (hF'm j) (θ j)]
    have := cellUnif_isProb μ (h0 j) (hfin j)
    infer_instance
  rw [Measure.pi_map_pi (fun j => (measurable_offset (hF j) (hFm j) (θ j)).aemeasurable)]
  congr 1
  funext j
  exact map_offset_unif μ (hF j) (hF' j) (hFm j) (hF'm j) (θ j)

/-- **Skew product.** If `x ~ ν1` and `y ~ ν2` are independent, `f x ~ ρ1`, and for EVERY `x` the map `g x` sends
`ν2` to the same law `ρ2`, then `(f x, g x y) ~ ρ1 ⊗ ρ2` (in particular the two blocks are independent). -/
theorem map_skew {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace B] (ν1 : Measure X) (ν2 : Measure Y) [SFinite ν2] [SFinite ν1]
    (ρ1 : Measure A) (ρ2 : Measure B) [SigmaFinite ρ1] [SigmaFinite ρ2]
    (f : X → A) (g : X → Y → B) (hf : Measurable f) (hg : Measurable fun p : X × Y => g p.1 p.2)
    (h1 : ν1.map f = ρ1) (h2 : ∀ x, ν2.map (g x) = ρ2) :
    (ν1.prod ν2).map (fun p => (f p.1, g p.1 p.2)) = ρ1.prod ρ2 := by
  have hmeas : Measurable fun p : X × Y => (f p.1, g p.1 p.2) := (hf.comp measurable_fst).prodMk hg
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht))]
  have hgx : ∀ x, Measurable (g x) := fun x => hg.comp measurable_prodMk_left
  have hsec : ∀ x, ν2 (Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t))) =
      (f ⁻¹' s).indicator (fun _ => ρ2 t) x := by
    intro x
    by_cases hx : f x ∈ s
    · have : Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)) = g x ⁻¹' t := by
        ext y
        simp [hx]
      rw [this, Set.indicator_of_mem (show x ∈ f ⁻¹' s from hx), ← h2 x, Measure.map_apply (hgx x) ht]
    · have : Prod.mk x ⁻¹' ((fun p : X × Y => (f p.1, g p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y
        simp [hx]
      rw [this, Set.indicator_of_notMem (show x ∉ f ⁻¹' s from hx), measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator_const (hf hs), ← h1, Measure.map_apply hf hs, mul_comm]

/-- Marginalisation: a function of the first coordinate only. -/
theorem map_fst_comp {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (ν1 : Measure X) (ν2 : Measure Y) [SFinite ν1] [SFinite ν2] [IsProbabilityMeasure ν2] (f : X → A)
    (hf : Measurable f) : (ν1.prod ν2).map (fun p => f p.1) = ν1.map f := by
  have : (fun p : X × Y => f p.1) = f ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginalisation: a function of the second coordinate only. -/
theorem map_snd_comp {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (ν1 : Measure X) (ν2 : Measure Y) [SFinite ν1] [SFinite ν2] [IsProbabilityMeasure ν1] (f : Y → A)
    (hf : Measurable f) : (ν1.prod ν2).map (fun p => f p.2) = ν2.map f := by
  have : (fun p : X × Y => f p.2) = f ∘ Prod.snd := rfl
  rw [this, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- **Averaging.** Any function of the offset averaged over the shifts equals its average over the offset law. -/
theorem lintegral_offset {U D : Type*} [MeasurableSpace U] [MeasurableSpace D] (ν : Measure U) (ρ : Measure D)
    (off : U → D) (hoff : Measurable off) (hmap : ν.map off = ρ) (m : D → ℝ≥0∞) (hm : Measurable m) :
    ∫⁻ u, m (off u) ∂ν = ∫⁻ d, m d ∂ρ := by
  rw [← hmap, lintegral_map hm hoff]

end Indep

/-! ## One-dimensional grids -/

/-- The grid `δ ℤ` (as the additive map `i ↦ i • δ`). -/
noncomputable def grid (δ : ℝ) : ℤ →+ ℝ := zmultiplesHom ℝ δ

lemma grid_apply (δ : ℝ) (i : ℤ) : grid δ i = i • δ := rfl

/-- Every half-open interval of length `δ` is a fundamental cell of `δ ℤ`. -/
theorem isFundCell_Ico {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : IsFundCell (grid δ) (Ico a (a + δ)) :=
  fun g => existsUnique_sub_zsmul_mem_Ico hδ g a

/-- **Frequency and sub-bin shifts.** A grid of spacing `δ` shifted by `w ~ U[0, δ)`: the offset of any
fixed `θ` from the grid point whose centred cell `[-δ/2, δ/2)` contains it is uniform on `[-δ/2, δ/2)`. -/
theorem grid_offset_uniform {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    (cellUnif volume (Ico 0 δ)).map
        (fun w => cellRep (isFundCell_Ico hδ (-(δ / 2))) (θ - w)) =
      cellUnif volume (Ico (-(δ / 2)) (-(δ / 2) + δ)) := by
  have h0 : IsFundCell (grid δ) (Ico 0 δ) := by
    have := isFundCell_Ico hδ 0
    simpa using this
  exact map_offset_unif volume (isFundCell_Ico hδ (-(δ / 2))) h0 measurableSet_Ico measurableSet_Ico θ

end GwReach
