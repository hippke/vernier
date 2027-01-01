-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import PruneTree.PhaseCos
import GwReach.G2Mixture

/-!
# Cross-term law `cross_ant/1`

A COH_SEGCOMB lattice stage reads, for every template, the nearest provider bin and column. The phase error of sample `i`
of segment `s` is `A i + ∑ j, ε s j * e j i`: `A` the lattice phase error (a function of the offset `o` of the source to
its nearest lattice point), `e j` the residual modes (linear, quadratic, cubic), `ε s j ∈ [-1/2, 1/2]` the residual
coordinates. The nearest bin depends on the template, so `ε` is a function of `o`: it is NOT a fixed vector when the
offset is averaged over the per-box lattice shift. The law takes the worst `ε` for every `o` and averages only over `o`.

* `convex_le_of_vertices`, `ratio_le_of_vertices`: a convex function (a ratio convex / concave positive) on a convex hull
  is bounded by its bound on the vertices. Used for the residual box, the polarisation disc inside a circumscribed
  polygon, and the small cubes of offsets.
* `quad_box_le`: a nonnegative quadratic form of `ε` on the box is at most its maximum over the sign corners.
* `cross_box_le`: `∑ s, ε s * x s ≤ √(M ∑ x²) / 2`.
* `mismatch_cross_box`: `∑ p (A + E)² ≤ a + ∑ j √(M ∑ s ⟨A, e j⟩²) + ∑ s Z s` for every `ε` in the box.
* `proj_ge_inner`: the F-statistic (squared norm of the projection on a space that contains the signal `h`) is at
  least the squared overlap with the signal's own direction.
* `lmax_perp`: for the `lmax2` block statistic the part of the block means perpendicular to the signal direction costs at
  most `√((1 - κ)(1 - R))` in amplitude.
* `cross_ant_stage`: the pass probability averaged over the lattice shift is at least the mixture of the per-cell bounds
  `q (cos² √m_c)`, for residuals that depend on the offset in any way.
-/

open Real Finset MeasureTheory Set
open scoped ENNReal

namespace GwReach.CrossAnt

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A convex function on a convex hull is bounded by its bound on the generating set. -/
theorem convex_le_of_vertices {t : Set E} {f : E → ℝ} (hf : ConvexOn ℝ (convexHull ℝ t) f) {c : ℝ}
    (h : ∀ y ∈ t, f y ≤ c) {x : E} (hx : x ∈ convexHull ℝ t) : f x ≤ c := by
  obtain ⟨y, hy, hxy⟩ := hf.exists_ge_of_mem_convexHull (subset_convexHull ℝ t) hx
  exact hxy.trans (h y hy)

/-- Quasiconvexity of `N / W`: `N` convex, `W` concave, `N ≤ c W` on the vertices gives `N ≤ c W` on the hull. -/
theorem ratio_le_of_vertices {t : Set E} {N W : E → ℝ} (hN : ConvexOn ℝ (convexHull ℝ t) N)
    (hW : ConcaveOn ℝ (convexHull ℝ t) W) {c : ℝ} (hc : 0 ≤ c) (h : ∀ y ∈ t, N y ≤ c * W y) {x : E}
    (hx : x ∈ convexHull ℝ t) : N x ≤ c * W x := by
  have hcW : ConcaveOn ℝ (convexHull ℝ t) (fun y => c * W y) := by simpa [smul_eq_mul] using hW.smul hc
  have hf : ConvexOn ℝ (convexHull ℝ t) (fun y => N y - c * W y) := hN.sub hcW
  have := convex_le_of_vertices hf (c := 0) (fun y hy => by have := h y hy; linarith) hx
  linarith

end Convex

section Box

variable {J ι σ : Type*} [Fintype J]

/-- The box `[-1/2, 1/2]^J` is the convex hull of its sign corners. -/
theorem mem_hull_corners {ε : J → ℝ} (hε : ∀ j, |ε j| ≤ 1 / 2) :
    ε ∈ convexHull ℝ (Set.univ.pi fun _ : J => ({-(1 / 2), 1 / 2} : Set ℝ)) := by
  classical
  refine mem_convexHull_pi fun j _ => ?_
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.mp (hε j)

/-- A weighted sum of squares of linear forms on the residual box is at most its bound over the sign corners. -/
theorem quad_box_le (I : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i) (e : J → ι → ℝ) {Z : ℝ}
    (hZ : ∀ δ : J → ℝ, (∀ j, δ j = -(1 / 2) ∨ δ j = 1 / 2) → ∑ i ∈ I, p i * (∑ j, δ j * e j i) ^ 2 ≤ Z)
    {ε : J → ℝ} (hε : ∀ j, |ε j| ≤ 1 / 2) : ∑ i ∈ I, p i * (∑ j, ε j * e j i) ^ 2 ≤ Z := by
  set t : Set (J → ℝ) := Set.univ.pi fun _ : J => ({-(1 / 2), 1 / 2} : Set ℝ) with ht
  have hconv : ConvexOn ℝ (convexHull ℝ t) (fun δ : J → ℝ => ∑ i ∈ I, p i * (∑ j, δ j * e j i) ^ 2) := by
    refine ⟨convex_convexHull ℝ t, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlin : ∑ j, (a • x + b • y) j * e j i = a * (∑ j, x j * e j i) + b * ∑ j, y j * e j i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    set u := ∑ j, x j * e j i
    set v := ∑ j, y j * e j i
    have hb' : b = 1 - a := by linarith
    have key : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
      have : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by rw [hb']; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    calc p i * (a * u + b * v) ^ 2 ≤ p i * (a * u ^ 2 + b * v ^ 2) := mul_le_mul_of_nonneg_left key (hp i hi)
      _ = a * (p i * u ^ 2) + b * (p i * v ^ 2) := by ring
  refine convex_le_of_vertices hconv (fun δ hδ => hZ δ fun j => ?_) (mem_hull_corners hε)
  have := hδ j (Set.mem_univ j)
  simpa using this

/-- Cross term over the segments: worst signs, then Cauchy–Schwarz. -/
theorem cross_box_le (S : Finset σ) (x ε : σ → ℝ) (hε : ∀ s ∈ S, |ε s| ≤ 1 / 2) :
    ∑ s ∈ S, ε s * x s ≤ √((S.card : ℝ) * ∑ s ∈ S, x s ^ 2) / 2 := by
  have h1 : ∑ s ∈ S, ε s * x s ≤ (∑ s ∈ S, |x s|) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s hs => ?_
    calc ε s * x s ≤ |ε s * x s| := le_abs_self _
      _ = |ε s| * |x s| := abs_mul _ _
      _ ≤ 1 / 2 * |x s| := mul_le_mul_of_nonneg_right (hε s hs) (abs_nonneg _)
      _ = |x s| / 2 := by ring
  have h2 : (∑ s ∈ S, |x s|) ≤ √((S.card : ℝ) * ∑ s ∈ S, x s ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun s => |x s|)
    simpa [sq_abs] using this
  linarith

/-- **Mismatch bound of `cross_ant/1`.** Samples `i ∈ I s` of segment `s ∈ S`, weights `p ≥ 0`, lattice phase `A` (group
constants removed), residual `∑ j ε s j e j`. For EVERY residual vector in the box the weighted mean square phase error is
at most lattice term + worst cross term + worst residual term. -/
theorem mismatch_cross_box (S : Finset σ) (I : σ → Finset ι) (p : ι → ℝ) (hp : ∀ s ∈ S, ∀ i ∈ I s, 0 ≤ p i)
    (A : ι → ℝ) (e : J → ι → ℝ) (Z : σ → ℝ)
    (hZ : ∀ s ∈ S, ∀ δ : J → ℝ, (∀ j, δ j = -(1 / 2) ∨ δ j = 1 / 2) →
      ∑ i ∈ I s, p i * (∑ j, δ j * e j i) ^ 2 ≤ Z s)
    (ε : σ → J → ℝ) (hε : ∀ s ∈ S, ∀ j, |ε s j| ≤ 1 / 2) :
    ∑ s ∈ S, ∑ i ∈ I s, p i * (A i + ∑ j, ε s j * e j i) ^ 2
      ≤ ∑ s ∈ S, ∑ i ∈ I s, p i * A i ^ 2
        + ∑ j, √((S.card : ℝ) * ∑ s ∈ S, (∑ i ∈ I s, p i * A i * e j i) ^ 2) + ∑ s ∈ S, Z s := by
  have hexp : ∀ s ∈ S, ∑ i ∈ I s, p i * (A i + ∑ j, ε s j * e j i) ^ 2
      = ∑ i ∈ I s, p i * A i ^ 2 + 2 * ∑ j, ε s j * (∑ i ∈ I s, p i * A i * e j i)
        + ∑ i ∈ I s, p i * (∑ j, ε s j * e j i) ^ 2 := by
    intro s _
    have hc : ∑ j, ε s j * (∑ i ∈ I s, p i * A i * e j i) = ∑ i ∈ I s, p i * A i * ∑ j, ε s j * e j i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ s ∈ S, 2 * ∑ j, ε s j * (∑ i ∈ I s, p i * A i * e j i)
      ≤ ∑ j, √((S.card : ℝ) * ∑ s ∈ S, (∑ i ∈ I s, p i * A i * e j i) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := cross_box_le S (fun s => ∑ i ∈ I s, p i * A i * e j i) (fun s => ε s j) fun s hs => hε s hs j
    linarith
  have h2 : ∑ s ∈ S, ∑ i ∈ I s, p i * (∑ j, ε s j * e j i) ^ 2 ≤ ∑ s ∈ S, Z s :=
    Finset.sum_le_sum fun s hs => quad_box_le (I s) p (hp s hs) e (hZ s hs) (hε s hs)
  linarith

end Box

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared norm of the projection on a space containing the signal `h` is at least the squared overlap with `h`. -/
theorem proj_ge_inner (K : Submodule ℂ H) [K.HasOrthogonalProjection] {h x : H} (hh : h ∈ K) :
    ‖inner ℂ h x‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖K.starProjection x‖ ^ 2 := by
  have h1 : inner ℂ h x = inner ℂ h (K.starProjection x) := by
    have := K.inner_starProjection_left_eq_right h x
    rwa [K.starProjection_eq_self_iff.mpr hh] at this
  rw [h1, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- **`lmax2` stages.** Block means `μ_b = z_b v̂_b + δ_b v̂_b^⊥`; `x_b = ⟨u, v̂_b⟩`, `y_b = ⟨u, v̂_b^⊥⟩` for a fixed unit `u` with
`κ ≤ |x_b|²`, `|y_b|² ≤ 1 - κ`. If the parallel parts keep `Λ R` and parallel + perpendicular power is at most `Λ`, the
projection on `u` keeps amplitude `√Λ (√(κ R) - √((1 - κ)(1 - R)))`. -/
theorem lmax_perp {ι : Type*} [Fintype ι] (x y z δ : ι → ℂ) {κ R Λ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hΛ : 0 ≤ Λ) (hx : ∀ b, κ ≤ ‖x b‖ ^ 2) (hy : ∀ b, ‖y b‖ ^ 2 ≤ 1 - κ) (hz : Λ * R ≤ ∑ b, ‖z b‖ ^ 2)
    (hδ : ∑ b, ‖z b‖ ^ 2 + ∑ b, ‖δ b‖ ^ 2 ≤ Λ) :
    √Λ * (√(κ * R) - √((1 - κ) * (1 - R))) ≤ √(∑ b, ‖x b * z b + y b * δ b‖ ^ 2) := by
  set p : EuclideanSpace ℂ ι := WithLp.toLp 2 fun b => x b * z b + y b * δ b with hp
  set q : EuclideanSpace ℂ ι := WithLp.toLp 2 fun b => y b * δ b with hq
  have hpn : ‖p‖ = √(∑ b, ‖x b * z b + y b * δ b‖ ^ 2) := by rw [EuclideanSpace.norm_eq]
  have hqn : ‖q‖ = √(∑ b, ‖y b * δ b‖ ^ 2) := by rw [EuclideanSpace.norm_eq]
  have hpq : ‖p - q‖ = √(∑ b, ‖x b * z b‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hp, hq]
  have h1 : √Λ * √(κ * R) ≤ ‖p - q‖ := by
    rw [hpq, ← Real.sqrt_mul hΛ]
    refine Real.sqrt_le_sqrt ?_
    calc Λ * (κ * R) = κ * (Λ * R) := by ring
      _ ≤ κ * ∑ b, ‖z b‖ ^ 2 := mul_le_mul_of_nonneg_left hz hκ
      _ = ∑ b, κ * ‖z b‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ b, ‖x b * z b‖ ^ 2 := Finset.sum_le_sum fun b _ => by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hx b) (by positivity)
  have h2 : ‖q‖ ≤ √Λ * √((1 - κ) * (1 - R)) := by
    rw [hqn, ← Real.sqrt_mul hΛ]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ b, ‖y b * δ b‖ ^ 2 ≤ ∑ b, (1 - κ) * ‖δ b‖ ^ 2 := Finset.sum_le_sum fun b _ => by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (hy b) (by positivity)
      _ = (1 - κ) * ∑ b, ‖δ b‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - κ) * (Λ - Λ * R) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = Λ * ((1 - κ) * (1 - R)) := by ring
  have h3 : ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
  rw [← hpn]
  have : √Λ * (√(κ * R) - √((1 - κ) * (1 - R))) = √Λ * √(κ * R) - √Λ * √((1 - κ) * (1 - R)) := by ring
  linarith

end Projection

section Stage

variable {U Ω : Type*} [MeasurableSpace U] [MeasurableSpace Ω]

/-- The certificate's retained power at mismatch bound `m`. -/
noncomputable def keep (m : ℝ) : ℝ := if m ≤ (π / 2) ^ 2 then cos (√m) ^ 2 else 0

/-- **Stage law `cross_ant/1`.** `off` maps the lattice shift (law `ν`) to the offset (law `ρ`, uniform on the cell by
`map_offset_unif` / `map_offset_coarse`). For offset `o` the semicoherent stage has group weights `v o`, sample weights
`w o` and phase errors `X o` (ANY functions of `o`: the residuals may depend on the shift) with weighted mismatch at most `m c`
on the cell `A c`, and passes with probability at least `q (retained power)`, `q` monotone. Then the pass
probability averaged over the shift is at least `∑ c, ρ (A c) q (keep (m c))`. -/
theorem cross_ant_stage {κ γ ι : Type*} (s : Finset κ) (ν : Measure U) (ρ : Measure Ω) (off : U → Ω)
    (hoff : Measurable off) (hmap : ν.map off = ρ) (A : κ → Set Ω) (hA : ∀ c ∈ s, MeasurableSet (A c))
    (hdisj : (s : Set κ).PairwiseDisjoint A) (P : Ω → ℝ≥0∞) (hPm : Measurable P) (q : ℝ → ℝ≥0∞) (hq : Monotone q)
    (G : Finset γ) (I : γ → Finset ι) (v : Ω → γ → ℝ) (w : Ω → γ → ι → ℝ) (X : Ω → γ → ι → ℝ) (k : Ω → γ → ℝ)
    (hv : ∀ o, ∀ g ∈ G, 0 ≤ v o g) (hv1 : ∀ o, ∑ g ∈ G, v o g = 1)
    (hw : ∀ o, ∀ g ∈ G, ∀ i ∈ I g, 0 ≤ w o g i) (hw1 : ∀ o, ∀ g ∈ G, ∑ i ∈ I g, w o g i = 1)
    (hPq : ∀ o, q (∑ g ∈ G, v o g * ((∑ i ∈ I g, w o g i * cos (X o g i)) ^ 2
      + (∑ i ∈ I g, w o g i * sin (X o g i)) ^ 2)) ≤ P o)
    (m : κ → ℝ) (hm : ∀ c ∈ s, ∀ o ∈ A c, ∑ g ∈ G, v o g * ∑ i ∈ I g, w o g i * (X o g i - k o g) ^ 2 ≤ m c) :
    ∑ c ∈ s, ρ (A c) * q (keep (m c)) ≤ ∫⁻ u, P (off u) ∂ν := by
  refine stage_power_mixture s ν ρ off hoff hmap A hA hdisj P hPm _ q hq hPq (fun c => keep (m c)) fun c hc o ho => ?_
  unfold keep
  split_ifs with h
  · exact PruneTree.phase_loss_cos_sqrt G I (v o) (w o) (X o) (k o) (hv o) (hv1 o) (hw o) (hw1 o) (m c) h (hm c hc o ho)
  · exact Finset.sum_nonneg fun g hg => mul_nonneg (hv o g hg) (by positivity)

end Stage

end GwReach.CrossAnt
