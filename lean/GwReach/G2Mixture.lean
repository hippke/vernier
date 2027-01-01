-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib
import GwReach.Shift

/-!
# Mixture over a uniformly drawn lattice offset (N2 law v6)

The executor draws every lattice of an N2 plan with a uniform per-box shift, so the offset of ANY fixed source to its
nearest node (or child) is uniform on the centred cell (`GwReach.map_offset_unif`, `GwReach.pi_offsets`), and the
detection probability averaged over the shift equals its average over the uniform offset law (`GwReach.lintegral_offset`).
Law v5 bounds that average by the WORST cell: `min_c p_c`. Law v6 uses the mixture: with disjoint measurable cells `A c`
of the offset space and a lower bound `p c` of the conditional pass probability valid for every offset in `A c`,

  `∑ c, ρ (A c) * p c ≤ ∫⁻ o, P o ∂ρ`        (`mixture_lower`).

The certificate uses it with `P o ≥ q (a2 o)` for a nondecreasing level-to-power map `q` and per-cell lower bounds
`a c ≤ a2 o` on `A c` (`mixture_lower_mono`); for grouped cells (the SC stage's sorted cell values cut into groups) the
group is itself a cell and `a` is the group minimum. `stage_power_mixture` composes it with the offset law of a shifted
lattice: the probability averaged over the shift is at least `∑ c, ρ (A c) * q (a c)`. `cellUnif_subcell` gives the
weight `1 / n` of each of `n` equal sub-intervals of a 1-d cell (stage-0 fdd cells); `pi_box_weight` the product weight
of a product of cells (child cells in f, fd, fdd).

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace GwReach

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Mixture lemma.** Disjoint measurable cells, a lower bound per cell: the integral is at least the weighted sum. -/
theorem mixture_lower {ι : Type*} (s : Finset ι) (ρ : Measure Ω) (A : ι → Set Ω) (hA : ∀ c ∈ s, MeasurableSet (A c))
    (hdisj : (s : Set ι).PairwiseDisjoint A) (P : Ω → ℝ≥0∞) (p : ι → ℝ≥0∞)
    (hP : ∀ c ∈ s, ∀ o ∈ A c, p c ≤ P o) :
    ∑ c ∈ s, ρ (A c) * p c ≤ ∫⁻ o, P o ∂ρ := by
  calc ∑ c ∈ s, ρ (A c) * p c
      = ∑ c ∈ s, ∫⁻ _ in A c, p c ∂ρ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∑ c ∈ s, ∫⁻ o in A c, P o ∂ρ := by
        refine Finset.sum_le_sum fun c hc => ?_
        exact setLIntegral_mono_ae' (hA c hc) (Filter.Eventually.of_forall fun o ho => hP c hc o ho)
    _ = ∫⁻ o in ⋃ c ∈ s, A c, P o ∂ρ := (lintegral_biUnion_finset hdisj hA P).symm
    _ ≤ ∫⁻ o, P o ∂ρ := setLIntegral_le_lintegral _ _

/-- **Mixture with a monotone level map.** `P o ≥ q (a2 o)`, `q` monotone, `a c ≤ a2 o` on `A c`. -/
theorem mixture_lower_mono {ι : Type*} (s : Finset ι) (ρ : Measure Ω) (A : ι → Set Ω)
    (hA : ∀ c ∈ s, MeasurableSet (A c)) (hdisj : (s : Set ι).PairwiseDisjoint A) (P : Ω → ℝ≥0∞) (a2 : Ω → ℝ)
    (q : ℝ → ℝ≥0∞) (hq : Monotone q) (hPq : ∀ o, q (a2 o) ≤ P o) (a : ι → ℝ) (ha : ∀ c ∈ s, ∀ o ∈ A c, a c ≤ a2 o) :
    ∑ c ∈ s, ρ (A c) * q (a c) ≤ ∫⁻ o, P o ∂ρ :=
  mixture_lower s ρ A hA hdisj P (fun c => q (a c)) fun c hc o ho => (hq (ha c hc o ho)).trans (hPq o)

/-- **Stage power over a shifted lattice.** The offset map `off` sends the shift law `ν` to the offset law `ρ` (for a
uniformly shifted lattice: `map_offset_unif`, `pi_offsets`); the pass probability for shift `u` is `P (off u)`. Then the
probability averaged over the shift is at least the mixture of the per-cell bounds. -/
theorem stage_power_mixture {U : Type*} [MeasurableSpace U] {ι : Type*} (s : Finset ι) (ν : Measure U) (ρ : Measure Ω)
    (off : U → Ω) (hoff : Measurable off) (hmap : ν.map off = ρ) (A : ι → Set Ω) (hA : ∀ c ∈ s, MeasurableSet (A c))
    (hdisj : (s : Set ι).PairwiseDisjoint A) (P : Ω → ℝ≥0∞) (hPm : Measurable P) (a2 : Ω → ℝ) (q : ℝ → ℝ≥0∞)
    (hq : Monotone q) (hPq : ∀ o, q (a2 o) ≤ P o) (a : ι → ℝ) (ha : ∀ c ∈ s, ∀ o ∈ A c, a c ≤ a2 o) :
    ∑ c ∈ s, ρ (A c) * q (a c) ≤ ∫⁻ u, P (off u) ∂ν := by
  rw [lintegral_offset ν ρ off hoff hmap P hPm]
  exact mixture_lower_mono s ρ A hA hdisj P a2 q hq hPq a ha

/-- Equal sub-intervals of a 1-d cell: each of `n` sub-intervals `[a + i δ / n, a + (i + 1) δ / n)` of `[a, a + δ)` has
weight `1 / n` under the uniform law on the cell. -/
theorem cellUnif_subcell {δ : ℝ} (hδ : 0 < δ) (a : ℝ) {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) :
    cellUnif volume (Ico a (a + δ)) (Ico (a + i * (δ / n)) (a + (i + 1) * (δ / n))) = (n : ℝ≥0∞)⁻¹ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : Ico (a + i * (δ / n)) (a + (i + 1) * (δ / n)) ⊆ Ico a (a + δ) := by
    intro x hx
    have hi' : ((i : ℝ) + 1) ≤ n := by exact_mod_cast hi
    have h1 : (0 : ℝ) ≤ i * (δ / n) := by positivity
    have h2 : ((i : ℝ) + 1) * (δ / n) ≤ δ := by
      calc ((i : ℝ) + 1) * (δ / n) ≤ n * (δ / n) := by gcongr
        _ = δ := by field_simp
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold cellUnif
  rw [smul_apply, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico,
    Real.volume_Ico, smul_eq_mul]
  have e1 : a + (i + 1) * (δ / n) - (a + i * (δ / n)) = δ / n := by ring
  have e2 : a + δ - a = δ := by ring
  rw [e1, e2, ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_natCast]
  have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  have hδ'' : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hδ' hδ'', one_mul]

/-- Product cells: under a product law the weight of a product of cells is the product of the weights (child cells in
f, fd, fdd drawn by independent per-dimension shifts). -/
theorem pi_box_weight {J : Type*} [Fintype J] {X : J → Type*} [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j))
    [∀ j, SigmaFinite (μ j)] (B : ∀ j, Set (X j)) :
    Measure.pi μ (Set.pi univ B) = ∏ j, μ j (B j) :=
  Measure.pi_pi μ B

end Mixture

end GwReach
