-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.U3Frame
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Frame floor for every adaptive algorithm (Poincaré form)

Core lemmas for the adaptive frame floor (Theorem P).

The data are read one real sample at a time; at step `k` the position `t ω k` is chosen from the
values read so far (adaptive design). For every template `θ` (finite set `Θ`, weights `w θ ≥ 0`,
summing to one in the application) the row of the normalised waveform at position `p` is
`U θ p : Fin d → ℝ` (`d = 4` in model M1). The frame hypothesis M2 is
`∑_θ w θ ‖∑_p v p U θ p‖² ≤ c ∑_p v p²` for every `v` (`c = 4Λ/C`).

* `frame_bessel` (step B, pathwise): for every finite set `S` of positions and every vector field
 `b : Θ → ℝ^d`, `∑_{p∈S} (∑_θ w θ ⟪U θ p, b θ⟫)² ≤ c ∑_θ w θ ‖b θ‖²`.
* `frame_bessel_steps`: the same along an injective (adaptive) read sequence `t : Fin C → P`.
* `integral_condExp_sq_le` (step J): `∫ (μ[f|m])² ≤ ∫ f²` (conditional Jensen, Mathlib).
* `adaptive_poincare_variance_le` (assembly): if the null variance of the template-averaged capped
 likelihood ratio splits into martingale increments (`hdecomp`), each increment is bounded by the
 squared conditional expectation of `V k = ∑_θ w θ ⟪U θ (t k), ∇h(X_θ)⟫` (`hstep`: per-step Gaussian
 Poincaré inequality plus the heat-flow gradient identity, paper steps P1–P2), and the gradient
 energy is design invariant (`hE`, Lemma A1), then `Var₀ g ≤ c · E|∇h|²` for EVERY adaptive design.
* `adaptive_poincare_power_le`: the resulting level-α power bound
 `(1 - E₀ g) + α E₀ g + varCoeff α √(c E|∇h|²)` (capped Cauchy–Schwarz bound).
-/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace GWCeiling

/-! ### Step B: pathwise frame–Bessel inequality -/

theorem frame_bessel {Θ P : Type*} [Fintype Θ] [Fintype P] [DecidableEq P] {d : ℕ}
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (U : Θ → P → Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (S : Finset P) (b : Θ → Fin d → ℝ) :
    ∑ p ∈ S, (∑ θ, w θ * ∑ i, U θ p i * b θ i) ^ 2 ≤ c * ∑ θ, w θ * ∑ i, b θ i ^ 2 := by
  set u : P → ℝ := fun p => ∑ θ, w θ * ∑ i, U θ p i * b θ i with hu
  set v : P → ℝ := fun p => if p ∈ S then u p else 0 with hv
  set A : ℝ := ∑ p ∈ S, u p ^ 2 with hA
  set B : ℝ := ∑ θ, w θ * ∑ i, b θ i ^ 2 with hB
  -- A = ∑_p v_p u_p = ∑_p v_p²
  have hvu : ∑ p, v p * u p = A := by
    have : ∀ p, v p * u p = if p ∈ S then u p ^ 2 else 0 := by
      intro p; by_cases h : p ∈ S <;> simp [hv, h, sq]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hvv : ∑ p, v p ^ 2 = A := by
    have : ∀ p, v p ^ 2 = if p ∈ S then u p ^ 2 else 0 := by
      intro p; by_cases h : p ∈ S <;> simp [hv, h]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  -- swap the sums: ∑_p v_p u_p = ∑_θ w_θ ∑_i b_θi Y_θi with Y_θi = ∑_p v_p U_θpi
  set Y : Θ → Fin d → ℝ := fun θ i => ∑ p, v p * U θ p i with hY
  have hswap : ∑ p, v p * u p = ∑ θ, w θ * ∑ i, b θ i * Y θ i := by
    simp only [hu, hY, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  -- AM-GM termwise: b Y ≤ (c b² + Y²/c)/2
  have hterm : ∀ θ, w θ * ∑ i, b θ i * Y θ i ≤
      (c * (w θ * ∑ i, b θ i ^ 2) + (w θ * ∑ i, Y θ i ^ 2) / c) / 2 := by
    intro θ
    have h1 : ∑ i, b θ i * Y θ i ≤ ∑ i, (c * b θ i ^ 2 + Y θ i ^ 2 / c) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have : 0 ≤ (c * b θ i - Y θ i) ^ 2 / c := by positivity
      have hexp : (c * b θ i - Y θ i) ^ 2 / c = c * b θ i ^ 2 + Y θ i ^ 2 / c - 2 * (b θ i * Y θ i) := by
        field_simp; ring
      linarith
    have h2 : ∑ i, (c * b θ i ^ 2 + Y θ i ^ 2 / c) / 2 =
        (c * ∑ i, b θ i ^ 2 + (∑ i, Y θ i ^ 2) / c) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
    have h3 := mul_le_mul_of_nonneg_left h1 (hw θ)
    rw [h2] at h3
    calc w θ * ∑ i, b θ i * Y θ i ≤ w θ * ((c * ∑ i, b θ i ^ 2 + (∑ i, Y θ i ^ 2) / c) / 2) := h3
      _ = (c * (w θ * ∑ i, b θ i ^ 2) + (w θ * ∑ i, Y θ i ^ 2) / c) / 2 := by ring
  have hsumterm : ∑ θ, w θ * ∑ i, b θ i * Y θ i ≤
      (c * B + (∑ θ, w θ * ∑ i, Y θ i ^ 2) / c) / 2 := by
    calc ∑ θ, w θ * ∑ i, b θ i * Y θ i
        ≤ ∑ θ, (c * (w θ * ∑ i, b θ i ^ 2) + (w θ * ∑ i, Y θ i ^ 2) / c) / 2 :=
          Finset.sum_le_sum fun θ _ => hterm θ
      _ = (c * B + (∑ θ, w θ * ∑ i, Y θ i ^ 2) / c) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hFY : (∑ θ, w θ * ∑ i, Y θ i ^ 2) / c ≤ A := by
    rw [div_le_iff₀ hc]
    have := hF v
    rw [hvv] at this
    simpa [hY, mul_comm] using this
  have : A ≤ (c * B + A) / 2 := by
    rw [← hvu, hswap]
    linarith
  linarith

/-- Frame–Bessel along an injective (adaptive) read sequence `t : Fin C → P`. -/
theorem frame_bessel_steps {Θ P : Type*} [Fintype Θ] [Fintype P] [DecidableEq P] {d C : ℕ}
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (U : Θ → P → Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (t : Fin C → P) (ht : Function.Injective t) (b : Θ → Fin d → ℝ) :
    ∑ k, (∑ θ, w θ * ∑ i, U θ (t k) i * b θ i) ^ 2 ≤ c * ∑ θ, w θ * ∑ i, b θ i ^ 2 := by
  have h := frame_bessel w hw U hc hF (Finset.univ.image t) b
  rwa [Finset.sum_image (fun x _ y _ hxy => ht hxy)] at h

/-! ### Step J: L² contraction of the conditional expectation -/

theorem integral_condExp_sq_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, (μ[f | m]) x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hJ := ConvexOn.map_condExp_le_univ (φ := fun x : ℝ => x ^ 2) hm
    (Even.convexOn_pow even_two) (continuous_pow 2).lowerSemicontinuous hf hf2
  have h0 : 0 ≤ᵐ[μ] fun x => (μ[f | m]) x ^ 2 := ae_of_all _ fun x => sq_nonneg _
  calc ∫ x, (μ[f | m]) x ^ 2 ∂μ ≤ ∫ x, (μ[(fun x => f x ^ 2) | m]) x ∂μ :=
        integral_mono_of_nonneg h0 integrable_condExp hJ
    _ = ∫ x, f x ^ 2 ∂μ := integral_condExp hm

/-! ### Assembly: Theorem P (variance form) -/

theorem adaptive_poincare_variance_le
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ P : Type*} [Fintype Θ] [Fintype P] [DecidableEq P] {d C : ℕ}
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (U : Θ → P → Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (ℱ : Fin C → MeasurableSpace Ω) (hℱ : ∀ k, ℱ k ≤ m0)
    (t : Ω → Fin C → P) (ht : ∀ ω, Function.Injective (t ω))
    (b : Ω → Θ → Fin d → ℝ)
    (V : Fin C → Ω → ℝ) (hV : ∀ k ω, V k ω = ∑ θ, w θ * ∑ i, U θ (t ω k) i * b ω θ i)
    (hV_int : ∀ k, Integrable (V k) μ) (hV2 : ∀ k, Integrable (fun ω => V k ω ^ 2) μ)
    (hB_int : Integrable (fun ω => ∑ θ, w θ * ∑ i, b ω θ i ^ 2) μ)
    {g : Ω → ℝ} {mg : ℝ} (Δ : Fin C → Ω → ℝ)
    (hdecomp : ∫ ω, (g ω - mg) ^ 2 ∂μ = ∑ k, ∫ ω, Δ k ω ^ 2 ∂μ)
    (hstep : ∀ k, ∫ ω, Δ k ω ^ 2 ∂μ ≤ ∫ ω, (μ[V k | ℱ k]) ω ^ 2 ∂μ)
    {E : ℝ} (hE : ∫ ω, ∑ θ, w θ * ∑ i, b ω θ i ^ 2 ∂μ = E) :
    ∫ ω, (g ω - mg) ^ 2 ∂μ ≤ c * E := by
  rw [hdecomp]
  have h1 : ∀ k, ∫ ω, Δ k ω ^ 2 ∂μ ≤ ∫ ω, V k ω ^ 2 ∂μ := fun k =>
    (hstep k).trans (integral_condExp_sq_le (hℱ k) (hV_int k) (hV2 k))
  have hpath : ∀ ω, ∑ k, V k ω ^ 2 ≤ c * ∑ θ, w θ * ∑ i, b ω θ i ^ 2 := by
    intro ω
    simp only [hV]
    exact frame_bessel_steps w hw U hc hF (t ω) (ht ω) (b ω)
  calc ∑ k, ∫ ω, Δ k ω ^ 2 ∂μ ≤ ∑ k, ∫ ω, V k ω ^ 2 ∂μ := Finset.sum_le_sum fun k _ => h1 k
    _ = ∫ ω, ∑ k, V k ω ^ 2 ∂μ := (integral_finsetSum _ fun k _ => hV2 k).symm
    _ ≤ ∫ ω, c * ∑ θ, w θ * ∑ i, b ω θ i ^ 2 ∂μ :=
        integral_mono (integrable_finsetSum _ fun k _ => hV2 k) (hB_int.const_mul c) hpath
    _ = c * E := by rw [integral_const_mul, hE]


/-! ### Step P1: orthogonality of martingale increments -/

theorem martingale_sq_increments
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {G : ℕ → Ω → ℝ} (hG : Martingale G ℱ μ)
    (hG2 : ∀ n, MemLp (G n) 2 μ) (n : ℕ) :
    ∫ ω, (G n ω - G 0 ω) ^ 2 ∂μ = ∑ k ∈ Finset.range n, ∫ ω, (G (k + 1) ω - G k ω) ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    set φ : Ω → ℝ := fun ω => G n ω - G 0 ω with hφ_def
    set ψ : Ω → ℝ := fun ω => G (n + 1) ω - G n ω with hψ_def
    have hφL : MemLp φ 2 μ := (hG2 n).sub (hG2 0)
    have hψL : MemLp ψ 2 μ := (hG2 (n + 1)).sub (hG2 n)
    have hφ2 : Integrable (fun ω => φ ω ^ 2) μ := hφL.integrable_sq
    have hψ2 : Integrable (fun ω => ψ ω ^ 2) μ := hψL.integrable_sq
    have hφψ : Integrable (fun ω => φ ω * ψ ω) μ := hφL.integrable_mul hψL
    have hψ1 : Integrable ψ μ := hψL.integrable one_le_two
    -- φ is ℱ n-measurable
    have hφm : StronglyMeasurable[ℱ n] φ := by
      have h0 : StronglyMeasurable[ℱ n] (G 0) := (hG.1 0).mono (ℱ.mono (Nat.zero_le n))
      exact (hG.1 n).sub h0
    -- E[ψ | ℱ n] = 0
    have hψc : μ[ψ | ℱ n] =ᵐ[μ] 0 := by
      have h1 : μ[ψ | ℱ n] =ᵐ[μ] μ[G (n + 1) | ℱ n] - μ[G n | ℱ n] :=
        condExp_sub ((hG2 (n + 1)).integrable one_le_two) ((hG2 n).integrable one_le_two) _
      have h2 : μ[G (n + 1) | ℱ n] =ᵐ[μ] G n := hG.condExp_ae_eq (Nat.le_succ n)
      have h3 : μ[G n | ℱ n] = G n := condExp_of_stronglyMeasurable (ℱ.le n) (hG.1 n)
        ((hG2 n).integrable one_le_two)
      filter_upwards [h1, h2] with ω e1 e2
      simp only [Pi.sub_apply, Pi.zero_apply] at e1 ⊢
      rw [e1, e2, h3, sub_self]
    have hcross : ∫ ω, φ ω * ψ ω ∂μ = 0 := by
      have hpull : μ[(fun ω => φ ω * ψ ω) | ℱ n] =ᵐ[μ] fun ω => φ ω * (μ[ψ | ℱ n]) ω :=
        condExp_mul_of_stronglyMeasurable_left hφm hφψ hψ1
      have : IsFiniteMeasure (μ.trim (ℱ.le n)) := isFiniteMeasure_trim (ℱ.le n)
      rw [← integral_condExp (ℱ.le n)]
      have hz : (fun ω => φ ω * (μ[ψ | ℱ n]) ω) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hψc] with ω e
        simp only [Pi.zero_apply] at e
        rw [e, mul_zero]
      rw [integral_congr_ae (hpull.trans hz), integral_zero]
    have hsplit : (fun ω => (G (n + 1) ω - G 0 ω) ^ 2) =
        fun ω => (φ ω ^ 2 + ψ ω ^ 2) + 2 * (φ ω * ψ ω) := by
      funext ω; simp only [hφ_def, hψ_def]; ring
    have e1 : ∫ ω, (φ ω ^ 2 + ψ ω ^ 2) + 2 * (φ ω * ψ ω) ∂μ =
        ∫ ω, (φ ω ^ 2 + ψ ω ^ 2) ∂μ + ∫ ω, 2 * (φ ω * ψ ω) ∂μ :=
      integral_add (hφ2.add hψ2) (hφψ.const_mul 2)
    have e2 : ∫ ω, (φ ω ^ 2 + ψ ω ^ 2) ∂μ = ∫ ω, φ ω ^ 2 ∂μ + ∫ ω, ψ ω ^ 2 ∂μ :=
      integral_add hφ2 hψ2
    have e3 : ∫ ω, 2 * (φ ω * ψ ω) ∂μ = 2 * ∫ ω, φ ω * ψ ω ∂μ := integral_const_mul _ _
    rw [hsplit, e1, e2, e3, hcross, mul_zero, add_zero]

/-- Theorem P (variance form) with the martingale decomposition proved (P1 in Lean): `G k = E[g | ℱ k]`
is any square-integrable martingale with `G 0 ≡ mg` and `G C = g`; step `k : Fin C` reads the
`(k+1)`-st value. Remaining hypotheses: `hstep` (per-step Gaussian Poincaré + heat-flow gradient
identity, P2) and `hE` (design invariance of the gradient energy, P5). -/
theorem adaptive_poincare_variance_le_mart
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Θ P : Type*} [Fintype Θ] [Fintype P] [DecidableEq P] {d C : ℕ}
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (U : Θ → P → Fin d → ℝ) {c : ℝ} (hc : 0 < c)
    (hF : ∀ v : P → ℝ, ∑ θ, w θ * ∑ i, (∑ p, v p * U θ p i) ^ 2 ≤ c * ∑ p, v p ^ 2)
    (ℱ : Filtration ℕ m0) {G : ℕ → Ω → ℝ} (hG : Martingale G ℱ μ) (hG2 : ∀ n, MemLp (G n) 2 μ)
    {mg : ℝ} (hG0 : ∀ ω, G 0 ω = mg)
    (t : Ω → Fin C → P) (ht : ∀ ω, Function.Injective (t ω))
    (b : Ω → Θ → Fin d → ℝ)
    (V : Fin C → Ω → ℝ) (hV : ∀ k ω, V k ω = ∑ θ, w θ * ∑ i, U θ (t ω k) i * b ω θ i)
    (hV_int : ∀ k, Integrable (V k) μ) (hV2 : ∀ k, Integrable (fun ω => V k ω ^ 2) μ)
    (hB_int : Integrable (fun ω => ∑ θ, w θ * ∑ i, b ω θ i ^ 2) μ)
    (hstep : ∀ k : Fin C, ∫ ω, (G (k + 1) ω - G k ω) ^ 2 ∂μ ≤ ∫ ω, (μ[V k | ℱ (k + 1)]) ω ^ 2 ∂μ)
    {E : ℝ} (hE : ∫ ω, ∑ θ, w θ * ∑ i, b ω θ i ^ 2 ∂μ = E) :
    ∫ ω, (G C ω - mg) ^ 2 ∂μ ≤ c * E := by
  have hdec : ∫ ω, (G C ω - mg) ^ 2 ∂μ =
      ∑ k : Fin C, ∫ ω, (G (k + 1) ω - G k ω) ^ 2 ∂μ := by
    have h := martingale_sq_increments hG hG2 C
    simp only [hG0] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun k => ∫ ω, (G (k + 1) ω - G k ω) ^ 2 ∂μ) C]
  exact adaptive_poincare_variance_le w hw U hc hF (fun k => ℱ (k + 1)) (fun k => ℱ.le _) t ht b V hV
    hV_int hV2 hB_int (fun k => fun ω => G (k + 1) ω - G k ω) hdec hstep hE

/-! ### Theorem P (power form): every adaptive algorithm -/

theorem adaptive_poincare_power_le
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {f g : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_intble : Integrable f P₀) (hf_int : ∫ x, f x ∂P₀ = 1)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ f x)
    (hg_sq : Integrable (fun x => g x ^ 2) P₀)
    {φ : X → ℝ} (hφ : TauCeti.IsStatisticalTest φ)
    {α : ℝ} (hα_nonneg : 0 ≤ α) (hlevel : ∫ x, φ x ∂P₀ ≤ α)
    {c E : ℝ} (hVar : ∫ x, (g x - ∫ y, g y ∂P₀) ^ 2 ∂P₀ ≤ c * E) :
    ∫ x, φ x ∂(P₀.withDensity fun x => ENNReal.ofReal (f x)) ≤
      (1 - ∫ x, g x ∂P₀) + α * (∫ x, g x ∂P₀) + varCoeff α * Real.sqrt (c * E) := by
  refine frame_capped_bound hf_meas hf_nonneg hf_intble hf_int hg_meas hg_nonneg hg_le hg_sq hφ
    hα_nonneg hlevel ?_
  have hg_int : Integrable g P₀ := integrable_of_integrable_sq hg_meas hg_sq
  set mg := ∫ y, g y ∂P₀
  have hexp : ∫ x, (g x - mg) ^ 2 ∂P₀ = (∫ x, g x ^ 2 ∂P₀) - mg ^ 2 := by
    have h1 : (fun x => (g x - mg) ^ 2) = fun x => g x ^ 2 - (2 * mg) * g x + mg ^ 2 := by
      funext x; ring
    rw [h1]
    have e1 : ∫ x, (g x ^ 2 - 2 * mg * g x + mg ^ 2) ∂P₀ =
        ∫ x, (g x ^ 2 - 2 * mg * g x) ∂P₀ + ∫ _x, mg ^ 2 ∂P₀ :=
      integral_add (hg_sq.sub (hg_int.const_mul (2 * mg))) (integrable_const _)
    have e2 : ∫ x, (g x ^ 2 - 2 * mg * g x) ∂P₀ = ∫ x, g x ^ 2 ∂P₀ - ∫ x, 2 * mg * g x ∂P₀ :=
      integral_sub hg_sq (hg_int.const_mul (2 * mg))
    have e3 : ∫ x, 2 * mg * g x ∂P₀ = 2 * mg * mg := integral_const_mul _ _
    have e4 : ∫ _x : X, mg ^ 2 ∂P₀ = mg ^ 2 := by simp
    rw [e1, e2, e3, e4]; ring
  rw [← hexp]; exact hVar

end GWCeiling
