-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PmMismAvg
import GwPaper.PmQuad

/-!
# PmMismLim: the metric is the second-order coefficient of the mismatch

Source: paper Sects. 2.1-2.2 (fractional mismatch `m`, phase metric). With `m(Δ) = 1 - |avg_{[a,b]} e^{iφ_Δ}|²`:
`m(εΔ)/ε² → Δᵀ G Δ` as `ε → 0`, `G = metricOn s t0 a b` (covariance of the phase gradient).

Proof plan:
* `ψ := phase s t0 Δ` is continuous (`PmPhase.continuous_phase`), bounded on `[a,b]` by `M := sup` (`IsCompact.exists_bound_of_continuousOn`,
  take `M ≥ 1`), and `phase s t0 (ε • Δ) t = ε * ψ t` (`PmPhase.phase_smul`).
* Write `w ε = avg e^{iεψ} = 1 + iεA - ε²B/2 + R ε`, `‖R ε‖ ≤ |ε|³M³` for `|ε| ≤ 1/M` (`PmMismAvg.avg_cexp_taylor`).
* `‖w‖² = (1 - ε²B/2 + Re R)² + (εA + Im R)²` (`Complex.sq_norm`/`Complex.normSq_apply`), so
  `|(1 - ‖w‖²)/ε² - (B - A²)| ≤ C |ε|` for `0 < |ε| ≤ min 1 (1/M)` with an explicit `C` (all remaining terms carry a factor `ε³`
  or `ε⁴`; bound `|Re R|, |Im R| ≤ ‖R‖`).
* Conclude with `Metric.tendsto_nhdsWithin_nhds`/squeeze (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`) and
  `B - A² = covOn a b ψ ψ = Δ ⬝ᵥ (G *ᵥ Δ)` (`covOn` unfolds to `avg ψ² - (avg ψ)²`; `PmQuad.quad_metricOn`).

Helper lemmas: `private` or prefix `pmMism_`.
-/

open Real MeasureTheory Matrix Filter Topology

noncomputable section

namespace GwPaper.Pm

private lemma pmMism_core (A B M ε r1 r2 : ℝ) (hε : ε ≠ 0) (hM : 1 ≤ M) (hA : |A| ≤ M) (hB : |B| ≤ M ^ 2)
    (hεM : |ε| * M ≤ 1) (hr1 : |r1| ≤ |ε| ^ 3 * M ^ 3) (hr2 : |r2| ≤ |ε| ^ 3 * M ^ 3) :
    |(1 - ((1 - ε ^ 2 * B / 2 + r1) ^ 2 + (ε * A + r2) ^ 2)) / ε ^ 2 - (B - A ^ 2)| ≤ 8 * M ^ 3 * |ε| := by
  have hE : (1 - ((1 - ε ^ 2 * B / 2 + r1) ^ 2 + (ε * A + r2) ^ 2)) / ε ^ 2 - (B - A ^ 2)
      = (-2 * r1 - (ε ^ 2 * B / 2 - r1) ^ 2 - 2 * ε * A * r2 - r2 ^ 2) / ε ^ 2 := by
    field_simp
    ring
  rw [hE]
  have he : 0 < |ε| := abs_pos.mpr hε
  have hM0 : 0 < M := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hxsq : (|ε| * M) ^ 2 = ε ^ 2 * M ^ 2 := by rw [mul_pow, sq_abs]
  have hx3' : |ε| ^ 3 * M ^ 3 = (|ε| * M) ^ 3 := by ring
  have hxe : ε ^ 2 * |ε| = |ε| ^ 3 := by rw [← sq_abs ε]; ring
  set x := |ε| * M with hx
  have hx0 : 0 < x := mul_pos he hM0
  rw [hx3'] at hr1 hr2
  have hx1 : x ^ 2 ≤ x := by nlinarith
  have hx2 : x ^ 3 ≤ x ^ 2 := by nlinarith [pow_pos hx0 2]
  have hx4 : x ^ 4 ≤ x ^ 3 := by nlinarith [pow_pos hx0 3]
  have hx6 : x ^ 6 ≤ x ^ 3 := by nlinarith [pow_pos hx0 3, pow_pos hx0 4, pow_pos hx0 5]
  have hx5 : x ^ 5 ≤ x ^ 4 := by nlinarith [pow_pos hx0 4]
  have h1 : |ε ^ 2 * B / 2| ≤ x ^ 2 / 2 := by
    have : |B| ≤ M ^ 2 := hB
    rw [abs_le] at this ⊢
    rw [hxsq]
    constructor <;> nlinarith [this.1, this.2]
  have hu : |ε ^ 2 * B / 2 - r1| ≤ 3 / 2 * x ^ 2 := by
    calc _ ≤ |ε ^ 2 * B / 2| + |r1| := abs_sub _ _
      _ ≤ x ^ 2 / 2 + x ^ 3 := add_le_add h1 hr1
      _ ≤ 3 / 2 * x ^ 2 := by linarith
  have hu2 : (ε ^ 2 * B / 2 - r1) ^ 2 ≤ 9 / 4 * x ^ 3 := by
    have := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    nlinarith [pow_pos hx0 3, pow_pos hx0 4]
  have hAr : |ε * A * r2| ≤ x ^ 3 := by
    have h2 : |ε * A| ≤ x := by
      rw [abs_mul]; calc _ ≤ |ε| * M := mul_le_mul_of_nonneg_left hA he.le
        _ = x := rfl
    calc |ε * A * r2| = |ε * A| * |r2| := abs_mul _ _
      _ ≤ x * x ^ 3 := mul_le_mul h2 hr2 (abs_nonneg _) hx0.le
      _ ≤ x ^ 3 := by nlinarith [pow_pos hx0 3, pow_pos hx0 4]
  have hr2s : r2 ^ 2 ≤ x ^ 3 := by
    have := sq_le_sq' (abs_le.mp hr2).1 (abs_le.mp hr2).2
    nlinarith [pow_pos hx0 3]
  have hnum : |-2 * r1 - (ε ^ 2 * B / 2 - r1) ^ 2 - 2 * ε * A * r2 - r2 ^ 2| ≤ 8 * x ^ 3 := by
    have h1' := abs_le.mp hr1
    have h3 := abs_le.mp hAr
    rw [abs_le]
    have e : 2 * ε * A * r2 = 2 * (ε * A * r2) := by ring
    rw [e]
    constructor <;> linarith [sq_nonneg (ε ^ 2 * B / 2 - r1), sq_nonneg r2, h1'.1, h1'.2, h3.1, h3.2]
  rw [abs_div, abs_of_pos hε2, div_le_iff₀ hε2]
  calc _ ≤ 8 * x ^ 3 := hnum
    _ = 8 * M ^ 3 * |ε| * ε ^ 2 := by
        have : x ^ 3 = M ^ 3 * |ε| * ε ^ 2 := by rw [hx, mul_pow, ← hxe]; ring
        rw [mul_assoc, mul_assoc, this]; ring

private lemma pmMism_avg_bound {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) {M : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, |f t| ≤ M) : |avg a b f| ≤ M := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := M)
    (fun t ht => by
      rw [Set.uIoc_of_le hab.le] at ht
      simpa using hf t ⟨ht.1.le, ht.2⟩)
  unfold avg
  rw [abs_div, abs_of_pos hba, div_le_iff₀ hba]
  rw [abs_of_pos hba] at h
  simpa [Real.norm_eq_abs, mul_comm] using h

theorem mismatch_second_order (s : ℕ) (t0 a b : ℝ) (hab : a < b) (Δ : Fin (s + 1) → ℝ) :
    Tendsto (fun ε : ℝ => mismatch s t0 a b (ε • Δ) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (Δ ⬝ᵥ (metricOn s t0 a b *ᵥ Δ))) := by
  set ψ : ℝ → ℝ := phase s t0 Δ with hψdef
  have hψ : Continuous ψ := continuous_phase s t0 Δ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hψ.continuousOn
  set M : ℝ := max C 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hψM : ∀ t ∈ Set.Icc a b, |ψ t| ≤ M := fun t ht => by
    have h1 : |ψ t| ≤ C := by simpa [Real.norm_eq_abs] using hC t ht
    exact h1.trans (le_max_left _ _)
  have hψ2M : ∀ t ∈ Set.Icc a b, |ψ t ^ 2| ≤ M ^ 2 := fun t ht => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hψM t ht) 2
  set A : ℝ := avg a b ψ with hA
  set B : ℝ := avg a b (fun t => ψ t ^ 2) with hB
  have hAM : |A| ≤ M := pmMism_avg_bound hab ψ hψM
  have hBM : |B| ≤ M ^ 2 := pmMism_avg_bound hab _ hψ2M
  have hlim : Δ ⬝ᵥ (metricOn s t0 a b *ᵥ Δ) = B - A ^ 2 := by
    rw [quad_metricOn]
    unfold covOn
    have : (fun t => phase s t0 Δ t * phase s t0 Δ t) = fun t => ψ t ^ 2 := by
      funext t; simp [hψdef, sq]
    rw [this]
    simp only [hA, hB, sq]
    rfl
  rw [hlim]
  -- pointwise error bound for small ε
  have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |mismatch s t0 a b (ε • Δ) / ε ^ 2 - (B - A ^ 2)| ≤ 8 * M ^ 3 * |ε| := by
    have hball : Metric.ball (0:ℝ) (1 / M) ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with ε hε hε0
    have hε0' : ε ≠ 0 := hε0
    have hεM : |ε| * M ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by linarith)] at hε
      exact hε.le
    have hT := avg_cexp_taylor hab hψ hψM hεM
    set w : ℂ := (∫ t in a..b, Complex.exp (Complex.I * ((ε * ψ t : ℝ) : ℂ))) / ((b - a : ℝ) : ℂ) with hw
    set R : ℂ := w - (1 + Complex.I * (ε : ℂ) * (A : ℂ) - (ε : ℂ) ^ 2 / 2 * (B : ℂ)) with hR
    have hRn : ‖R‖ ≤ |ε| ^ 3 * M ^ 3 := hT
    have hmis : mismatch s t0 a b (ε • Δ) = 1 - ‖w‖ ^ 2 := by
      unfold mismatch
      have : ∀ t, phase s t0 (ε • Δ) t = ε * ψ t := fun t => phase_smul s t0 ε Δ t
      simp only [this]
      rfl
    have hre : w.re = 1 - ε ^ 2 * B / 2 + R.re := by
      have : w = R + (1 + Complex.I * (ε : ℂ) * (A : ℂ) - (ε : ℂ) ^ 2 / 2 * (B : ℂ)) := by rw [hR]; ring
      rw [this]; simp [pow_two]; ring
    have him : w.im = ε * A + R.im := by
      have : w = R + (1 + Complex.I * (ε : ℂ) * (A : ℂ) - (ε : ℂ) ^ 2 / 2 * (B : ℂ)) := by rw [hR]; ring
      rw [this]; simp [pow_two]; ring
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hmis, hn, hre, him]
    exact pmMism_core A B M ε R.re R.im hε0' hM1 hAM hBM hεM
      ((Complex.abs_re_le_norm R).trans hRn) ((Complex.abs_im_le_norm R).trans hRn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun ε : ℝ => 8 * M ^ 3 * |ε|) ?_ ?_
  · filter_upwards [hev] with ε hε
    simpa only [Real.norm_eq_abs, abs_abs] using hε
  · have : Tendsto (fun ε : ℝ => 8 * M ^ 3 * |ε|) (𝓝[≠] 0) (𝓝 (8 * M ^ 3 * |(0:ℝ)|)) :=
      ((continuous_abs.const_mul _).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using this

end GwPaper.Pm
