-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussBand
import GwExponent.Algebra.GaussChannel

/-!
# The Gaussian separation estimate (GE), given the Fejér domination (package `GaussSepThm`)

Source: GE.md Thm 2.1. Sampled model of `GaussDefs` with label law `μ` (any probability measure), measurable `lam`,
`0 ≤ κ ≤ κmax`, `∑_c |a_c|² ≤ 1`, `1/B`-separated times, revealed set `R_w = revSet t w` (times with `|t_k| < w`):
(i) `ρ(R_w) ≤ (2Bw+1) β²`; (ii) `Λ_{R_w} ≤ C β² (1 + 12B/(l3 w²))` (as `SepConst`) whenever `FejerDom μ t φ lam C l3`;
(iii) `s_j² ≤ β²`, `|s|² ≤ Nt β²`. `FejerDom` is discharged for label laws with bounded density on a box in
`GaussFejerCont` (Steps 2-3).

Proof plan.
* (i) `sep_rho`: pointwise `∑_{j∈R_w} s_j² = ∑_{k : |t_k|<w} ∑_{j : k(j)=k} s_j² ≤ #{k : |t_k| < w} β²` (`Finset.sum_fiberwise`-type
  regrouping, `gSig_time_le`) `≤ (2Bw+1)β²` (`count_inner`); integrate a function bounded by a constant on a probability
  space (`MeasureTheory.integral_mono_of_nonneg` with the constant, `integral_const`, `measure_univ`; non-integrable
  case gives `0`).
* (ii) `sep_lambda`: `(revSet t w)ᶜ = univ.filter (fun j => j.2.1 ∈ K)`, `K = univ.filter (w ≤ |t k|)` (`Finset.compl_filter`,
  `not_lt`). Pointwise `channel_bound`. For each channel `c` apply `hF` to `x = fun k => if k ∈ K then conj(w_{c,k}) else 0`
  (`Finset.sum_ite_mem`), so `∫ ‖Y_c‖² ≤ C ∑_{k,k'∈K} |w_{c,k}||w_{c,k'}| fejW ≤ C (1 + 12B/(l3w²)) ∑_{k∈K} |w_{c,k}|²`
  (`band_bound` with `y = ‖w_c ·‖`). Integrability of `θ ↦ ‖Y_c(lam θ)‖²`: continuous bounded function of `lam θ`
  (`Continuous.comp_aestronglyMeasurable`, `hlam.aestronglyMeasurable`, bound `(∑_k ‖w_{c,k}‖)²`,
  `MeasureTheory.Integrable.of_bound`-type lemma `Integrable.mono'` with `integrable_const`). Then
  `integral_mono_of_nonneg`, `integral_mul_left`, `integral_finset_sum`; finally
  `∑_c ∑_{k∈K} ‖w_{c,k}‖² = ∑_{j∈Rᶜ} u_j²` (`Complex.sq_norm`, `Complex.normSq_mk`, `Fin.sum_univ_two`).
* (iii) `sep_coord`, `sep_total`: `gSig_sq_le`, `gSig_total_le`.
-/

open MeasureTheory Finset

namespace GwExponent.Algebra

variable {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] {cch Nt : ℕ}

/-- The real signal of the sampled model as a family indexed by the label. -/
noncomputable abbrev sigFam (t φ : Fin Nt → ℝ) (B D : ℝ) (lam : Θ → ℝ × ℝ × ℝ) (κ : Θ → ℝ)
    (a : Θ → Fin cch → ℂ) : Θ → GIdx cch Nt → ℝ :=
  fun θ => gSig t φ B D (κ θ) (a θ) (lam θ)


/-! ### Auxiliary lemmas for the proofs -/

/-- `e(x)` has modulus one. -/
private lemma sepT_norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold eC
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Each phasor `v_k(λ)` has modulus one. -/
private lemma sepT_norm_gPhasor (t φ : ℝ) (lam : ℝ × ℝ × ℝ) : ‖gPhasor t φ lam‖ = 1 :=
  sepT_norm_eC _

/-- The phasor is continuous in the label `λ`. -/
private lemma sepT_continuous_gPhasor (t φ : ℝ) : Continuous (fun p : ℝ × ℝ × ℝ => gPhasor t φ p) := by
  unfold gPhasor eC dot3 cubicp
  fun_prop

/-- Triangle inequality for a weighted sum of phasors. -/
private lemma sepT_norm_sum_le {Nt : ℕ} (t φ : Fin Nt → ℝ) (x : Fin Nt → ℂ) (lam : ℝ × ℝ × ℝ) :
    ‖∑ k, x k * gPhasor (t k) (φ k) lam‖ ≤ ∑ k, ‖x k‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, sepT_norm_gPhasor, mul_one]

/-- The squared modulus of a weighted phasor sum is integrable in the label (it is bounded and measurable). -/
private lemma sepT_integrable_sq {Nt : ℕ} (t φ : Fin Nt → ℝ) (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam)
    (x : Fin Nt → ℂ) :
    Integrable (fun θ => ‖∑ k, x k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2) μ := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ => ‖∑ k, x k * gPhasor (t k) (φ k) p‖ ^ 2) := by
    have hS : Continuous (fun p : ℝ × ℝ × ℝ => ∑ k, x k * gPhasor (t k) (φ k) p) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (sepT_continuous_gPhasor _ _)
    exact hS.norm.pow 2
  refine Integrable.mono' (integrable_const ((∑ k, ‖x k‖) ^ 2))
    (hcont.measurable.comp hlam).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (sepT_norm_sum_le t φ x (lam θ)) 2

/-- A sum over a finite set of times is a sum over all times with an indicator. -/
private lemma sepT_sum_K_eq_ite {Nt : ℕ} {M : Type*} [AddCommMonoid M] (K : Finset (Fin Nt)) (f : Fin Nt → M) :
    ∑ k ∈ K, f k = ∑ k, if k ∈ K then f k else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Integrability of the squared modulus of a phasor sum over a finite set of times `K`. -/
private lemma sepT_integrable_sq_K {Nt : ℕ} (t φ : Fin Nt → ℝ) (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam)
    (K : Finset (Fin Nt)) (c : Fin Nt → ℂ) :
    Integrable (fun θ => ‖∑ k ∈ K, c k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2) μ := by
  have e : ∀ θ, ∑ k ∈ K, c k * gPhasor (t k) (φ k) (lam θ)
      = ∑ k, (if k ∈ K then c k else 0) * gPhasor (t k) (φ k) (lam θ) := by
    intro θ
    rw [sepT_sum_K_eq_ite K]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have e2 : (fun θ => ‖∑ k ∈ K, c k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2)
      = fun θ => ‖∑ k, (if k ∈ K then c k else 0) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 :=
    funext fun θ => by rw [e θ]
  rw [e2]
  exact sepT_integrable_sq μ t φ lam hlam _

/-- GE Thm 2.1 (i). -/
theorem sep_rho (t φ : Fin Nt → ℝ) {B D κmax w : ℝ} (hB : 0 < B) (hD : 0 < D) (hw : 0 ≤ w)
    (lam : Θ → ℝ × ℝ × ℝ) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) :
    rhoG μ (sigFam t φ B D lam κ a) (revSet t w) ≤ (2 * B * w + 1) * gaussBetaSq κmax D B := by
  have hκmax : 0 ≤ κmax := by
    obtain ⟨θ0⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hκ θ0).1.trans (hκ θ0).2
  have hβ : 0 ≤ gaussBetaSq κmax D B := div_nonneg hκmax (mul_nonneg (sq_nonneg D) hB.le)
  -- pointwise: the revealed energy is at most one `β²` per revealed time
  have hpt : ∀ θ, ∑ j ∈ revSet (cch := cch) t w, sigFam t φ B D lam κ a θ j ^ 2
      ≤ (2 * B * w + 1) * gaussBetaSq κmax D B := by
    intro θ
    have hmaps : ∀ j ∈ revSet (cch := cch) t w, j.2.1 ∈ univ.filter (fun k => |t k| < w) := by
      intro j hj
      simp only [revSet, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ univ.filter (fun k => |t k| < w), ∑ j ∈ revSet (cch := cch) t w with j.2.1 = k,
          sigFam t φ B D lam κ a θ j ^ 2
        ≤ ∑ k ∈ univ.filter (fun k => |t k| < w), gaussBetaSq κmax D B := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : (revSet t w).filter (fun j : GIdx cch Nt => j.2.1 = k)
              ⊆ univ.filter (fun j : GIdx cch Nt => j.2.1 = k) := by
            intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact hj.2
          calc ∑ j ∈ (revSet t w).filter (fun j : GIdx cch Nt => j.2.1 = k), sigFam t φ B D lam κ a θ j ^ 2
              ≤ ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 = k), sigFam t φ B D lam κ a θ j ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg _)
            _ ≤ gaussBetaSq κmax D B :=
                gSig_time_le t φ hB hD (hκ θ).1 (hκ θ).2 (a θ) (ha θ) (lam θ) k
      _ = ((univ.filter (fun k => |t k| < w)).card : ℝ) * gaussBetaSq κmax D B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * B * w + 1) * gaussBetaSq κmax D B :=
          mul_le_mul_of_nonneg_right (count_inner t hB hw hsep) hβ
  unfold rhoG
  calc ∫ θ, ∑ j ∈ revSet t w, sigFam t φ B D lam κ a θ j ^ 2 ∂μ
      ≤ ∫ _θ, (2 * B * w + 1) * gaussBetaSq κmax D B ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun θ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (integrable_const _) (ae_of_all _ hpt)
    _ = (2 * B * w + 1) * gaussBetaSq κmax D B := by simp

/-- GE Thm 2.1 (ii). -/
theorem sep_lambda (t φ : Fin Nt → ℝ) {B D κmax w l3 C : ℝ} (hB : 0 < B) (hD : 0 < D) (hw : 0 < w)
    (hl3 : 0 < l3) (hC : 0 ≤ C) (lam : Θ → ℝ × ℝ × ℝ) (hlam : Measurable lam) (κ : Θ → ℝ)
    (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax) (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1)
    (hsep : ∀ i j, i ≠ j → 1 / B ≤ |t i - t j|) (hF : FejerDom μ t φ lam C l3) :
    SepConst μ (sigFam t φ B D lam κ a) (revSet t w)
      (C * gaussBetaSq κmax D B * (1 + 12 * B / (l3 * w ^ 2))) := by
  have hκmax : 0 ≤ κmax := by
    obtain ⟨θ0⟩ := nonempty_of_isProbabilityMeasure μ
    exact (hκ θ0).1.trans (hκ θ0).2
  have hβ : 0 ≤ gaussBetaSq κmax D B := div_nonneg hκmax (mul_nonneg (sq_nonneg D) hB.le)
  obtain ⟨K, hKmem⟩ : ∃ K : Finset (Fin Nt), ∀ k, k ∈ K ↔ w ≤ |t k| :=
    ⟨univ.filter (fun k => w ≤ |t k|), fun k => by simp⟩
  have hK : ∀ k ∈ K, w ≤ |t k| := fun k hk => (hKmem k).1 hk
  have hRc : (revSet t w)ᶜ = univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K) := by
    ext j
    simp [revSet, hKmem, not_lt]
  -- the energy identity: `∑_c ∑_{k∈K} |w_{c,k}|² = ∑_{j ∈ Kᶜ-coordinates} u_j²`
  have hsumK : ∀ u : GIdx cch Nt → ℝ,
      ∑ c, ∑ k ∈ K, ‖cplxOf u c k‖ ^ 2 = ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), u j ^ 2 := by
    intro u
    simp only [sepT_sum_K_eq_ite K, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.sq_norm, Complex.normSq_mk, cplxOf]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  unfold SepConst
  intro u
  rw [hRc]
  -- pointwise channel bound (GaussChannel)
  have hpt : ∀ θ, (∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), sigFam t φ B D lam κ a θ j * u j) ^ 2
      ≤ gaussBetaSq κmax D B * ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 :=
    fun θ => channel_bound t φ hB hD (hκ θ).1 (hκ θ).2 (a θ) (ha θ) (lam θ) K u
  -- per channel: Fejér domination and the banded Schur bound
  have hchan : ∀ c : Fin cch,
      ∫ θ, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ
        ≤ C * ((1 + 12 * B / (l3 * w ^ 2)) * ∑ k ∈ K, ‖cplxOf u c k‖ ^ 2) := by
    intro c
    obtain ⟨x, hxdef⟩ : ∃ x : Fin Nt → ℂ, ∀ k, x k = if k ∈ K then starRingEnd ℂ (cplxOf u c k) else 0 :=
      ⟨_, fun k => rfl⟩
    have hx : ∫ θ, ‖∑ k, x k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ
        ≤ C * ∑ k, ∑ k', ‖x k‖ * ‖x k'‖ * fejW l3 (t k) (t k') := hF x
    have e1 : ∀ θ, ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)
        = ∑ k, x k * gPhasor (t k) (φ k) (lam θ) := by
      intro θ
      rw [sepT_sum_K_eq_ite K]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hxdef k]
      split_ifs <;> simp
    have hnormx : ∀ k, ‖x k‖ = if k ∈ K then ‖cplxOf u c k‖ else 0 := by
      intro k
      rw [hxdef k]
      split_ifs <;> simp
    have hdouble : ∑ k, ∑ k', ‖x k‖ * ‖x k'‖ * fejW l3 (t k) (t k')
        = ∑ k ∈ K, ∑ k' ∈ K, ‖cplxOf u c k‖ * ‖cplxOf u c k'‖ * fejW l3 (t k) (t k') := by
      simp only [hnormx, sepT_sum_K_eq_ite K]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ K
      · simp only [hk, ite_true]
        refine Finset.sum_congr rfl fun k' _ => ?_
        by_cases hk' : k' ∈ K <;> simp [hk']
      · simp [hk]
    have hb : ∑ k ∈ K, ∑ k' ∈ K, ‖cplxOf u c k‖ * ‖cplxOf u c k'‖ * fejW l3 (t k) (t k')
        ≤ (1 + 12 * B / (l3 * w ^ 2)) * ∑ k ∈ K, ‖cplxOf u c k‖ ^ 2 :=
      band_bound t K hB hw hl3 hK hsep (fun k => ‖cplxOf u c k‖) (fun k => norm_nonneg _)
    calc ∫ θ, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ
        = ∫ θ, ‖∑ k, x k * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ := by simp only [e1]
      _ ≤ C * ∑ k, ∑ k', ‖x k‖ * ‖x k'‖ * fejW l3 (t k) (t k') := hx
      _ = C * ∑ k ∈ K, ∑ k' ∈ K, ‖cplxOf u c k‖ * ‖cplxOf u c k'‖ * fejW l3 (t k) (t k') := by
          rw [hdouble]
      _ ≤ C * ((1 + 12 * B / (l3 * w ^ 2)) * ∑ k ∈ K, ‖cplxOf u c k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb hC
  have hint : ∀ c : Fin cch, Integrable
      (fun θ => ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2) μ :=
    fun c => sepT_integrable_sq_K μ t φ lam hlam K (fun k => starRingEnd ℂ (cplxOf u c k))
  calc ∫ θ, (∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), sigFam t φ B D lam κ a θ j * u j) ^ 2 ∂μ
      ≤ ∫ θ, gaussBetaSq κmax D B * ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun θ => sq_nonneg _)
          ((integrable_finsetSum univ (fun c _ => hint c)).const_mul _) (ae_of_all _ hpt)
    _ = gaussBetaSq κmax D B * ∑ c, ∫ θ, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) (lam θ)‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum univ (fun c _ => hint c)]
    _ ≤ gaussBetaSq κmax D B * ∑ c, C * ((1 + 12 * B / (l3 * w ^ 2)) * ∑ k ∈ K, ‖cplxOf u c k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hchan c) hβ
    _ = C * gaussBetaSq κmax D B * (1 + 12 * B / (l3 * w ^ 2))
          * ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), u j ^ 2 := by
        rw [← hsumK u, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring

/-- GE Thm 2.1 (iii), per coordinate. -/
theorem sep_coord (t φ : Fin Nt → ℝ) {B D κmax : ℝ} (hB : 0 < B) (hD : 0 < D)
    (lam : Θ → ℝ × ℝ × ℝ) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (θ : Θ) (j : GIdx cch Nt) :
    sigFam t φ B D lam κ a θ j ^ 2 ≤ gaussBetaSq κmax D B := by
  exact gSig_sq_le t φ hB hD (hκ θ).1 (hκ θ).2 (a θ) (ha θ) (lam θ) j

/-- GE Thm 2.1 (iii), total energy. -/
theorem sep_total (t φ : Fin Nt → ℝ) {B D κmax : ℝ} (hB : 0 < B) (hD : 0 < D)
    (lam : Θ → ℝ × ℝ × ℝ) (κ : Θ → ℝ) (a : Θ → Fin cch → ℂ) (hκ : ∀ θ, 0 ≤ κ θ ∧ κ θ ≤ κmax)
    (ha : ∀ θ, ∑ c, ‖a θ c‖ ^ 2 ≤ 1) (θ : Θ) :
    ∑ j, sigFam t φ B D lam κ a θ j ^ 2 ≤ Nt * gaussBetaSq κmax D B := by
  exact gSig_total_le t φ hB hD (hκ θ).1 (hκ θ).2 (a θ) (ha θ) (lam θ)

end GwExponent.Algebra
