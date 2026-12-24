-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaDefs

/-!
# Ca: iterated finite differences of a `C^n` function converge to the `n`-th derivative

**Statement.** For `G : Θ → ℝ` of class `C^n` and `v : Fin n → Θ`:
`h⁻ⁿ Σ_{s ⊆ Fin n} (-1)^{n-|s|} G(x + h Σ_{i∈s} v i) → D^n G(x)[v]` as `h → 0`, `h ≠ 0`.
Used with `n ≤ 2` for the paths (CaJetDiff) and `n ≤ 4` for the covariance `Rcov ∘ γ` (CaJetCov).

**Plan.** Induction on `n`, generalising `G`, `x` and proving the locally uniform version
`sup_{‖y - x‖ ≤ r} |Δ_h G(y)/hⁿ - D^nG(y)[v]| → 0` (or directly the integral representation):
`Δ^{(n+1)}_h G(x) = Δ^{(n)}_h [G(· + h v_n) - G](x)` (split the subset sum by membership of the last index:
`Finset.sum_powerset_insert`-type / `Fin.consEquiv`, `Finset.powerset` of `Fin (n+1)` via `Fin.snoc`), and
`G(y + h v) - G(y) = h ∫_0^1 DG(y + s h v)[v] ds` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`HasFDerivAt.comp_hasDerivAt`). Hence `Δ^{(n+1)}_h G(x)/h^{n+1} = ∫_0^1 Δ^{(n)}_h [DG(·)[v_n]](x + s h v_n)/hⁿ ds` and the
induction hypothesis (applied to the `C^n` function `y ↦ DG(y)[v_n]`, uniformly for `s ∈ [0,1]`) plus continuity of
`D^{n+1} G` at `x` gives the limit `D^n(DG(·)[v_n])(x)[v₀..v_{n-1}] = D^{n+1}G(x)[..]`
(`iteratedFDeriv_succ_apply_right`/`_left` and symmetry not needed if the last vector is peeled consistently).
Alternative route: Taylor's formula with Peano remainder (`taylor_mean_remainder` along lines) — longer.
About 250 lines; may be split into a lemma file for `n = 1, 2` and the induction.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

/-- Iterated finite difference, vector-valued version. -/
def caFdD {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (G : E → F) (h : ℝ) (y : E) (v : Fin n → E) : F :=
  ∑ s : Finset (Fin n), ((-1 : ℝ) ^ (n - s.card)) • G (y + h • ∑ i ∈ s, v i)

lemma caFd_sum_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Finset (Fin (n+1)) → M) :
    ∑ s, f s = ∑ s : Finset (Fin n),
      (f (s.map Fin.castSuccEmb) + f (insert (Fin.last n) (s.map Fin.castSuccEmb))) := by
  classical
  have hp : (Finset.univ : Finset (Finset (Fin (n+1)))) =
      (insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb)).powerset := by
    rw [← Finset.powerset_univ, Fin.univ_castSuccEmb, Finset.cons_eq_insert]
  have hm : (Finset.univ.map Fin.castSuccEmb : Finset (Fin (n+1))).powerset =
      (Finset.univ : Finset (Finset (Fin n))).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and, Finset.subset_map_iff,
      Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨u, -, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, Finset.subset_univ _, rfl⟩
  rw [hp, Finset.sum_powerset_insert (by simp), hm, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_add_distrib]
  rfl

lemma caFd_split {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (n : ℕ) (G : E → F) (h : ℝ) (y : E) (v : Fin (n+1) → E) :
    caFdD (n+1) G h y v =
      caFdD n G h (y + h • v (Fin.last n)) (Fin.init v) - caFdD n G h y (Fin.init v) := by
  unfold caFdD
  rw [caFd_sum_split, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (s.map Fin.castSuccEmb).card = s.card := Finset.card_map _
  have h2 : (insert (Fin.last n) (s.map Fin.castSuccEmb)).card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), h1]
  have h3 : ∑ i ∈ s.map Fin.castSuccEmb, v i = ∑ i ∈ s, Fin.init v i := by
    simp [Finset.sum_map, Fin.init]
  have h4 : ∑ i ∈ insert (Fin.last n) (s.map Fin.castSuccEmb), v i =
      v (Fin.last n) + ∑ i ∈ s, Fin.init v i := by
    rw [Finset.sum_insert (by simp), h3]
  have hs : s.card ≤ n := by simpa using s.card_le_univ
  rw [h1, h2, h3, h4, show n + 1 - s.card = (n - s.card) + 1 by omega,
    show n + 1 - (s.card + 1) = n - s.card by omega, pow_succ, smul_add, ← add_assoc]
  simp only [mul_neg_one, neg_smul]
  abel

lemma caFd_main {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F), ContDiff ℝ n G →
      ∀ (x : E) (v : Fin n → E) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ h : ℝ, ∀ y : E, h ≠ 0 → |h| < δ →
        ‖y - x‖ < δ → ‖(h ^ n)⁻¹ • caFdD n G h y v - iteratedFDeriv ℝ n G x v‖ ≤ ε := by
  induction n with
  | zero =>
    intro F _ _ G hG x v ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hG.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun h y _ _ hy => ?_⟩
    have : caFdD 0 G h y v = G y := by
      simp [caFdD, Subsingleton.elim (default : Finset (Fin 0)) ∅]
    rw [this, iteratedFDeriv_zero_apply, pow_zero, inv_one, one_smul, ← dist_eq_norm]
    exact (hδ' (by rwa [dist_eq_norm])).le
  | succ n ih =>
    intro F _ _ G hG x v ε hε
    set w := v (Fin.last n) with hw
    set u := Fin.init v with hu
    have hDG : ContDiff ℝ n (fderiv ℝ G) := hG.fderiv_right (by simp)
    have hG1 : Differentiable ℝ G := hG.differentiable (by simp)
    set L := iteratedFDeriv ℝ n (fderiv ℝ G) x u with hLdef
    have hL : iteratedFDeriv ℝ (n+1) G x v = L w := iteratedFDeriv_succ_apply_right v
    obtain ⟨δ', hδ'pos, hδ'⟩ := ih (fderiv ℝ G) hDG x u (ε / (‖w‖ + 1)) (by positivity)
    set δ := δ' / (2 * (‖w‖ + 1)) with hδdef
    have hδpos : 0 < δ := by positivity
    have hδeq : δ * (2 * (‖w‖ + 1)) = δ' := by rw [hδdef]; field_simp
    refine ⟨δ, hδpos, fun h y hh hhδ hyδ => ?_⟩
    let g : ℝ → F := fun t => (h ^ n)⁻¹ • caFdD n G h (y + t • w) u - t • L w
    have hgd : ∀ t, HasDerivAt g (((h ^ n)⁻¹ • caFdD n (fderiv ℝ G) h (y + t • w) u - L) w) t := by
      intro t
      have hs : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))),
          HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ (n - s.card)) • G (y + t • w + h • ∑ i ∈ s, u i))
            (((-1 : ℝ) ^ (n - s.card)) • fderiv ℝ G (y + t • w + h • ∑ i ∈ s, u i) w) t := by
        intro s _
        have hl : HasDerivAt (fun t : ℝ => y + t • w + h • ∑ i ∈ s, u i) w t := by
          simpa using (((hasDerivAt_id t).smul_const w).const_add y).add_const (h • ∑ i ∈ s, u i)
        exact ((hG1 _).hasFDerivAt.comp_hasDerivAt t hl).const_smul _
      have := ((HasDerivAt.fun_sum hs).const_smul ((h ^ n)⁻¹)).sub ((hasDerivAt_id t).smul_const (L w))
      refine this.congr_deriv ?_
      simp only [caFdD, sub_apply, smul_apply,
        FunLike.coe_sum, Finset.sum_apply, one_smul]
    have hbound : ∀ t ∈ Set.uIcc 0 h, ‖deriv g t‖ ≤ ε / (‖w‖ + 1) * ‖w‖ := by
      intro t ht
      rw [(hgd t).deriv]
      have htabs : |t| ≤ |h| := by simpa using Set.abs_sub_left_of_mem_uIcc ht
      have hyt : ‖y + t • w - x‖ < δ' := by
        have : ‖y + t • w - x‖ ≤ ‖y - x‖ + |t| * ‖w‖ := by
          rw [show y + t • w - x = (y - x) + t • w by abel]
          exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
        have hw0 := norm_nonneg w
        nlinarith [mul_le_mul_of_nonneg_right htabs hw0, mul_le_mul_of_nonneg_right hhδ.le hw0]
      have hhδ' : |h| < δ' := by nlinarith [norm_nonneg w]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hδ' h _ hh hhδ' hyt) (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hgd t).differentiableAt) hbound
      (convex_uIcc 0 h) Set.left_mem_uIcc Set.right_mem_uIcc
    have hid : (h ^ (n + 1))⁻¹ • caFdD (n + 1) G h y v - iteratedFDeriv ℝ (n + 1) G x v =
        h⁻¹ • (g h - g 0) := by
      rw [caFd_split, hL]
      simp only [g, zero_smul, add_zero, sub_zero, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ hh, one_smul, pow_succ, mul_inv, mul_comm (h ^ n)⁻¹ h⁻¹, ← hw, ← hu]
      abel
    rw [hid, norm_smul, norm_inv, Real.norm_eq_abs]
    have hhpos : 0 < |h| := abs_pos.2 hh
    rw [sub_zero, Real.norm_eq_abs] at hmvt
    calc |h|⁻¹ * ‖g h - g 0‖ ≤ |h|⁻¹ * (ε / (‖w‖ + 1) * ‖w‖ * |h|) :=
          mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = ε / (‖w‖ + 1) * ‖w‖ := by field_simp
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg w]

theorem ca_iterDiff_tendsto (n : ℕ) (G : Θ → ℝ) (hG : ContDiff ℝ n G) (x : Θ) (v : Fin n → Θ) :
    Tendsto (fun h : ℝ => (∑ s : Finset (Fin n), (-1 : ℝ) ^ (n - s.card) * G (x + h • ∑ i ∈ s, v i)) / h ^ n)
      (𝓝[≠] 0) (𝓝 (iteratedFDeriv ℝ n G x v)) := by
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := caFd_main n G hG x v (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun h hh hdist => ?_⟩
  have hh0 : h ≠ 0 := hh
  have hhd : |h| < δ := by simpa [Real.dist_eq] using hdist
  have := hδ' h x hh0 hhd (by simpa using hδ)
  rw [dist_eq_norm]
  have heq : (∑ s : Finset (Fin n), (-1 : ℝ) ^ (n - s.card) * G (x + h • ∑ i ∈ s, v i)) / h ^ n =
      (h ^ n)⁻¹ • caFdD n G h x v := by
    simp [caFdD, div_eq_inv_mul]
  rw [heq]
  linarith

end GwPaper.Cr
