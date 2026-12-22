-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.SearchBound
import GwExponent.RobustBound
import GwExponent.Stability.Main
import GwExponent.Footprint.SixthMoment
import GwExponent.Footprint.Discrete

/-!
# The depth exponent 12: headline theorems

These are the statements cited in Appendix C of the accompanying paper.

* `exponent_twelve`: **search theorem.** For every class of adaptive positive quadratic searches
  (at most `D^a` gates, activation and alarm events with at most `D^a` clauses of width at most
  `(log D)^c`) facing any signal family whose gate footprint is `∫ ν⁶ ≤ C₀ D^{-12}`, null alarm
  probability `≤ α` and power `≥ π > α` force expected work `≥ c_ε D^{12-ε}`.
  Proof: `search_bound` with `δ = D^{-ε/18}`, `h = D^{-ε/36}`, `stability` (applied to each `Eᵢ`
  with veto `A`, and to `A` alone with the empty veto at relaxation `h`), choose `Kx = a + 1`;
  the additive errors are `o(1)` and `(1+o(1)) C₀ D^{-12+ε}` multiplies the work.
* `exponent_twelve_seeded`: the same for randomised searches (finite seed space).
* `exponent_twelve_gw`: the GW cubic-chirp family satisfies the footprint hypothesis whenever the
  sampled pair transform obeys the sixth-moment bound with a constant `CT` (`gw_footprint`).
* `exponent_twelve_robust`: **jet theorem**: numerically robust classical programs with
  arbitrary control flow and signed arithmetic, facing a family with the k-linear footprint
  `Φ ≤ D^{-12+η}`, need expected work `≥ D^{12-ε}` (from `robust_power_work` with a cutoff
  `M ≈ (π-α)θ/(20 m Φ K¹²)`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GwExponent

/-- Cancel a common term: if `ofReal π ≤ ofReal a + ofReal q + Y` with `a, q ≥ 0`, then
`ofReal (π - a - q) ≤ Y`. -/
private lemma ennreal_sub_le {π a q : ℝ} {Y : ℝ≥0∞} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : ENNReal.ofReal π ≤ ENNReal.ofReal a + ENNReal.ofReal q + Y) :
    ENNReal.ofReal (π - a - q) ≤ Y := by
  rcases le_total (π - a - q) 0 with hneg | hpos
  · rw [ENNReal.ofReal_eq_zero.2 hneg]
    exact zero_le
  · have hsum : ENNReal.ofReal π
        = ENNReal.ofReal a + ENNReal.ofReal q + ENNReal.ofReal (π - a - q) := by
      rw [← ENNReal.ofReal_add ha hq, ← ENNReal.ofReal_add (by linarith) hpos]
      congr 1
      ring
    rw [hsum] at h
    exact ENNReal.le_of_add_le_add_left
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h

/-- Division form of a cancellation: `ofReal u ≤ ofReal V * C` gives `ofReal (u / V) ≤ C`. -/
private lemma ennreal_div_le {u Vr : ℝ} {C : ℝ≥0∞} (hVr : 0 < Vr)
    (h : ENNReal.ofReal u ≤ ENNReal.ofReal Vr * C) : ENNReal.ofReal (u / Vr) ≤ C := by
  rw [ENNReal.ofReal_div_of_pos hVr]
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at h)

/-- The final cancellation of the search bound: the power `π` forces the cost to be at least
`(π - α) / (2 V)` where `V` bounds the cost coefficient. -/
private lemma search_final {π α Vr : ℝ} {A0 Err K Cost : ℝ≥0∞} (hα : 0 ≤ α) (hαπ : α < π)
    (hVr : 0 < Vr) (hA0 : A0 ≤ ENNReal.ofReal α) (hErr : Err ≤ ENNReal.ofReal ((π - α) / 4))
    (hK : K ≤ ENNReal.ofReal Vr) (hpow : ENNReal.ofReal π ≤ A0 + Err + K * Cost) :
    ENNReal.ofReal (((π - α) / 2) / Vr) ≤ Cost := by
  have h1 : ENNReal.ofReal π ≤ ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 4) + K * Cost :=
    hpow.trans (add_le_add (add_le_add hA0 hErr) le_rfl)
  have hA := ennreal_sub_le hα (by linarith : (0 : ℝ) ≤ (π - α) / 4) h1
  have hB : ENNReal.ofReal ((π - α) / 2) ≤ K * Cost :=
    le_trans (ENNReal.ofReal_le_ofReal (by linarith)) hA
  exact ennreal_div_le hVr (le_trans hB (mul_le_mul' hK le_rfl))

/-- The error term of the search bound: a sum of `ofReal`s, with the card bound `N ≤ W`. -/
private lemma ennreal_err_le (u1 v w W : ℝ) (N : ℕ) (hu : 0 ≤ u1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hN : (N : ℝ) ≤ W) :
    ENNReal.ofReal u1 + (N : ℝ≥0∞) * (ENNReal.ofReal v + ENNReal.ofReal w)
      ≤ ENNReal.ofReal (u1 + W * (v + w)) := by
  rw [← ENNReal.ofReal_add hv hw, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_add hu (mul_nonneg (Nat.cast_nonneg N) (add_nonneg hv hw))]
  apply ENNReal.ofReal_le_ofReal
  have : (N : ℝ) * (v + w) ≤ W * (v + w) := mul_le_mul_of_nonneg_right hN (add_nonneg hv hw)
  linarith

/-- `(1 + ε) G ≤ G + |ε|` for a probability `G ≤ 1`. -/
private lemma ennreal_one_add_mul (ε : ℝ) (G : ℝ≥0∞) (hG : G ≤ 1) :
    ENNReal.ofReal (1 + ε) * G ≤ G + ENNReal.ofReal |ε| := by
  have h1 : ENNReal.ofReal (1 + ε) ≤ 1 + ENNReal.ofReal |ε| := by
    calc ENNReal.ofReal (1 + ε) ≤ ENNReal.ofReal (1 + |ε|) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ε])
      _ = 1 + ENNReal.ofReal |ε| := by
          rw [ENNReal.ofReal_add zero_le_one (abs_nonneg ε), ENNReal.ofReal_one]
  calc ENNReal.ofReal (1 + ε) * G ≤ (1 + ENNReal.ofReal |ε|) * G := mul_le_mul' h1 le_rfl
    _ = G + ENNReal.ofReal |ε| * G := by ring
    _ ≤ G + ENNReal.ofReal |ε| := add_le_add le_rfl (mul_le_of_le_one_right' hG)

/-- The empty positive event has empty set. -/
private lemma empty_set_eq {ι : Type*} {d : ℕ} (bank : ι → Gate d) (u : ℝ) :
    (({ clauses := ∅ } : PosEvent ι)).set bank u = ∅ := by
  ext x
  simp [PosEvent.set, PosEvent.Holds]

/-- `D ^ a * exp (-(D ^ g) / 32) → 0` (the exponential tail of the stability windows). -/
private lemma tendsto_poly_exp (a g : ℝ) (hg : 0 < g) :
    Tendsto (fun D : ℝ => D ^ a * Real.exp (-1 / (32 * D ^ (-g)))) atTop (𝓝 0) := by
  have hT := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / g) (1 / 32)
    (by norm_num)).comp (tendsto_rpow_atTop hg)
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have hy : 0 < D ^ g := Real.rpow_pos_of_pos hD g
  have hy' : D ^ g ≠ 0 := hy.ne'
  have hg' : g ≠ 0 := hg.ne'
  have h1 : (D ^ g) ^ (a / g) = D ^ a := by
    rw [← Real.rpow_mul hD.le]
    congr 1
    field_simp
  have h2 : -(1 / 32) * D ^ g = -1 / (32 * D ^ (-g)) := by
    rw [Real.rpow_neg hD.le]
    field_simp
  simp only [Function.comp_apply]
  rw [h1, h2]

/-- Exponent algebra: `D ^ a * D ^ (-K) = D ^ (-(K - a))`. -/
private lemma rpow_mul_neg (D a K : ℝ) (hD : 0 < D) :
    D ^ a * D ^ (-K) = D ^ (-(K - a)) := by
  rw [← Real.rpow_add hD]
  congr 1
  ring

/-- The total error of the stability windows tends to zero. -/
private lemma tendsto_err (a g Ca Cb Kx : ℝ) (hg : 0 < g) (hK1 : 0 < Kx) (hK2 : 0 < Kx - a)
    (εb : ℝ → ℝ) (hεb : Tendsto εb atTop (𝓝 0)) :
    Tendsto (fun D : ℝ => |εb D| + |Cb| * D ^ (-Kx)
      + D ^ a * (|Ca| * D ^ (-Kx) + Real.exp (-1 / (32 * D ^ (-g))))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun D : ℝ => |εb D|) atTop (𝓝 0) := by
    simpa using hεb.abs
  have h2 : Tendsto (fun D : ℝ => |Cb| * D ^ (-Kx)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hK1).const_mul |Cb|
  have h3 : Tendsto (fun D : ℝ => |Ca| * D ^ (-(Kx - a))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hK2).const_mul |Ca|
  have h4 := tendsto_poly_exp a g hg
  have hsum := ((h1.add h2).add (h3.add h4))
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  have key : D ^ a * (|Ca| * D ^ (-Kx)) = |Ca| * D ^ (-(Kx - a)) := by
    rw [← rpow_mul_neg D a Kx hD]
    ring
  rw [mul_add, key]


theorem exponent_twelve (a c C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (S : Search d ι)
        (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        (Fintype.card ι : ℝ) ≤ D ^ a →
        (∀ i, ((S.act i).clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ (S.act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        ((S.alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ S.alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        (∀ i, ∫⁻ l, ENNReal.ofReal (response (S.bank i) (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        γ d (S.alarmEv.set S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | S.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  -- exponents: e = min ε 1, the stability exponent g = e/36 (so δ^18 = D^(-e/2))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε one_pos
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have he1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = e / 36 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact div_pos he0 (by norm_num)
  have hg1 : g ≤ 1 := by rw [hg]; linarith
  have hg2 : 0 < g / 2 := by linarith
  have hg3 : g / 2 ≤ 1 := by linarith
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ, Kx = |a| + 1 := ⟨_, rfl⟩
  have hK1 : 0 < Kx := by rw [hKx]; linarith [abs_nonneg a]
  have hK2 : 0 < Kx - a := by rw [hKx]; linarith [le_abs_self a]
  -- stability: exponent g for the activation events, g/2 for the alarm event
  obtain ⟨εa, hεa, Ca0, Da, hstA⟩ := stability a c Kx g hg0 hg1
  obtain ⟨εb, hεb, Cb0, Db, hstB⟩ := stability a c Kx (g / 2) hg2 hg3
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = max C₀ 1 := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCw]; exact le_max_right _ _
  have hCw0 : 0 < Cw := by linarith
  -- eventual conditions
  have E1 : ∀ᶠ D : ℝ in atTop, 1 ≤ D := eventually_ge_atTop 1
  have E2 : ∀ᶠ D : ℝ in atTop, D ^ (-g) < 1 / 2 :=
    (tendsto_rpow_neg_atTop hg0).eventually (gt_mem_nhds (by norm_num))
  have E3 : ∀ᶠ D : ℝ in atTop, εa D < 1 := hεa.eventually (gt_mem_nhds one_pos)
  have E4 : ∀ᶠ D : ℝ in atTop, |εb D| + |Cb0| * D ^ (-Kx)
      + D ^ a * (|Ca0| * D ^ (-Kx) + Real.exp (-1 / (32 * D ^ (-g)))) < (π - α) / 4 :=
    (tendsto_err a g Ca0 Cb0 Kx hg0 hK1 hK2 εb hεb).eventually (gt_mem_nhds (by linarith))
  have E5 : ∀ᶠ D : ℝ in atTop, Da ≤ D := eventually_ge_atTop Da
  have E6 : ∀ᶠ D : ℝ in atTop, Db ≤ D := eventually_ge_atTop Db
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and (E5.and E6)))))
  refine ⟨D₁, (π - α) / (4 * Cw), div_pos (by linarith) (by linarith), fun D hD => ?_⟩
  obtain ⟨hD1, hδ2, hεa1, hG, hDa', hDb'⟩ := hD₁ D hD
  intro d ι _ _ S Λ _ μ _ s hs hcard hact halarm hfoot hA0 hpow
  have hD0 : 0 < D := by linarith
  have hδ0 : 0 < D ^ (-g) := Real.rpow_pos_of_pos hD0 _
  have hδh : D ^ (-g) ≤ D ^ (-(g / 2)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hhA : D ^ (-g / 2) ≤ D ^ (-(g / 2)) := le_of_eq (congrArg (fun t => D ^ t) (by ring))
  have hhv : D ^ (-(g / 2) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hT0 : 0 ≤ D ^ (-Kx) := Real.rpow_nonneg hD0.le _
  have hκ : ENNReal.ofReal (1 + εa D) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal (by linarith)
  -- the stability of each activation event, with the alarm event as veto
  have hstab : ∀ i, γ d ((S.act i).set S.bank (D ^ (-g)) \ S.alarmEv.set S.bank (D ^ (-(g / 2))))
      ≤ ENNReal.ofReal (1 + εa D) * γ d ((S.act i).set S.bank 0 \ S.alarmEv.set S.bank 0)
        + ENNReal.ofReal (|Ca0| * D ^ (-Kx)) := by
    intro i
    exact (hstA D hDa' d ι S.bank (S.act i) S.alarmEv hcard (hact i).1 (hact i).2 _ hhA).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hT0)))
  -- the alarm event, with the empty veto
  have hstabA : γ d (S.alarmEv.set S.bank (D ^ (-(g / 2))))
      ≤ γ d (S.alarmEv.set S.bank 0) + ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx)) := by
    have h := hstB D hDb' d ι S.bank S.alarmEv { clauses := ∅ } hcard halarm.1 halarm.2 1 hhv
    simp only [empty_set_eq, Set.sdiff_empty] at h
    calc γ d (S.alarmEv.set S.bank (D ^ (-(g / 2))))
        ≤ ENNReal.ofReal (1 + εb D) * γ d (S.alarmEv.set S.bank 0)
          + ENNReal.ofReal (Cb0 * D ^ (-Kx)) := h
      _ ≤ (γ d (S.alarmEv.set S.bank 0) + ENNReal.ofReal |εb D|)
          + ENNReal.ofReal (|Cb0| * D ^ (-Kx)) :=
          add_le_add (ennreal_one_add_mul _ _ prob_le_one)
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hT0))
      _ = γ d (S.alarmEv.set S.bank 0) + ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx)) := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (abs_nonneg _) hT0)]
          ring
  -- the footprint, with the constant Cw ≥ C₀
  have hfoot' : ∀ i, ∫⁻ l, ENNReal.ofReal (response (S.bank i) (s l) ^ 6) ∂μ
      ≤ ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) := by
    intro i
    refine (hfoot i).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by rw [hCw]; exact le_max_left _ _)
      (Real.rpow_nonneg hD0.le _)
  have hsb := search_bound S μ s hs hδ0 hδ2.le hδh (ENNReal.ofReal (Cw * D ^ (-12 : ℝ)))
    (ENNReal.ofReal (1 + εa D)) (ENNReal.ofReal (|Ca0| * D ^ (-Kx)))
    (ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))) hfoot' hstab hstabA
  -- the error term is at most (π - α) / 4
  have hErr : ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))
      + (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (|Ca0| * D ^ (-Kx))
        + ENNReal.ofReal (Real.exp (-1 / (32 * D ^ (-g)))))
      ≤ ENNReal.ofReal ((π - α) / 4) := by
    refine (ennreal_err_le _ _ _ (D ^ a) (Fintype.card ι)
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hT0))
      (mul_nonneg (abs_nonneg _) hT0) (Real.exp_nonneg _) hcard).trans ?_
    exact ENNReal.ofReal_le_ofReal hG.le
  -- the cost coefficient
  have hpow18 : (D ^ (-g)) ^ 18 = D ^ (-(e / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, hg]
    congr 1
    push_cast
    ring
  have hD12 : 0 < D ^ (-(e / 2)) := Real.rpow_pos_of_pos hD0 _
  have hVr : 0 < 2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hD0 _)) (Real.rpow_pos_of_pos hD0 _)
  have hK : ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
      / ENNReal.ofReal ((D ^ (-g)) ^ 18) ≤ ENNReal.ofReal (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
    rw [hpow18]
    have hnum : ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
        ≤ ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) := by
      calc ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
          ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) := mul_le_mul' hκ le_rfl
        _ = ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) := (ENNReal.ofReal_mul (by norm_num)).symm
    calc ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) / ENNReal.ofReal (D ^ (-(e / 2)))
        ≤ ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) / ENNReal.ofReal (D ^ (-(e / 2))) :=
          ENNReal.div_le_div_right hnum _
      _ = ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ)) / D ^ (-(e / 2))) :=
          (ENNReal.ofReal_div_of_pos hD12).symm
      _ ≤ ENNReal.ofReal (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_neg hD0.le (e / 2), div_inv_eq_mul]
          exact le_of_eq (by ring)
  -- the power bound and the final cancellation
  have hpow2 : ENNReal.ofReal π ≤ γ d (S.alarmEv.set S.bank 0)
      + (ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))
        + (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (|Ca0| * D ^ (-Kx))
          + ENNReal.ofReal (Real.exp (-1 / (32 * D ^ (-g))))))
      + (ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
        / ENNReal.ofReal ((D ^ (-g)) ^ 18)) * ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) :=
    hpow.trans (hsb.trans (le_of_eq (by ring)))
  have hfin := search_final hα hαπ hVr hA0 hErr hK hpow2
  -- the real inequality cε D^(12-ε) ≤ ((π-α)/2)/V
  have hA : 0 < D ^ (-12 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hB : 0 < D ^ (e / 2) := Real.rpow_pos_of_pos hD0 _
  have hPY : D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) ≤ 1 := by
    have h : D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) = D ^ (e / 2 - ε) := by
      rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
      congr 1
      ring
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hreal : (π - α) / (4 * Cw) * D ^ (12 - ε)
      ≤ ((π - α) / 2) / (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
    have key : ((π - α) / 2) / (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2))
        = (π - α) / (4 * Cw) * (1 / (D ^ (-12 : ℝ) * D ^ (e / 2))) := by
      field_simp
      ring
    rw [key]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
    rw [le_div_iff₀ (mul_pos hA hB)]
    linarith [hPY, show D ^ (12 - ε) * (D ^ (-12 : ℝ) * D ^ (e / 2))
      = D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) by ring]
  exact (ENNReal.ofReal_le_ofReal hreal).trans hfin

theorem exponent_twelve_seeded (a c C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Ω : Type) [Fintype Ω]
        (S : Ω → Search d ι) (p : Ω → ℝ≥0∞), ∑ ω, p ω = 1 →
        ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        (Fintype.card ι : ℝ) ≤ D ^ a →
        (∀ ω i, (((S ω).act i).clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ ((S ω).act i).clauses, (cl.card : ℝ) ≤ Real.log D ^ c) →
        (∀ ω, (((S ω).alarmEv.clauses.card : ℝ) ≤ D ^ a ∧
          ∀ cl ∈ (S ω).alarmEv.clauses, (cl.card : ℝ) ≤ Real.log D ^ c)) →
        (∀ ω i, ∫⁻ l, ENNReal.ofReal (response ((S ω).bank i) (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        ∑ ω, p ω * γ d ((S ω).alarmEv.set (S ω).bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∑ ω, p ω * ∫⁻ l, γ d {x | (S ω).alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤
          ∑ ω, p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε one_pos
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have he1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = e / 36 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact div_pos he0 (by norm_num)
  have hg1 : g ≤ 1 := by rw [hg]; linarith
  have hg2 : 0 < g / 2 := by linarith
  have hg3 : g / 2 ≤ 1 := by linarith
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ, Kx = |a| + 1 := ⟨_, rfl⟩
  have hK1 : 0 < Kx := by rw [hKx]; linarith [abs_nonneg a]
  have hK2 : 0 < Kx - a := by rw [hKx]; linarith [le_abs_self a]
  obtain ⟨εa, hεa, Ca0, Da, hstA⟩ := stability a c Kx g hg0 hg1
  obtain ⟨εb, hεb, Cb0, Db, hstB⟩ := stability a c Kx (g / 2) hg2 hg3
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = max C₀ 1 := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCw]; exact le_max_right _ _
  have hCw0 : 0 < Cw := by linarith
  have E1 : ∀ᶠ D : ℝ in atTop, 1 ≤ D := eventually_ge_atTop 1
  have E2 : ∀ᶠ D : ℝ in atTop, D ^ (-g) < 1 / 2 :=
    (tendsto_rpow_neg_atTop hg0).eventually (gt_mem_nhds (by norm_num))
  have E3 : ∀ᶠ D : ℝ in atTop, εa D < 1 := hεa.eventually (gt_mem_nhds one_pos)
  have E4 : ∀ᶠ D : ℝ in atTop, |εb D| + |Cb0| * D ^ (-Kx)
      + D ^ a * (|Ca0| * D ^ (-Kx) + Real.exp (-1 / (32 * D ^ (-g)))) < (π - α) / 4 :=
    (tendsto_err a g Ca0 Cb0 Kx hg0 hK1 hK2 εb hεb).eventually (gt_mem_nhds (by linarith))
  have E5 : ∀ᶠ D : ℝ in atTop, Da ≤ D := eventually_ge_atTop Da
  have E6 : ∀ᶠ D : ℝ in atTop, Db ≤ D := eventually_ge_atTop Db
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and (E5.and E6)))))
  refine ⟨D₁, (π - α) / (4 * Cw), div_pos (by linarith) (by linarith), fun D hD => ?_⟩
  obtain ⟨hD1, hδ2, hεa1, hG, hDa', hDb'⟩ := hD₁ D hD
  intro d ι _ _ Ω _ S p hp Λ _ μ _ s hs hcard hact halarm hfoot hA0 hpow
  have hD0 : 0 < D := by linarith
  have hδ0 : 0 < D ^ (-g) := Real.rpow_pos_of_pos hD0 _
  have hδh : D ^ (-g) ≤ D ^ (-(g / 2)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hhA : D ^ (-g / 2) ≤ D ^ (-(g / 2)) := le_of_eq (congrArg (fun t => D ^ t) (by ring))
  have hhv : D ^ (-(g / 2) / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hT0 : 0 ≤ D ^ (-Kx) := Real.rpow_nonneg hD0.le _
  have hκ : ENNReal.ofReal (1 + εa D) ≤ ENNReal.ofReal 2 :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hstab : ∀ ω i, γ d (((S ω).act i).set (S ω).bank (D ^ (-g))
      \ (S ω).alarmEv.set (S ω).bank (D ^ (-(g / 2))))
      ≤ ENNReal.ofReal (1 + εa D) * γ d (((S ω).act i).set (S ω).bank 0
          \ (S ω).alarmEv.set (S ω).bank 0)
        + ENNReal.ofReal (|Ca0| * D ^ (-Kx)) := by
    intro ω i
    exact (hstA D hDa' d ι (S ω).bank ((S ω).act i) (S ω).alarmEv hcard (hact ω i).1
      (hact ω i).2 _ hhA).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hT0)))
  have hstabA : ∀ ω, γ d ((S ω).alarmEv.set (S ω).bank (D ^ (-(g / 2))))
      ≤ γ d ((S ω).alarmEv.set (S ω).bank 0) + ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx)) := by
    intro ω
    have h := hstB D hDb' d ι (S ω).bank (S ω).alarmEv { clauses := ∅ } hcard (halarm ω).1
      (halarm ω).2 1 hhv
    simp only [empty_set_eq, Set.sdiff_empty] at h
    calc γ d ((S ω).alarmEv.set (S ω).bank (D ^ (-(g / 2))))
        ≤ ENNReal.ofReal (1 + εb D) * γ d ((S ω).alarmEv.set (S ω).bank 0)
          + ENNReal.ofReal (Cb0 * D ^ (-Kx)) := h
      _ ≤ (γ d ((S ω).alarmEv.set (S ω).bank 0) + ENNReal.ofReal |εb D|)
          + ENNReal.ofReal (|Cb0| * D ^ (-Kx)) :=
          add_le_add (ennreal_one_add_mul _ _ prob_le_one)
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hT0))
      _ = γ d ((S ω).alarmEv.set (S ω).bank 0) + ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx)) := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (abs_nonneg _) hT0)]
          ring
  have hfoot' : ∀ ω i, ∫⁻ l, ENNReal.ofReal (response ((S ω).bank i) (s l) ^ 6) ∂μ
      ≤ ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) := by
    intro ω i
    refine (hfoot ω i).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by rw [hCw]; exact le_max_left _ _)
      (Real.rpow_nonneg hD0.le _)
  have hsb := search_bound_seeded S p hp μ s hs hδ0 hδ2.le hδh (ENNReal.ofReal (Cw * D ^ (-12 : ℝ)))
    (ENNReal.ofReal (1 + εa D)) (ENNReal.ofReal (|Ca0| * D ^ (-Kx)))
    (ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))) hfoot' hstab hstabA
  have hErr : ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))
      + (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (|Ca0| * D ^ (-Kx))
        + ENNReal.ofReal (Real.exp (-1 / (32 * D ^ (-g)))))
      ≤ ENNReal.ofReal ((π - α) / 4) := by
    refine (ennreal_err_le _ _ _ (D ^ a) (Fintype.card ι)
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hT0))
      (mul_nonneg (abs_nonneg _) hT0) (Real.exp_nonneg _) hcard).trans ?_
    exact ENNReal.ofReal_le_ofReal hG.le
  have hpow18 : (D ^ (-g)) ^ 18 = D ^ (-(e / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le, hg]
    congr 1
    push_cast
    ring
  have hD12 : 0 < D ^ (-(e / 2)) := Real.rpow_pos_of_pos hD0 _
  have hVr : 0 < 2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hD0 _)) (Real.rpow_pos_of_pos hD0 _)
  have hK : ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
      / ENNReal.ofReal ((D ^ (-g)) ^ 18) ≤ ENNReal.ofReal (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
    rw [hpow18]
    have hnum : ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
        ≤ ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) := by
      calc ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
          ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Cw * D ^ (-12 : ℝ)) := mul_le_mul' hκ le_rfl
        _ = ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) := (ENNReal.ofReal_mul (by norm_num)).symm
    calc ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
        / ENNReal.ofReal (D ^ (-(e / 2)))
        ≤ ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ))) / ENNReal.ofReal (D ^ (-(e / 2))) :=
          ENNReal.div_le_div_right hnum _
      _ = ENNReal.ofReal (2 * (Cw * D ^ (-12 : ℝ)) / D ^ (-(e / 2))) :=
          (ENNReal.ofReal_div_of_pos hD12).symm
      _ ≤ ENNReal.ofReal (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.rpow_neg hD0.le (e / 2), div_inv_eq_mul]
          exact le_of_eq (by ring)
  have hpow2 : ENNReal.ofReal π ≤ ∑ ω, p ω * γ d ((S ω).alarmEv.set (S ω).bank 0)
      + (ENNReal.ofReal (|εb D| + |Cb0| * D ^ (-Kx))
        + (Fintype.card ι : ℝ≥0∞) * (ENNReal.ofReal (|Ca0| * D ^ (-Kx))
          + ENNReal.ofReal (Real.exp (-1 / (32 * D ^ (-g))))))
      + (ENNReal.ofReal (1 + εa D) * ENNReal.ofReal (Cw * D ^ (-12 : ℝ))
        / ENNReal.ofReal ((D ^ (-g)) ^ 18)) * ∑ ω, p ω * ∫⁻ x, ((S ω).cost x : ℝ≥0∞) ∂(γ d) :=
    hpow.trans (hsb.trans (le_of_eq (by ring)))
  have hfin := search_final hα hαπ hVr hA0 hErr hK hpow2
  have hA : 0 < D ^ (-12 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hB : 0 < D ^ (e / 2) := Real.rpow_pos_of_pos hD0 _
  have hPY : D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) ≤ 1 := by
    have h : D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) = D ^ (e / 2 - ε) := by
      rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
      congr 1
      ring
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hreal : (π - α) / (4 * Cw) * D ^ (12 - ε)
      ≤ ((π - α) / 2) / (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2)) := by
    have key : ((π - α) / 2) / (2 * Cw * D ^ (-12 : ℝ) * D ^ (e / 2))
        = (π - α) / (4 * Cw) * (1 / (D ^ (-12 : ℝ) * D ^ (e / 2))) := by
      field_simp
      ring
    rw [key]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
    rw [le_div_iff₀ (mul_pos hA hB)]
    linarith [hPY, show D ^ (12 - ε) * (D ^ (-12 : ℝ) * D ^ (e / 2))
      = D ^ (-12 : ℝ) * D ^ (e / 2) * D ^ (12 - ε) by ring]
  exact (ENNReal.ofReal_le_ofReal hreal).trans hfin

/-- The GW cubic-chirp signal family (`gwSignal`, fixed `κ ≤ κmax`, source population `μ`):
the gate footprint hypothesis of `exponent_twelve` holds with `C₀ = 8 κmax⁶ CT` as soon as the
sampled pair transform satisfies the sixth-moment bound with constant `CT`. -/
theorem exponent_twelve_gw_footprint {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d)
    (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) (t : Fin n → ℝ) {B D κ κmax CT : ℝ} (hB : 0 < B)
    (hD : 0 < D) (hκ : 0 ≤ κ) (hκm : κ ≤ κmax) (hCT : 0 ≤ CT) (μ : Measure (ℝ × ℝ × ℝ))
    (htransfer : ∀ Kc : Matrix (Fin n) (Fin n) ℂ,
      ∫⁻ lam, ‖discResponse t B Kc lam‖ₑ ^ 6 ∂μ ≤
        ENNReal.ofReal CT * ENNReal.ofReal ((∑ j, ∑ k, ‖Kc j k‖ ^ 2) ^ 3))
    (g : Gate d) :
    ∫⁻ lam, ENNReal.ofReal (response g (gwSignal U t B D κ lam) ^ 6) ∂μ ≤
      ENNReal.ofReal (8 * κmax ^ 6 * CT * D ^ (-12 : ℝ)) := by
  have hg := gw_footprint U hU t hB hD hκ μ (ENNReal.ofReal CT) htransfer g
  refine hg.trans ?_
  have h1 : 0 ≤ κ ^ 6 / D ^ 12 := by positivity
  have h2 : (8 : ℝ≥0∞) * ENNReal.ofReal (κ ^ 6 / D ^ 12) * ENNReal.ofReal CT
      = ENNReal.ofReal (8 * (κ ^ 6 / D ^ 12) * CT) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) h1), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  have hD12 : D ^ (-12 : ℝ) = 1 / D ^ 12 := by
    rw [Real.rpow_neg hD.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hk : κ ^ 6 ≤ κmax ^ 6 := by gcongr
  rw [h2, hD12]
  apply ENNReal.ofReal_le_ofReal
  calc 8 * (κ ^ 6 / D ^ 12) * CT = (8 * CT * (1 / D ^ 12)) * κ ^ 6 := by ring
    _ ≤ (8 * CT * (1 / D ^ 12)) * κmax ^ 6 :=
        mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg (by norm_num) hCT) (by positivity))
    _ = 8 * κmax ^ 6 * CT * (1 / D ^ 12) := by ring

/-- If `a ^ (1 / p) ≤ D` then `a ≤ D ^ p` (for `p > 0`, `a ≥ 0`). -/
private lemma le_rpow_of_rpow_inv_le' {a D p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ D) : a ≤ D ^ p := by
  have h1 : (a ^ (1 / p)) ^ p ≤ D ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

/-- Roots of `t ^ 12`: `(t ^ 12) ^ (1/12) = t` and `√(t ^ 12) = t ^ 6` for `t ≥ 0`. -/
private lemma pow12_root {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 12) ^ ((1 : ℝ) / 12) = t ∧ Real.sqrt (t ^ 12) = t ^ 6 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  · rw [show t ^ 12 = (t ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 1000000 in
theorem exponent_twelve_robust (m : ℕ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∀ (d : ℕ) (P : Prog m) (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ)
        [IsProbabilityMeasure μ] (s : Λ → Sp d), Measurable s →
        ∀ K τ : ℝ, 1 ≤ K → K ≤ D ^ η → D ^ (-η) ≤ τ → τ ≤ 1 →
        (∀ l, 1 ≤ l → l ≤ 5 → ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin l => Sp d) ℝ,
          ∫⁻ q, ENNReal.ofReal (|T (fun _ => s q)| ^ ((12 : ℝ) / l)) ∂μ ≤
            ENNReal.ofReal (D ^ (-12 + η)) * ENNReal.ofReal (mfrob2 T ^ ((6 : ℝ) / l))) →
        (∀ M, γ d {x | ¬ Regular P x M K} ≤ ENNReal.ofReal ((π - α) / 4)) →
        γ d {x | ∃ n, (run0 P x n).out = some true} ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ x, μ {q | RobustAlarm P (x + s q) τ} ∂(γ d) →
        ENNReal.ofReal (D ^ (12 - ε)) ≤ expWork (d := d) P := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε one_pos
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  have he1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  obtain ⟨η, hηe⟩ : ∃ η : ℝ, η = e / 50 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηe]; positivity
  have hαπ' : 0 < π - α := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (π - α) / (20 * 10 ^ 12 * ((m : ℝ) + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 4 / (c * (π - α)) := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have hjet : 0 < jetC := by unfold jetC; norm_num
  refine ⟨η, hη, max (max 1 (2 / c)) (max (K0 ^ (1 / (e / 2))) (jetC ^ (1 / η))),
    fun D hD => ?_⟩
  have h1D : (1 : ℝ) ≤ D := le_trans (le_trans (le_max_left 1 (2 / c)) (le_max_left _ _)) hD
  have h2c : 2 / c ≤ D := le_trans (le_trans (le_max_right 1 (2 / c)) (le_max_left _ _)) hD
  have hA : K0 ^ (1 / (e / 2)) ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hB : jetC ^ (1 / η) ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  intro d P Λ _ μ _ s hs K τ hK1 hKD hτ1 hτ2 hext hirr hα' hpow
  have hD0 : 0 < D := by linarith
  have h12 : D ^ (12 : ℝ) = D ^ 12 := by exact_mod_cast Real.rpow_natCast D 12
  -- x = D ^ η, Q = D ^ (12 - e/2), p = D ^ (-(e/2))
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = D ^ η := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_rpow h1D hη.le
  have hx0 : 0 < x := by linarith
  have hxj : jetC ≤ x := by rw [hx]; exact le_rpow_of_rpow_inv_le' hjet.le hη hB
  have hKx : K ≤ x := by rw [hx]; exact hKD
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = D ^ (12 - e / 2) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQD : D ≤ Q := by
    rw [hQ]
    calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ (12 - e / 2) := Real.rpow_le_rpow_of_exponent_le h1D (by linarith)
  have hK0x : K0 ≤ D ^ (e / 2) := le_rpow_of_rpow_inv_le' hK00 (half_pos he0) hA
  have hp : D ^ (-(e / 2)) ≤ c * (π - α) / 4 := by
    rw [Real.rpow_neg hD0.le]
    have h4 : (D ^ (e / 2))⁻¹ ≤ K0⁻¹ := inv_anti₀ (by rw [hK0]; positivity) hK0x
    rw [hK0, inv_div] at h4
    exact h4
  have hQp : D ^ (12 - ε) ≤ Q * D ^ (-(e / 2)) := by
    rw [hQ, ← Real.rpow_add hD0]
    exact Real.rpow_le_rpow_of_exponent_le h1D (by linarith)
  -- F : Q * x ^ 25 = D ^ 12
  have hF : Q * x ^ 25 = D ^ 12 := by
    rw [hQ, hx, ← Real.rpow_natCast (D ^ η) 25, ← Real.rpow_mul hD0.le, ← Real.rpow_add hD0,
      ← h12]
    congr 1
    rw [hηe]
    push_cast
    ring
  -- the cutoff M
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊c * Q⌋₊ := ⟨_, rfl⟩
  have hcQ2 : 2 ≤ c * Q := by
    have h2Q : 2 / c ≤ Q := le_trans h2c hQD
    have h := mul_le_mul_of_nonneg_left h2Q hc0.le
    have e2 : c * (2 / c) = 2 := by field_simp
    linarith
  have hMup : (M : ℝ) ≤ c * Q := by rw [hM]; exact Nat.floor_le (by positivity)
  have hMlo : c * Q - 1 ≤ (M : ℝ) := by rw [hM]; exact (Nat.sub_one_lt_floor _).le
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  -- the threshold: t = (10 x)⁻¹, θ = t ^ 12
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (10 * x) = 1 :=
    ⟨(10 * x)⁻¹, inv_mul_cancel₀ (ne_of_gt (by linarith))⟩
  have ht0 : 0 < t := by
    by_contra h
    have h' : t ≤ 0 := not_lt.mp h
    nlinarith [mul_nonneg (neg_nonneg.mpr h') (by linarith : (0 : ℝ) ≤ 10 * x)]
  have ht1 : t ≤ 1 := by nlinarith [mul_nonneg ht0.le (by linarith : (0 : ℝ) ≤ 10 * x - 1)]
  obtain ⟨hroot1, hroot2⟩ := pow12_root ht0.le
  -- τ ≥ D ^ (-η) = 1 / x
  have hτx : 1 ≤ τ * x := by
    have h1 : D ^ (-η) * x = 1 := by
      rw [Real.rpow_neg hD0.le, hx, inv_mul_cancel₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hτ1 hx0.le
    linarith
  have hKτ : K ≤ x := hKx
  -- hypotheses of robust_power_work
  have h1 : 5 * (t ^ 12) ^ ((1 : ℝ) / 12) ≤ τ := by
    rw [hroot1]
    have : 5 * t * x ≤ τ * x := by nlinarith
    exact le_of_mul_le_mul_right this hx0
  have h2 : 5 * (t ^ 12) ^ ((1 : ℝ) / 12) * K < 1 := by
    rw [hroot1]
    nlinarith [mul_le_mul_of_nonneg_left hKx ht0.le]
  have h3 : jetC * K * Real.sqrt (t ^ 12) ≤ τ := by
    rw [hroot2]
    have hs0 : 0 ≤ t ^ 6 := by positivity
    have e6 : t ^ 6 * (10 * x) ^ 6 = 1 := by rw [← mul_pow, ht, one_pow]
    have hx3 : x ^ 3 ≤ (10 * x) ^ 6 := by
      have : (10 * x) ^ 6 = 10 ^ 6 * x ^ 6 := by ring
      rw [this]
      have hx3' : 1 ≤ x ^ 3 := one_le_pow₀ hx1
      nlinarith [pow_pos hx0 3]
    have hsx : x ^ 3 * t ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hx3 hs0
      linarith
    have hJK : jetC * K ≤ x * x := mul_le_mul hxj hKx (by linarith) hx0.le
    have hA : jetC * K * t ^ 6 * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJK hs0) hx0.le
      have e3 : x * x * t ^ 6 * x = x ^ 3 * t ^ 6 := by ring
      linarith
    exact le_of_mul_le_mul_right (by linarith : jetC * K * t ^ 6 * x ≤ τ * x) hx0
  -- the jet bound (robust_power_work)
  have hθ0 : 0 < t ^ 12 := by positivity
  have hθ1 : t ^ 12 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hmain := robust_power_work P μ s hs M hM1 hK1 hθ0 hθ1 h1 h2 h3
    (ENNReal.ofReal (D ^ (-12 + η))) (ENNReal.ofReal π) (ENNReal.ofReal α)
    (ENNReal.ofReal ((π - α) / 4)) hext hpow hα' (hirr M)
  have hq0 : 0 ≤ (π - α) / 4 := by linarith
  have hΦ : D ^ (-12 + η) = x * (D ^ 12)⁻¹ := by
    rw [Real.rpow_add hD0, Real.rpow_neg hD0.le, h12, hx]; ring
  have hΦ0 : 0 ≤ D ^ (-12 + η) := Real.rpow_nonneg hD0.le _
  have hθ10 : t ^ 12 * (10 * x) ^ 12 = 1 := by rw [← mul_pow, ht, one_pow]
  have hK12 : K ^ 12 ≤ x ^ 12 := pow_le_pow_left₀ (by linarith) hKx 12
  have hxne : x ≠ 0 := hx0.ne'
  have hQne : Q ≠ 0 := hQ0.ne'
  have hQi : x ^ 25 * (D ^ 12)⁻¹ = Q⁻¹ := by
    rw [← hF]; field_simp
  have hBound : 5 * M * m * D ^ (-12 + η) * K ^ 12 * (10 * x) ^ 12 ≤ (π - α) / 4 := by
    rw [hΦ]
    have h5 : 5 * M * m * (x * (D ^ 12)⁻¹) * K ^ 12 * (10 * x) ^ 12
        ≤ 5 * M * m * (x * (D ^ 12)⁻¹) * x ^ 12 * (10 * x) ^ 12 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left hK12
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      positivity
    have h6 : 5 * M * m * (x * (D ^ 12)⁻¹) * x ^ 12 * (10 * x) ^ 12
        = 5 * 10 ^ 12 * m * M * (x ^ 25 * (D ^ 12)⁻¹) := by ring
    rw [hQi] at h6
    have hMQ : (M : ℝ) * Q⁻¹ ≤ c := by
      rw [← div_eq_mul_inv, div_le_iff₀ hQ0]; linarith
    have hpos : (0 : ℝ) ≤ 5 * 10 ^ 12 * m := by positivity
    have h7 : (5 : ℝ) * 10 ^ 12 * m * M * Q⁻¹ ≤ 5 * 10 ^ 12 * m * c := by
      calc (5 : ℝ) * 10 ^ 12 * m * M * Q⁻¹ = (5 * 10 ^ 12 * m) * (M * Q⁻¹) := by ring
        _ ≤ (5 * 10 ^ 12 * m) * c := mul_le_mul_of_nonneg_left hMQ hpos
    have h8 : (5 : ℝ) * 10 ^ 12 * m * c ≤ (π - α) / 4 := by
      have hmm : (5 : ℝ) * 10 ^ 12 * m * c = (π - α) / 4 * (m / (m + 1)) := by
        rw [hc]; field_simp; ring
      rw [hmm]
      have hr : (m : ℝ) / (m + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact mul_le_of_le_one_right hq0 hr
    linarith [h5, h6, h7, h8]
  have hreal : 5 * M * m * D ^ (-12 + η) * K ^ 12 ≤ (π - α) / 4 * t ^ 12 := by
    have hid : 5 * M * m * D ^ (-12 + η) * K ^ 12
        = (5 * M * m * D ^ (-12 + η) * K ^ 12 * (10 * x) ^ 12) * t ^ 12 := by
      linear_combination (-(5 * M * m * D ^ (-12 + η) * K ^ 12 : ℝ)) * hθ10
    rw [hid]
    exact mul_le_mul_of_nonneg_right hBound (by positivity)
  -- the threshold term is at most (π - α)/4
  have hX : 5 * (M : ℝ≥0∞) * (m : ℝ≥0∞) * ENNReal.ofReal (D ^ (-12 + η))
      * ENNReal.ofReal (K ^ 12) / ENNReal.ofReal (t ^ 12) ≤ ENNReal.ofReal ((π - α) / 4) := by
    apply ENNReal.div_le_of_le_mul
    have p0 : (0 : ℝ) ≤ 5 := by norm_num
    have p1 : (0 : ℝ) ≤ 5 * M := mul_nonneg p0 (Nat.cast_nonneg M)
    have p2 : (0 : ℝ) ≤ 5 * M * m := mul_nonneg p1 (Nat.cast_nonneg m)
    have p3 : (0 : ℝ) ≤ 5 * M * m * D ^ (-12 + η) := mul_nonneg p2 hΦ0
    have hL : (5 : ℝ≥0∞) * (M : ℝ≥0∞) * (m : ℝ≥0∞) * ENNReal.ofReal (D ^ (-12 + η))
        * ENNReal.ofReal (K ^ 12) = ENNReal.ofReal (5 * M * m * D ^ (-12 + η) * K ^ 12) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 5 * M * m * D ^ (-12 + η)),
        ENNReal.ofReal_mul p2, ENNReal.ofReal_mul p1, ENNReal.ofReal_mul p0,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [hL, ← ENNReal.ofReal_mul hq0]
    exact ENNReal.ofReal_le_ofReal hreal
  -- split the bound: π = α + 4 q with q = (π - α)/4
  have hsplit : ENNReal.ofReal π = ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 2)
      + ENNReal.ofReal ((π - α) / 2) := by
    rw [← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ α) (by linarith : (0 : ℝ) ≤ (π - α) / 2),
      ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ α + (π - α) / 2)
        (by linarith : (0 : ℝ) ≤ (π - α) / 2)]
    congr 1
    ring
  have hq2 : ENNReal.ofReal ((π - α) / 4) + ENNReal.ofReal ((π - α) / 4)
      = ENNReal.ofReal ((π - α) / 2) := by
    rw [← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ (π - α) / 4)
      (by linarith : (0 : ℝ) ≤ (π - α) / 4)]
    congr 1
    ring
  have hle : ENNReal.ofReal π ≤
      ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 2) + expWork (d := d) P / (M : ℝ≥0∞) := by
    calc ENNReal.ofReal π
        ≤ ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 4) + expWork (d := d) P / (M : ℝ≥0∞)
          + ENNReal.ofReal ((π - α) / 4) := hmain.trans (add_le_add (le_refl _) hX)
      _ = ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 2) + expWork (d := d) P / (M : ℝ≥0∞) := by
          rw [← hq2]; ring
  have h2 : (ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 2)) + ENNReal.ofReal ((π - α) / 2)
      ≤ (ENNReal.ofReal α + ENNReal.ofReal ((π - α) / 2))
        + expWork (d := d) P / (M : ℝ≥0∞) := by
    rw [← hsplit]; exact hle
  have hWM : ENNReal.ofReal ((π - α) / 2) ≤ expWork (d := d) P / (M : ℝ≥0∞) :=
    ENNReal.le_of_add_le_add_left
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h2
  have hMne : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hW2 : ENNReal.ofReal ((π - α) / 2) * (M : ℝ≥0∞) ≤ expWork (d := d) P :=
    (ENNReal.le_div_iff_mul_le (Or.inl hMne) (Or.inl (ENNReal.natCast_ne_top M))).1 hWM
  have hfin : ENNReal.ofReal (D ^ (12 - ε)) ≤ ENNReal.ofReal ((π - α) / 2) * (M : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ (π - α) / 2)]
    apply ENNReal.ofReal_le_ofReal
    have hA1 : Q * (c * (π - α) / 4) ≤ (π - α) / 2 * (c * Q - 1) := by
      nlinarith [mul_nonneg hαπ'.le (sub_nonneg.2 hcQ2)]
    have hA2 : Q * D ^ (-(e / 2)) ≤ Q * (c * (π - α) / 4) :=
      mul_le_mul_of_nonneg_left hp hQ0.le
    have hA3 : (π - α) / 2 * (c * Q - 1) ≤ (π - α) / 2 * M :=
      mul_le_mul_of_nonneg_left hMlo (by linarith)
    linarith [hQp, hA1, hA2, hA3]
  exact hfin.trans hW2

end GwExponent
