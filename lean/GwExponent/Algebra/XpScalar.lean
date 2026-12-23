-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: scalar inequalities (package `XpScalar`)

Source: `TREESHARED.md` sect. 4 (proof of Lemma TIL and its footprint corollary), `CROSSCORR.md` sect. 2 Step 2-3 and
sect. 7 item 5. Pure real analysis, no measure theory.

* `xp_neg_sub_log_le`: `-x - log(1-x) ≤ x²/(2(1-x))` on `[0,1)`.
  Plan: `f x = x²/(2(1-x)) + x + log(1-x)` has `f 0 = 0` and `f' x = x²/(2(1-x)²) ≥ 0` on `[0,1)`; use
  `monotoneOn_of_deriv_nonneg` on `Set.Ico 0 1` (convex), exactly as `GwExponent.QuadMGF.quad_log_bound`
  (Stability/QuadMGF.lean) does for a similar function (copy its `HasDerivAt` bookkeeping). Alternative without
  derivatives: `Real.log_le_sub_one_of_pos` is too weak (loses a factor 2); use the derivative route.
* `xp_gauss_exp_le`: the same divided by 2 (the form produced by `QuadMGF.gauss_mgf1`): `linarith` from the first.
* `xp_rpow_le_max`: `p^(1-ε/L) ≤ e^ε max(p, e^{-L})` for `p ≥ 0`, `0 < ε < L`.
  Plan: put `a = 1 - ε/L ∈ (0,1)`. Case `p ≤ e^{-L}`: `Real.rpow_le_rpow` (base monotone, `a ≥ 0`) gives
  `p^a ≤ (e^{-L})^a = exp(-L a) = exp(ε - L) = e^ε e^{-L}` (`Real.exp_mul`/`Real.rpow_def_of_pos`).
  Case `e^{-L} < p ≤ 1`: `p^a = p * p^(-ε/L)` (`Real.rpow_add`/`Real.rpow_sub_one`), and
  `p^(-ε/L) = exp(-(ε/L) log p) ≤ exp((ε/L) L) = e^ε` since `-log p < L` (`Real.log_exp`, `Real.log_lt_log`).
  Case `p > 1`: `p^a ≤ p^1 = p ≤ e^ε p` (`Real.rpow_le_rpow_of_exponent_le`, `Real.one_le_exp`).
* `xp_tilExp_le`: off the footprint (`Eₖ ≤ σ`, `∑ Eₖ ≤ H`, `lam σ ≤ 1/2`) the TIL exponent is `≤ lam σ H / 2`.
  Plan: termwise `lam Eₖ²/(4(1 - lam Eₖ)) ≤ lam σ Eₖ / 2` (since `1 - lam Eₖ ≥ 1/2`, `Eₖ ≤ σ`;
  `div_le_iff₀`, `nlinarith`), then `Finset.sum_le_sum`, `Finset.mul_sum`.
* `xp_card_cap_le`: `#{k | σ < cap k} ≤ (∑ cap)/σ` for nonnegative caps.
  Plan: `σ * #filter = ∑_{filter} σ ≤ ∑_{filter} cap ≤ ∑ cap` (`Finset.card_nsmul_le_sum`-style:
  `Finset.sum_le_sum` on the filter, `Finset.sum_le_sum_of_subset_of_nonneg`), then `le_div_iff₀`.
* `xp_lam_sStar`: the arithmetic of the footprint corollary with `lam = L/ε`, `σ = s* = ε²/(H L)`:
  `lam σ = ε/H ≤ 1/2`, `lam σ H / 2 = ε/2`, `1 - 1/lam = 1 - ε/L`. Plan: `unfold xpSStar; field_simp; linarith`.
-/

namespace GwExponent.Algebra

theorem xp_neg_sub_log_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x - Real.log (1 - x) ≤ x ^ 2 / (2 * (1 - x)) := by
  have hd : ∀ v : ℝ, v < 1 →
      HasDerivAt (fun w : ℝ => w ^ 2 / (2 * (1 - w)) + w + Real.log (1 - w))
        (v ^ 2 / (2 * (1 - v) ^ 2)) v := by
    intro v hv
    have h1 : (1 - v) ≠ 0 := (sub_pos.2 hv).ne'
    have hA : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := (hasDerivAt_id v).const_sub 1
    have hB : HasDerivAt (fun w : ℝ => 2 * (1 - w)) (2 * (-1)) v := hA.const_mul 2
    have hC : HasDerivAt (fun w : ℝ => w ^ 2) ((2 : ℕ) * v ^ (2 - 1)) v := hasDerivAt_pow 2 v
    have hD := (hC.div hB (mul_ne_zero two_ne_zero h1)).add (hasDerivAt_id v)
    have hL := hA.log h1
    have hT := hD.add hL
    refine hT.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun w : ℝ => w ^ 2 / (2 * (1 - w)) + w + Real.log (1 - w))
      (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun v : ℝ => v ^ 2 / (2 * (1 - v) ^ 2)) ?_ ?_ ?_
    · intro v hv
      exact (hd v hv.2).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      exact (hd v hv.2).hasDerivWithinAt
    · intro v _
      positivity
  have h0 := hmono (Set.left_mem_Ico.2 one_pos) ⟨hx0, hx1⟩ hx0
  norm_num at h0
  linarith

theorem xp_gauss_exp_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -(x / 2 + (1 / 2) * Real.log (1 - x)) ≤ x ^ 2 / (4 * (1 - x)) := by
  have h := xp_neg_sub_log_le hx0 hx1
  have e : x ^ 2 / (4 * (1 - x)) = (x ^ 2 / (2 * (1 - x))) / 2 := by
    rw [div_div]
    congr 1
    ring
  rw [e]
  linarith

theorem xp_rpow_le_max {p ε L : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (hεL : ε < L) :
    p ^ (1 - ε / L) ≤ Real.exp ε * max p (Real.exp (-L)) := by
  have hL : 0 < L := lt_trans hε hεL
  have hεL' : ε / L ≤ 1 := (div_le_one hL).2 hεL.le
  have ha0 : 0 ≤ 1 - ε / L := by linarith
  rcases le_or_gt p (Real.exp (-L)) with h | h
  · have h1 : p ^ (1 - ε / L) ≤ (Real.exp (-L)) ^ (1 - ε / L) :=
      Real.rpow_le_rpow hp h ha0
    have hexp : -L * (1 - ε / L) = ε + -L := by
      field_simp
      ring
    rw [← Real.exp_mul, hexp, Real.exp_add] at h1
    have h3 : Real.exp ε * Real.exp (-L) ≤ Real.exp ε * max p (Real.exp (-L)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
    linarith
  · have hp0 : 0 < p := lt_trans (Real.exp_pos _) h
    have hlog : -L < Real.log p := by
      have := Real.log_lt_log (Real.exp_pos _) h
      rwa [Real.log_exp] at this
    have hq : ε / L * L = ε := div_mul_cancel₀ ε hL.ne'
    have key := mul_lt_mul_of_pos_left hlog (div_pos hε hL)
    have hineq : Real.log p * (1 - ε / L) ≤ ε + Real.log p := by
      nlinarith
    rw [Real.rpow_def_of_pos hp0]
    have h2 : Real.exp (Real.log p * (1 - ε / L)) ≤ Real.exp (ε + Real.log p) :=
      Real.exp_le_exp.2 hineq
    rw [Real.exp_add, Real.exp_log hp0] at h2
    have h3 : Real.exp ε * p ≤ Real.exp ε * max p (Real.exp (-L)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
    linarith

theorem xp_tilExp_le {K : Type*} [Fintype K] {lam σ H : ℝ} (E : K → ℝ) (hlam : 0 ≤ lam)
    (hσ : 0 ≤ σ) (hH : 0 ≤ H) (hE0 : ∀ k, 0 ≤ E k) (hEσ : ∀ k, E k ≤ σ) (hsum : ∑ k, E k ≤ H)
    (hlσ : lam * σ ≤ 1 / 2) :
    xpTilExp lam E ≤ lam * σ * H / 2 := by
  have term : ∀ k, lam * E k ^ 2 / (4 * (1 - lam * E k)) ≤ lam * σ / 2 * E k := by
    intro k
    have hle : lam * E k ≤ lam * σ := mul_le_mul_of_nonneg_left (hEσ k) hlam
    have hden : 2 ≤ 4 * (1 - lam * E k) := by linarith
    have h3 : lam * E k ^ 2 ≤ lam * σ * E k := by
      have := mul_le_mul_of_nonneg_right hle (hE0 k)
      nlinarith
    calc lam * E k ^ 2 / (4 * (1 - lam * E k)) ≤ lam * E k ^ 2 / 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hlam (sq_nonneg _)) (by norm_num) hden
      _ ≤ lam * σ / 2 * E k := by linarith
  unfold xpTilExp
  calc ∑ k, lam * E k ^ 2 / (4 * (1 - lam * E k)) ≤ ∑ k, lam * σ / 2 * E k :=
        Finset.sum_le_sum fun k _ => term k
    _ = lam * σ / 2 * ∑ k, E k := by rw [Finset.mul_sum]
    _ ≤ lam * σ / 2 * H := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = lam * σ * H / 2 := by ring

theorem xp_card_cap_le {K : Type*} [Fintype K] (cap : K → ℝ) (hcap : ∀ k, 0 ≤ cap k) {σ : ℝ}
    (hσ : 0 < σ) :
    ((Finset.univ.filter fun k => σ < cap k).card : ℝ) ≤ (∑ k, cap k) / σ := by
  rw [le_div_iff₀ hσ]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => σ < cap k), σ ≤
      ∑ k ∈ Finset.univ.filter (fun k => σ < cap k), cap k :=
    Finset.sum_le_sum fun k hk => (Finset.mem_filter.1 hk).2.le
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => σ < cap k), cap k ≤ ∑ k, cap k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hcap k)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem xp_lam_sStar {ε H L : ℝ} (hε : 0 < ε) (hεL : ε < L) (hH : 2 * ε ≤ H) :
    L / ε * xpSStar ε H L ≤ 1 / 2 ∧ L / ε * xpSStar ε H L * H / 2 = ε / 2 ∧
      1 - 1 / (L / ε) = 1 - ε / L ∧ 1 < L / ε ∧ 0 < xpSStar ε H L := by
  have hL : 0 < L := lt_trans hε hεL
  have hH0 : 0 < H := by linarith
  have hs : L / ε * xpSStar ε H L = ε / H := by
    unfold xpSStar
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, div_le_iff₀ hH0]
    linarith
  · rw [hs]
    field_simp
  · rw [one_div_div]
  · rw [one_lt_div hε]
    exact hεL
  · unfold xpSStar
    positivity

end GwExponent.Algebra
