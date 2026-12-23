-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpDefs

/-!
# Part Xp: direction caps from segment energy caps (package `XpSegCap`)

Source: `TREESHARED.md` sect. 4 footprint corollary ("only the q with segment energy e_q > s* can enter E_T, at most
h²/s* of them") and the brief, item 2 (flat-envelope hypothesis). The note's count is independent of the number of
segments only because the segment energies are bounded by LABEL-INDEPENDENT caps `e_q` with `∑_q e_q ≤ H`; this is
the hypothesis made explicit here (for the GW family it holds with `e_q = |J_q| κ/(D²B)`, `XpGW`).

* `xp_cap_of_segEnergy`: a direction `u k ∈ V (seg k)` (unit) carries at most the segment energy:
  `⟪u k, s l⟫² ≤ ‖P_{V(seg k)} (s l)‖² ≤ e (seg k)`.
  Plan: `⟪u, s⟫ = ⟪u, P_V s⟫` for `u ∈ V` (`Submodule.inner_starProjection_left_eq_right`-type lemma, or
  `s = P_V s + (s - P_V s)` with `s - P_V s ∈ Vᗮ`), `abs_real_inner_le_norm`, `‖u‖ = 1` (`P.orth.1 k`),
  `sq_le_sq'`/`pow_le_pow_left₀`.
* `xp_sum_cap_le`: `∑ₖ e(seg k) = ∑_q #{k | seg k = q} e_q ≤ R ∑_q e_q ≤ R H`.
  Plan: `Finset.sum_fiberwise` (or `Finset.sum_comp`), `Finset.sum_le_sum` with `e_q ≥ 0`, `Finset.mul_sum`.
-/

namespace GwExponent.Algebra

open GwExponent

theorem xp_cap_of_segEnergy {d Q : ℕ} {Λ : Type*} (P : XpPowerTest d)
    (V : Fin Q → Submodule ℝ (Sp d)) (seg : P.K → Fin Q) (hseg : ∀ k, P.u k ∈ V (seg k))
    (s : Λ → Sp d) (e : Fin Q → ℝ) (he : ∀ q l, ‖(V q).starProjection (s l)‖ ^ 2 ≤ e q) :
    ∀ k l, inner ℝ (P.u k) (s l) ^ 2 ≤ e (seg k) := by
  intro k l
  have hvV : P.u k ∈ V (seg k) := hseg k
  have hnorm : ‖P.u k‖ = 1 := P.orth.1 k
  have hproj : (V (seg k)).starProjection (P.u k) = P.u k :=
    Submodule.starProjection_eq_self_iff.mpr hvV
  -- self-adjointness of the projection, with `P_V u = u`
  have hadj : inner ℝ ((V (seg k)).starProjection (P.u k)) (s l)
      = inner ℝ (P.u k) ((V (seg k)).starProjection (s l)) :=
    Submodule.inner_starProjection_left_eq_right _ _ _
  rw [hproj] at hadj
  -- Cauchy-Schwarz in `V (seg k)`: `|⟪u, P s⟫| ≤ ‖u‖ ‖P s‖ = ‖P s‖`
  have hcs : |inner ℝ (P.u k) ((V (seg k)).starProjection (s l))| ≤
      ‖(V (seg k)).starProjection (s l)‖ := by
    have h1 := abs_real_inner_le_norm (P.u k) ((V (seg k)).starProjection (s l))
    rwa [hnorm, one_mul] at h1
  have hsq : inner ℝ (P.u k) ((V (seg k)).starProjection (s l)) ^ 2 ≤
      ‖(V (seg k)).starProjection (s l)‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs] at h2
  calc inner ℝ (P.u k) (s l) ^ 2
      = inner ℝ (P.u k) ((V (seg k)).starProjection (s l)) ^ 2 := by rw [hadj]
    _ ≤ ‖(V (seg k)).starProjection (s l)‖ ^ 2 := hsq
    _ ≤ e (seg k) := he (seg k) l

theorem xp_sum_cap_le {K : Type*} [Fintype K] {Q : ℕ} (seg : K → Fin Q) (e : Fin Q → ℝ)
    (he0 : ∀ q, 0 ≤ e q) {R H : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ q, ((Finset.univ.filter fun k => seg k = q).card : ℝ) ≤ R) (hH : ∑ q, e q ≤ H) :
    ∑ k, e (seg k) ≤ R * H := by
  -- group the terms by segment: `∑ₖ e(seg k) = ∑_q #{k | seg k = q} e_q`
  calc ∑ k, e (seg k)
      = ∑ q, ∑ k ∈ Finset.univ.filter (fun k => seg k = q), e (seg k) :=
        (Finset.sum_fiberwise Finset.univ seg (fun k => e (seg k))).symm
    _ = ∑ q, ((Finset.univ.filter fun k => seg k = q).card : ℝ) * e q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hc : ∑ k ∈ Finset.univ.filter (fun k => seg k = q), e (seg k)
            = ∑ k ∈ Finset.univ.filter (fun k => seg k = q), e q :=
          Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q, R * e q :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hR q) (he0 q)
    _ = R * ∑ q, e q := by rw [Finset.mul_sum]
    _ ≤ R * H := mul_le_mul_of_nonneg_left hH hR0

end GwExponent.Algebra
