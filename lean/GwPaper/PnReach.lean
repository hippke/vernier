-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PnSegment
import GwPaper.PmSqrtLaw
import GwPaper.PnCosh
import GwPaper.PnSegCap

/-!
# PnReach: the reach of incoherent sums is `D² ∝ T √N`, both directions, for every `N ≥ 1`

`reachD2 N α β g T m` = supremum of `D²` over the depths detectable at level `α`, power `β` by a test on the sum of `N` segment
statistics (`PnDefs`). With `X = 0.24 g T (1 - m) > 0`:
* `pn_reachD2_bounds`: `X √N / 140 ≤ reachD2 N 0.01 0.9 g T m ≤ X √N / 5.8`.
  Lower bound: the Chebyshev threshold test of group Pm (`GwPaper.Pm.incoherent_detects_paper`, frozen statement in
  `PmSqrtLaw.lean`) detects `D² = X √N / 140`. Upper bound: `PnSegment.pn_sum_test_fails`.
* `pn_reachD2_doubling`: `√2 · 5.8/140 ≤ reachD2 (2N) / reachD2 N ≤ √2 · 140/5.8` (doubling the summed segment count raises the
  reach in `D²` by `√2` up to the fixed factor `140/5.8 ≈ 24.1` of the two bounds).

Proof plan.
* Let `S = {D2 | ∃ D > 0, D² = D2 ∧ detectableOnSum N 0.01 0.9 g T m D}`.
  - Element: `D₀ = √(X √N / 140) > 0` (`Real.sqrt_pos`, `Real.sqrt_pos.2 (Nat.cast_pos.2 hN)`), `D₀² = X√N/140` (`Real.sq_sqrt`).
    `detectableOnSum` witness `B = Set.Ici (chebThr (4 * N) 0.01)` (`measurableSet_Ici`); `{x | sumSq a x ∈ Set.Ici η} =
    {x | η ≤ sumSq a x}` (`Set.mem_Ici`, `rfl`). Power for a given `a` with `Σ a² = N ν(D₀)`: second conjunct of
    `incoherent_detects_paper N hN g T m D₀ hD₀ a ha (le_of_eq ..)`. Level: first conjunct of the same theorem applied to the
    spread vector `a₀ = fun _ => √(N ν(D₀) / (4N))` (`PnCosh.pn_spread_sum_sq`, `ν(D₀) = X/D₀² > 0` by `PnSegCap.pn_nu_eq`).
  - Upper bound of `S`: if `D2 ∈ S` with witness `D`, `B`, and `D² ≥ X √N/5.8`, pick the spread vector `a` with `Σ a² = N ν`
    (`ν = X/D² > 0`, `PnSegCap.pn_nu_eq`, `PnCosh.pn_spread_sum_sq`); then `0.9 ≤ P_a(B)` contradicts `pn_sum_test_fails`
    (`not_le.2`). Hence `D2 < X√N/5.8`.
  - `le_csSup ⟨X√N/5.8, upper⟩ element` and `csSup_le ⟨_, element⟩ upper`.
* `pn_reachD2_doubling`: bounds at `N` and `2N` (`2N ≥ 1`), `√(2N) = √2 √N` (`Nat.cast_mul`, `Real.sqrt_mul`), positivity of
  `reachD2 N` from the lower bound, `div_le_div_iff₀`, `le_div_iff₀`, `div_le_iff₀`; `nlinarith`/`field_simp` for the arithmetic.

Helper lemmas: `private` or prefix `pnReach_`.
-/

open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace GwPaper.Pm

private lemma pnReach_vec (N : ℕ) (hN : 1 ≤ N) (g T m D : ℝ) (hD : 0 < D)
    (hX : 0 < 0.24 * g * T * (1 - m)) :
    ∃ a : Fin (4 * N) → ℝ, ∑ j, a j ^ 2 = N * (rho2 (Tdata T) g D * (1 - m)) := by
  have hν : 0 < rho2 (Tdata T) g D * (1 - m) := by
    rw [pn_nu_eq]; positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ⟨fun _ => √((N * (rho2 (Tdata T) g D * (1 - m))) / ((4 * N : ℕ) : ℝ)),
    pn_spread_sum_sq (4 * N) (by omega) _ (by positivity)⟩

private lemma pnReach_mem (N : ℕ) (hN : 1 ≤ N) (g T m : ℝ) (hX : 0 < 0.24 * g * T * (1 - m)) :
    0.24 * g * T * (1 - m) * √(N : ℝ) / 140 ∈
      {D2 : ℝ | ∃ D : ℝ, 0 < D ∧ D ^ 2 = D2 ∧ detectableOnSum N 0.01 0.9 g T m D} := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hpos : 0 < 0.24 * g * T * (1 - m) * √(N : ℝ) / 140 := by positivity
  refine ⟨√(0.24 * g * T * (1 - m) * √(N : ℝ) / 140), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le, ?_⟩
  have hD := Real.sqrt_pos.2 hpos
  refine ⟨Set.Ici (chebThr (4 * N) 0.01), measurableSet_Ici, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := pnReach_vec N hN g T m _ hD hX
    exact (incoherent_detects_paper N hN g T m _ hD a ha (le_of_eq (Real.sq_sqrt hpos.le))).1
  · intro a ha
    exact (incoherent_detects_paper N hN g T m _ hD a ha (le_of_eq (Real.sq_sqrt hpos.le))).2

private lemma pnReach_upper (N : ℕ) (hN : 1 ≤ N) (g T m : ℝ) (hX : 0 < 0.24 * g * T * (1 - m))
    (D2 : ℝ) (h : D2 ∈ {D2 : ℝ | ∃ D : ℝ, 0 < D ∧ D ^ 2 = D2 ∧ detectableOnSum N 0.01 0.9 g T m D}) :
    D2 ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / 5.8 := by
  obtain ⟨D, hD, rfl, B, hB, hlev, hpow⟩ := h
  by_contra hcon
  replace hcon := not_le.1 hcon
  obtain ⟨a, ha⟩ := pnReach_vec N hN g T m D hD hX
  have h1 := hpow a ha
  have h2 := pn_sum_test_fails N hN g T m D hD a ha hcon.le B hB hlev
  exact absurd h1 (not_le.2 h2)

theorem pn_reachD2_bounds (N : ℕ) (hN : 1 ≤ N) (g T m : ℝ) (hX : 0 < 0.24 * g * T * (1 - m)) :
    0.24 * g * T * (1 - m) * √(N : ℝ) / 140 ≤ reachD2 N 0.01 0.9 g T m ∧
      reachD2 N 0.01 0.9 g T m ≤ 0.24 * g * T * (1 - m) * √(N : ℝ) / 5.8 := by
  have hmem := pnReach_mem N hN g T m hX
  have hup := pnReach_upper N hN g T m hX
  refine ⟨le_csSup ⟨_, fun D2 h => hup D2 h⟩ hmem, csSup_le ⟨_, hmem⟩ fun D2 h => hup D2 h⟩

theorem pn_reachD2_doubling (N : ℕ) (hN : 1 ≤ N) (g T m : ℝ) (hX : 0 < 0.24 * g * T * (1 - m)) :
    √2 * (5.8 / 140) ≤ reachD2 (2 * N) 0.01 0.9 g T m / reachD2 N 0.01 0.9 g T m ∧
      reachD2 (2 * N) 0.01 0.9 g T m / reachD2 N 0.01 0.9 g T m ≤ √2 * (140 / 5.8) := by
  obtain ⟨h1, h2⟩ := pn_reachD2_bounds N hN g T m hX
  obtain ⟨h3, h4⟩ := pn_reachD2_bounds (2 * N) (by omega) g T m hX
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hs2 : (√((2 * N : ℕ) : ℝ)) = √2 * √(N : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  rw [hs2] at h3 h4
  set X := 0.24 * g * T * (1 - m) with hXdef
  have hpos : 0 < reachD2 N 0.01 0.9 g T m := lt_of_lt_of_le (by positivity) h1
  constructor
  · rw [le_div_iff₀ hpos]
    have : √2 * (5.8 / 140) * reachD2 N 0.01 0.9 g T m ≤ √2 * (5.8 / 140) * (X * √(N : ℝ) / 5.8) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine this.trans (le_trans (le_of_eq ?_) h3)
    ring
  · rw [div_le_iff₀ hpos]
    have : √2 * (140 / 5.8) * (X * √(N : ℝ) / 140) ≤ √2 * (140 / 5.8) * reachD2 N 0.01 0.9 g T m :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h4.trans (le_trans (le_of_eq ?_) this)
    ring

end GwPaper.Pm
