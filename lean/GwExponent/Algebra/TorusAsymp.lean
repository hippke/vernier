-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusThm2
import GwExponent.Algebra.NuAsymp
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.SpineParams

/-!
# Thm F, asymptotic form (package `TorusAsymp`)

Source: DEBORDER.md Thm F "Asymptotic form": `a > 1/2`, chirp labels, window `[J_crit - 1, L/ψ]`, `N_gr ≤ exp(o(L log L))`
⇒ `s ≥ n^{2-o(1)}/(K L²)` (0/1 weights, `q_max = j_hi`). Here, as in `nu_lower_asymp` / `spine_lower_asymp`: window top
`j_hi ≤ δ0(ε) L`, `N_gr ≤ n^B`, and the conclusion `n^{2-ε} < K (size C + (Q+1)² size C1)` for any weights with
`j_hi ω_i ≤ Q` (0/1 weights: `Q = j_hi ≤ δ0 L`, so `(Q+1)² ≤ (L+1)²`: the notes' `K L²`). `n = m³`, `L = log n`.

Statement `torus_lower_asymp`: for `a > 1/2`, `B ≥ 0`, `c > 0`, `ε > 0` there are `δ0 > 0` and `N0` such that for `m ≥ N0`,
every circuit `C` computing a multilinear `p` with `σ > 0`, `(c, K)`-spread and tails (L), (U) on `[J_crit - 1, j_hi]`,
every template `C1`, weights `ω`, `δ > 0`, `Q ≥ j_hi ω_i` with (T) and (G) (`∑_q N_q ≤ n^B`):
`n^{2-ε} < K (size C + (Q+1)² size C1)`. No dependence on `δ`.

Proof plan. `obtain ⟨δ1, hδ1, N1, h1⟩ := nu_lower_asymp ha hB hc hε` and
`obtain ⟨δ2, hδ2, N2, h2⟩ := spine_params ha hB hc hε`; `δ0 := min δ1 δ2`, `N0 := max N1 N2`. For `m ≥ N0` and a window
with `j_hi ≤ δ0 L`: `h2` gives `1 ≤ m` (so `L = log m³ ≥ 0`, `Real.log_nonneg`, hence `j_hi ≤ δ1 L` and `≤ δ2 L` by
`min_le_left/right`, `mul_le_mul_of_nonneg_right`) and `24 ≤ J_crit - 1` (so every window `j ≥ 1`).
Apply `h1 m _ C' K jhi` with `C' = catCirc (grGates C1 ω Q) C` as in the design proof `TorusAsymp_proof.lean` (compiled against the frozen statements)
(`TorusF_proof.lean`): rewrite `cubeFn C'`, `toPoly C'`,
the decomposition from `torus_thm2` and `torus_allDecomp_mono` with `‖P_j(C')‖ ≤ √(j!) σ` (`nu_tNorm_walshT_le`) and
`∑ N_q ≤ n^B`; the size by `torus_size_rep` (cast).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem torus_lower_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m →
      ∀ (C C1 : Circuit (CIdx m)) (ω : CIdx m → ℕ) (δ K : ℝ) (Q jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ0 * Real.log ((m : ℝ) ^ 3) → 0 < K → 0 < δ →
      (∀ i, jhi * ω i ≤ Q) →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∀ w, polTensor C j w = scaleT ω δ (polTensor C1 j) w) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∃ Nq : ℕ → ℝ, (∀ q, 0 ≤ Nq q) ∧
        ∑ q ∈ range (Q + 1), Nq q ≤ ((m : ℝ) ^ 3) ^ B ∧
        ∀ q ∈ range (Q + 1), AllDecomp (grCirc C1 ω Q q) j (dSp j) (wtComp ω q (polTensor C1 j))
          (Nq q * tNorm (wtComp ω q (polTensor C1 j)))) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) := by
  obtain ⟨δ1, hδ1, N1, h1⟩ := nu_lower_asymp ha hB hc hε
  obtain ⟨δ2, hδ2, N2, h2⟩ := spine_params ha hB hc hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, max N1 N2, ?_⟩
  intro m hm C C1 ω δ K Q jhi hwin hjhi hK hδ hQ hC hσ hsp hL hU hT hG
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := by
    have := (h2 m (le_of_max_le_right hm) jhi hwin (le_trans hjhi (mul_le_mul_of_nonneg_right (min_le_right _ _) (by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ h0))))).1
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ this)
  have hj2 := h2 m (le_of_max_le_right hm) jhi hwin
    (le_trans hjhi (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0))
  obtain ⟨_, _, h24, _⟩ := hj2
  set C' := catCirc (grGates C1 ω Q) C with hC'
  have hsz : ((C.size + (Q + 1) ^ 2 * C1.size : ℕ) : ℝ) = (C'.size : ℝ) := by
    rw [hC', torus_size_rep]
  have hcube : cubeFn C' = cubeFn C := torus_cubeFn_cat _ _
  rw [hsz]
  refine h1 m (le_of_max_le_left hm) C' K jhi hwin
    (le_trans hjhi (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0)) hK
    (by rw [hC', torus_toPoly_cat]; exact hC) (by rw [hcube]; exact hσ) (by rw [hcube]; exact hsp)
    (by rw [hcube]; exact hL) (by rw [hcube]; exact hU) ?_
  intro j hj
  obtain ⟨Nq, hNq, hsum, hGj⟩ := hG j hj
  have hjle : j ≤ jhi := (Finset.mem_Icc.mp hj).2
  have h1' := torus_thm2 C1 C ω hδ (fun i => le_trans (Nat.mul_le_mul_right _ hjle) (hQ i)) (hT j hj) Nq hNq hGj
  refine torus_allDecomp_mono _ ?_ h1'
  rw [hcube]
  have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hnorm : tNorm (polTensor C' j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [hC', torus_polTensor_cat, nu_polTensor_eq_walshT hC]; exact nu_tNorm_walshT_le _ hj1
  rw [mul_assoc]
  exact mul_le_mul hsum hnorm (nu_tNorm_nonneg _) (by positivity)

end GwExponent.Algebra
