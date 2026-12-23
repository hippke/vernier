-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CutDecomp
import GwExponent.Algebra.CutColTensor
import GwExponent.Algebra.CutColAvg

/-!
# FACTORS Thm 1.2 (generic): the degree bound for any mean family with a geometric frame (package `ProdDegGen`)

For any mean family `μ` with `FrameBound μ k (C0 H^k / Dn)` for all `k ≥ 8` (e.g. a window: `zeroOut A chirp`,
FACTORS Lemma 1.1), every `j ≥ 24` and every cube function `f` whose colour-coded degree-`j` tensors have cut
decompositions with rank `R` and `∑ ‖T_k‖ ≤ N σ_f` (the hypothesis of `degree_bound_chirp`, CutMain):
  `E_θ |F_j(μ_θ)| ≤ e^j · C0 √(2^j) √(R H^j / j!) / Dn · N σ_f`.
With `H = h_A²`, `Dn = N_A`: `√(H^j/j!)/Dn = √(λ_j(A)/N_A)`, FACTORS Thm 1.2 (`C_1^j` = `e^j √(2^j) C0` here,
`R = 2^{c_H j}(s + 1)` from the circuit, supplied by the `Circ` part).
Source: FACTORS.md Thm 1.2 (= DEGREE Thm 3.3 on a window). Same assembly as `degree_bound_chirp` (CutMain).

Proof plan.
1. `colour_bound_exp` with `B = c · (N σ)`, `c = C0 √(2^j) √(R H^j / j!) / Dn` (`1 ≤ j`).
2. For each `χ`: `tEval_colTensor` turns `colPart f χ (μ θ)` into `tEval (colTensor f χ) (μ θ)`, so the
   `χ`-term is `resp μ (colTensor f χ)` (unfold `resp`). `resp_le_of_decomp` (with `setML_colTensor`,
   `Fintype.card (Fin j) = j`: `Fintype.card_fin`, `24 ≤ j`), then the norm hypothesis
   (`mul_le_mul_of_nonneg_left`, `c ≥ 0` by `positivity`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

theorem degree_bound_gen (μ : Θ → ι → ℝ) {C0 H Dn : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < Dn)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / Dn)) (f : (ι → Bool) → ℝ) {j : ℕ} (hj : 24 ≤ j)
    {R : ℕ} {N : ℝ}
    (hdec : ∀ χ : ι → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → ι) → ℝ) (A : Fin K → Finset (Fin j)),
        IsCutDecomp R (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    eθ (fun θ => |degPart f j (μ θ)|) ≤
      Real.exp j * (C0 * Real.sqrt (2 ^ j) * Real.sqrt (R * H ^ j / (j.factorial : ℝ)) / Dn) *
        (N * Real.sqrt (nullVar f)) := by
  -- Nonnegativity of the common prefactor `c = C0 √(2^j) √(R H^j / j!) / Dn`.
  have hc0 : 0 ≤ C0 * Real.sqrt (2 ^ j) * Real.sqrt (R * H ^ j / (j.factorial : ℝ)) / Dn :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hD.le
  -- Per-colour bound: `E_θ |colPart f χ (μ θ)| ≤ c · (N σ)`.
  have hB : ∀ χ : ι → Fin j,
      eθ (fun θ => |colPart f χ (μ θ)|) ≤
        C0 * Real.sqrt (2 ^ j) * Real.sqrt (R * H ^ j / (j.factorial : ℝ)) / Dn *
          (N * Real.sqrt (nullVar f)) := by
    intro χ
    obtain ⟨K, Ts, A, hdec', hnorm⟩ := hdec χ
    have hcard : Fintype.card (Fin j) = j := Fintype.card_fin j
    -- The colour part is the response of its coefficient tensor.
    have hres : eθ (fun θ => |colPart f χ (μ θ)|) = resp μ (colTensor f χ) := by
      simp only [resp, tEval_colTensor]
    have hκ : 24 ≤ Fintype.card (Fin j) := by rw [hcard]; exact hj
    have hrd := resp_le_of_decomp μ hC0 hH hD (fun k hk => hfr k hk) χ hκ (colTensor f χ)
      (setML_colTensor f χ) Ts A hdec'
    rw [hcard] at hrd
    rw [hres]
    exact hrd.trans (mul_le_mul_of_nonneg_left hnorm hc0)
  have hj1 : 1 ≤ j := by omega
  have key := colour_bound_exp μ f hj1 hB
  exact key.trans (le_of_eq (mul_assoc _ _ _).symm)

end GwExponent.Algebra
