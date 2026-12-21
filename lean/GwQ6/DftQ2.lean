-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ6.Dft
import GwQ2.Model

/-!
# Q6 (b): the compound-law hypotheses of Q2 from the DFT values

`sLo_of_dft` and `b_of_dft` derive Q2's hypotheses `hsLo` (all `n` cells) and `hb` (the `n - 1`
null cells `univ.erase u`) from inequalities on the certificate's inverse-DFT values, for rounded
cell values `W = K` with `K : ℝ → ℕ`, `K ≤ C`. The aliasing parameter `R` of `Dft.lean` is chosen
internally (`R = |S| C`), so no support hypothesis is needed.
-/

open MeasureTheory ProbabilityTheory Real Finset Complex
open scoped ENNReal

noncomputable section

namespace GwQ6

lemma alias_R {N C n : ℕ} (hn : 0 < n) : N * C < (N * C + 1) * n :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hn)

/-- Q2's `hsLo` from the DFT values: if `τ ≤ J h` and `s ≤ 1 - ∑_{k<J} Pt_k`, then
`s ≤ P₀(τ ≤ ∑_i h W(Y_i))` (all `N` cells). -/
theorem sLo_of_dft {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) {W : ℝ → ℝ} (hW : ∀ y, W y = K y)
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {h τ s : ℝ} (hh : 0 ≤ h) {J : ℕ} (hJn : J ≤ n) (hJ : τ ≤ (J : ℝ) * h)
    (hs : s ≤ 1 - ∑ k ∈ range J, (idftValue n ζ θ (cellGF ν K C) N k).re / θ ^ k) :
    s ≤ (GwQ2.nullLaw N ν).real {ω | τ ≤ ∑ i, h * W (ω i)} := by
  have hW' : W = fun y => (K y : ℝ) := funext hW
  subst hW'
  have h1 := le_tail_of_dft ν hK hC (univ : Finset (Fin N)) hn hζ _ (alias_R hn) hθ0 hθ1 hh hJn hJ
  rw [card_univ, Fintype.card_fin] at h1
  exact hs.trans h1

/-- Q2's `hb` from the DFT values: if `(J - 1) h < τ`, `h > 0` and `1 - ∑_{k<J} Pt_k + θ^n ≤ b`
(with the generating function raised to the power `N - 1`), then
`P₀(τ ≤ ∑_{j ≠ u} h W(Y_j)) ≤ b`. -/
theorem b_of_dft {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] {K : ℝ → ℕ}
    (hK : Measurable K) {C : ℕ} (hC : ∀ y, K y ≤ C) {W : ℝ → ℝ} (hW : ∀ y, W y = K y)
    {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {h τ b : ℝ} (hh : 0 < h) {J : ℕ} (hJn : J ≤ n) (hJ : ((J : ℝ) - 1) * h < τ)
    (hb : 1 - ∑ k ∈ range J, (idftValue n ζ θ (cellGF ν K C) (N - 1) k).re / θ ^ k + θ ^ n ≤ b)
    (u : Fin N) :
    (GwQ2.nullLaw N ν).real {ω | τ ≤ ∑ j ∈ univ.erase u, h * W (ω j)} ≤ b := by
  have hW' : W = fun y => (K y : ℝ) := funext hW
  subst hW'
  have h1 := tail_le_of_dft ν hK hC (univ.erase u) hn hζ _ (alias_R hn) hθ0 hθ1 hh hJn hJ
  rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h1
  exact h1.trans hb

end GwQ6
