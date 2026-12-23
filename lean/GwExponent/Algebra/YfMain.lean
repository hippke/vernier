-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YeDefs
import GwExponent.Algebra.YfFinal

/-!
# Part Yf: from the continuous k-fold extension estimate to sampled sums (interface, frozen by the Ye architect)

Source: `EXTENSION.md` sect. D (second paragraph: synthesis by `√B w(B(t - t_j))`) and
`THEOREM.md` sect. 2 (the same for `k = 2`). Part Yt (prefix `Yt`, designed in parallel)
does the case `k = 2` of the pair response; reuse its synthesis function and pairing lemma if its files exist.
Brief: the design notes. Used by Yg. Do NOT change the statement.

* `yf_transfer`: if the continuous estimate `∫_{[-L,L]³} |E_ε f|^{12/k} ≤ C (1 + log T')^a ‖f‖₂^{12/k}` holds for all kernels
  supported in `[-T', T']ᵏ` (`T' ≥ 2`), then in the regime `yeRegime L T B t` every complex k-tensor `A` satisfies
  `∫_{[-L,L]³} |∑_J A_J e^{2πi λ·∑ εᵢ p(t_{Jᵢ})}|^{12/k} ≤ C_f (C (1 + log T)^a + 1) B⁶ ‖A‖_F^{12/k}`.

Plan: Yt's band-limited Schwartz profile `ytW = 𝓕⁻ ytBumpS` (`YtDefs.lean`; `ŵ = 1` near `0`, supported in `(-1/2, 1/2)`)
and `φ_j(t) = ytPhi B (t j) t = √B w(B(t - t_j))`.
(i) Bessel: `‖∑_J A_J ∏ᵢ φ_{Jᵢ}(xᵢ)‖₂ ≤ ‖A‖_F` (Yt's `yt_bessel` for lattice times, tensor power by Tonelli as in
`YtKerL2`); restrict the synthesised kernel to `[-(T+1), T+1]ᵏ` (restriction does not increase the `L²` norm, and the
`L¹` norm of the discarded part is `O(‖A‖_F n^{k/2} B^{-N})` by the Schwartz tails of `w`). (ii) Pairing: `∫ φ_j(t) e^{2πi ε λ·p(t)} dt = B^{-1/2} e^{2πi ε λ·p(t_j)} (1 + r_j(λ))` with
`|r_j| ≤ C_w L T / B² + (tail)`; the linear phase is exact because `|λ·p'(t_j)| ≤ L(1+T)² ≤ B/8` lies where `ŵ = 1`.
(iii) Expand `∏ᵢ (1 + r)`: every term with at least one `r` is bounded pointwise by Cauchy-Schwarz,
`‖A‖_F n^{k/2} 2^k max|r|`, `n ≤ 3TB`; its `q`-th power integrated over the box is `≤ (2L)³ (3TB)⁶ (2^k C/T³)^q ‖A‖^q ≤ C B⁶ ‖A‖^q`
since `3q ≥ 36/5 > 6`. (iv) Main term: `B^{k/2} E_ε f_A` with `f_A` supported in `[-(T+1), T+1]ᵏ`; apply the hypothesis with
`T' = T + 1` (`log(T+1) ≤ 1 + log T`).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

/-- Continuous-to-sampled transfer for every order `k ≤ 5` and every sign pattern. -/
theorem yf_transfer (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (L : ℝ) (hL : 1 ≤ L) (a : ℕ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ C : ℝ, 0 ≤ C →
      (∀ T' : ℝ, 2 ≤ T' → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
        (∀ x, x ∉ yeCube k T' → f x = 0) →
        ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T') ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k)) →
      ∀ (n : ℕ) (t : Fin n → ℝ) (T B : ℝ), yeRegime L T B t → ∀ A : (Fin k → Fin n) → ℂ,
        ∫⁻ lam in yeBox L, ‖yeDisc ε t A lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (Cf * (C * (1 + Real.log T) ^ a + 1) * B ^ 6) *
            ENNReal.ofReal (yeFrob A) ^ ((6 : ℝ) / k) := by
  exact yf_transfer_pkg k hk1 hk5 ε L hL a

end GwExponent.Algebra
