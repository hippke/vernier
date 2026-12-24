-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfDefs
import GwPaper.TcMain
import GwReach.Design

/-!
# Tf package `TfInstPad` (instance: `hbank` from the padded bank region)

Statement: if a stage bank contains every lattice point `O + A (bccHom j + s u)` of the box enlarged by the support
`toSupp` of the rows of `A` (the executor's R2 pad `√(5/4 Σ_e A_de²)` is larger, `TcPad.tc_toSupp_le_sqrt`), it contains
the rule template of every source of the box.

Proof plan (~30 lines): `intro θ hθ u n`; `unfold ruleT`; apply `hfull u n _`; the coordinate bounds are
`GwPaper.tc_pad_contains A hA O hF hsub (s u) θ lo hi (fun d => toSupp fun e => A d e) hθ (fun d => le_rfl)` (file
`GwPaper/TcPad.lean`, a Tc helper made for this use; its point is `ruleT` by `rfl`). If unavailable: `θ - ruleT = A δ`
with `δ ∈ F ⊆ truncOct` (`tc_ruleT_eq` or by hand, see `TfRouteChain`), and `|(A δ) d| ≤ toSupp (A d ·)` is
`tc_truncOct_support (fun e => A d e) δ`; `abs_le`, linarith.
-/

open MeasureTheory PruneTree Matrix

namespace GwPaper.Ct

theorem tf_hbank_pad {U N : Type*} (P : RSearch (U × N) (Fin 3 → ℝ)) (k : ℕ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (hsub : F ⊆ truncOct) (s : U → Fin 3 → ℝ) (lo hi : Fin 3 → ℝ)
    (hfull : ∀ u n (j : Fin 3 → ℤ), (∀ d, (O + A *ᵥ (bccHom j + s u)) d ∈
        Set.Icc (lo d - toSupp (fun e => A d e)) (hi d + toSupp (fun e => A d e))) →
      O + A *ᵥ (bccHom j + s u) ∈ P.bank k (u, n)) :
    ∀ θ : Fin 3 → ℝ, (∀ d, θ d ∈ Set.Icc (lo d) (hi d)) → ∀ u n, ruleT A O hF (s u) θ ∈ P.bank k (u, n) := by
  intro θ hθ u n
  unfold ruleT
  apply hfull u n
  exact tc_pad_contains A hA O hF hsub (s u) θ lo hi (fun d => toSupp fun e => A d e) hθ (fun d => le_rfl)

end GwPaper.Ct
