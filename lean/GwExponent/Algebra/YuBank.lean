-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YuOrth

/-!
# Part Yu: the matched-filter bank and the exhaustive search for the GW family (definitions, no sorry here)

Source: THEOREM.md sect. 8: "one rank-two power test per template", one gate per grid point, empty activation,
alarm iff some gate passes.

* `yuGate U hU hn t lam b hb`: the gate with matrix `yuPairMat (U e) (U (i e))`, `e = yuTemplate t lam`, threshold `b`.
  Its score is `(⟪Ue,x⟫² + ⟪U(ie),x⟫²)/√2 - √2`: the normalised matched-filter power of template `lam`.
  PSD by `yuPairMat_psd`, Frobenius norm one by `yuPairMat_frob` and `yu_template_orth` (package `YuOrth`).
* `yuBank ... T b hb k`: the gate of the grid point `yuPoint lo hi T k`.
* `yuSearch U hU hn t lo hi T α`: `yuOneShot` of the bank with threshold `yuThr α (yuKbox lo hi * T^6)`.

This file contains definitions only. They depend on the package `YuOrth` for the proof field `frob` of `Gate`
(proof irrelevance: the data `A`, `b` of every gate are explicit and do not depend on that proof).
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

open GwExponent

variable {n d : ℕ}

/-- The matched-filter gate of parameter `lam` with threshold `b`. -/
noncomputable def yuGate (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) (lam : ℝ × ℝ × ℝ) (b : ℝ) (hb : 0 ≤ b) : Gate d where
  A := yuPairMat (U (yuTemplate t lam)) (U (fun j => Complex.I * yuTemplate t lam j))
  b := b
  psd := yuPairMat_psd _ _
  frob := yuPairMat_frob _ _ (yu_template_orth U hU hn t lam).1 (yu_template_orth U hU hn t lam).2.1
    (yu_template_orth U hU hn t lam).2.2
  b_nonneg := hb

/-- The bank: one matched-filter gate per grid point. -/
noncomputable def yuBank (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) (lo hi : ℝ × ℝ × ℝ) (T b : ℝ) (hb : 0 ≤ b) (k : yuIdx lo hi T) :
    Gate d :=
  yuGate U hU hn t (yuPoint lo hi T k) b hb

/-- The exhaustive matched-filter search at level `α`. -/
noncomputable def yuSearch (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (hn : 0 < n) (t : Fin n → ℝ) (lo hi : ℝ × ℝ × ℝ) (T α : ℝ) : Search d (yuIdx lo hi T) :=
  yuOneShot (yuBank U hU hn t lo hi T (yuThr α (yuKbox lo hi * T ^ 6)) (yuThr_nonneg _ _))

end GwExponent.Algebra
