-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeCore
import GwExponent.Algebra.TreeGate
import GwExponent.Algebra.SpinePolEval
import GwExponent.Algebra.Walsh

/-!
# All degrees at once (package `TreeDeg`, TREE Thm B, degree step)

Under H1 (`IsML (toPoly C)`) and (S) for the circuit's gate spans: one label set `E` (mass as in `tree_core`, `s` the
circuit size) such that off `E`, `|f_j(μ_θ)| ≤ ε σ` for every `8 ≤ j ≤ jhi` (`f = cubeFn C`, `σ² = nullVar f`).

Proof plan. `obtain ⟨D1, D2, hS⟩ := hTS`; `tree_core` with `G = gateTen C`; for `θ ∉ E` and `j`: `x = polTensor C j`
(`polTensor_inSpan`, `j ≥ 8 ≥ 2`), `tEval_polTensor` (`= j! f_j(μ)`), `tNormSq_polTensor` (`= j! ‖f_j‖²`),
`degNormSq_le_nullVar` (Walsh, `j ≥ 1`); so `j! |f_j| ≤ ε √(j!) √(j!) σ`, divide by `j! > 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem tree_degree (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {Ns H eps : ℝ} {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi) (hNs : 1 ≤ Ns) (hH1 : 1 ≤ H)
    (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ)) (he0 : 0 < eps) (he1 : eps ≤ 1)
    (C : Circuit ι) (hC : IsML (toPoly C)) (hTS : TreeS C b jhi Ns) :
    ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ *
        ((7 * jhi + kLeaf b) * C.size * Ns ^ 2 * C0 / treeTau b jhi Ns H eps) ∧
      ∀ θ ∉ E, ∀ j ∈ Icc 8 jhi,
        |degPart (cubeFn C) j (μ θ)| ≤ eps * Real.sqrt (nullVar (cubeFn C)) := by
  obtain ⟨D1, D2, hS⟩ := hTS
  obtain ⟨E, hE, hθ⟩ := tree_core μ hh hμ hC0 hF hb hj hNs hH1 hH he0 he1 (gateTen C) hS
  refine ⟨E, hE, fun θ hθE j hjI => ?_⟩
  have hjI' := Finset.mem_Icc.1 hjI
  have key := hθ θ hθE j hjI (polTensor C j) (polTensor_inSpan C (by omega))
  rw [tEval_polTensor hC j (μ θ), tNormSq_polTensor hC j] at key
  have hD : degNormSq (cubeFn C) j ≤ nullVar (cubeFn C) := degNormSq_le_nullVar _ (by omega)
  have hF0 : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hFpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hsq : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt hF0
  have hsqrtD : Real.sqrt ((j.factorial : ℝ) * degNormSq (cubeFn C) j) ≤
      Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [Real.sqrt_mul hF0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _)
  have hbound : |(j.factorial : ℝ) * degPart (cubeFn C) j (μ θ)| ≤
      (j.factorial : ℝ) * (eps * Real.sqrt (nullVar (cubeFn C))) := by
    refine key.trans ?_
    calc eps * Real.sqrt (j.factorial : ℝ) * Real.sqrt ((j.factorial : ℝ) * degNormSq (cubeFn C) j)
        ≤ eps * Real.sqrt (j.factorial : ℝ) *
            (Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
          mul_le_mul_of_nonneg_left hsqrtD (mul_nonneg he0.le (Real.sqrt_nonneg _))
      _ = eps * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ)) *
            Real.sqrt (nullVar (cubeFn C)) := by ring
      _ = (j.factorial : ℝ) * (eps * Real.sqrt (nullVar (cubeFn C))) := by rw [hsq]; ring
  rw [abs_mul, abs_of_pos hFpos] at hbound
  exact le_of_mul_le_mul_left hbound hFpos

end GwExponent.Algebra
