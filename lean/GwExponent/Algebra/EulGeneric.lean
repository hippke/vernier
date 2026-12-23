-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulTerm
import GwExponent.Algebra.EulAssemble
import GwExponent.Algebra.EulLower
import GwExponent.Algebra.NuFeas

/-!
# Generic split bound: sums of products with well-conditioned first factors (package `EulGeneric`)

Source: CONJS.md Thm 1' (ii)-(v) and Prop 2, abstracted: `P = ∑_{b ∈ B} P_j(f_b g_b)` with `f_b` homogeneous of degree
`k_b ≤ j`, `g_b` homogeneous of degree `j - k_b`, and level decompositions of `Pol f_b` (cost `N_b`, resp. `ρ_b ‖Pol f_b‖`).
Both Thm 1' (B = Euler gates) and Prop 2 (B = a cut) are instances (package `EulThm1`).

Statements.
* `eul_generic`: `OwnDecomp C j d P (∑_b binom(j,k_b) N_b ‖Pol g_b‖)` (CONJS's first inequality).
* `eul_generic_rho`: with `N_b = ρ_b ‖Pol f_b‖`, `ρ_b ≥ 0`: `OwnDecomp C j d P (∑_b √binom(j,k_b) ρ_b ‖P_j(f_b g_b)‖)`.

Proof plan.
* `eul_generic`: `eul_assemble` over `B`; for `b ∈ B` put `hkl := Nat.add_sub_cancel' (hk b hb)`; rewrite
  `P_j(f_b g_b) = binom · Sym(Pol f_b ⊗ Pol g_b)` (`eul_polMap_split hkl`), then `eul_term_decomp` with `M = binom ≥ 0`,
  `F = polK k_b f_b`, `v = polK (j - k_b) g_b` and `hL b hb hkl`.
* `eul_generic_rho`: `eul_generic` with `N_b = ρ_b ‖Pol f_b‖`, then `nu_ownDecomp_mono` (NuFeas) and termwise
  `binom · ρ ‖Pol f‖ ‖Pol g‖ ≤ √binom · ρ · ‖P_j(fg)‖` (`eul_lower`, `mul_le_mul_of_nonneg_left` with `ρ ≥ 0`, `ring_nf`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eul_generic (C : Circuit ι) {j d : ℕ} {α : Type*} (B : Finset α) (f g : α → MvPolynomial ι ℝ) (k : α → ℕ)
    (N : α → ℝ) (hk : ∀ b ∈ B, k b ≤ j) (hf : ∀ b ∈ B, (f b).IsHomogeneous (k b))
    (hg : ∀ b ∈ B, (g b).IsHomogeneous (j - k b))
    (hL : ∀ b ∈ B, ∀ hkl : k b + (j - k b) = j, LevelDecomp C hkl d (polK (k b) (f b)) (N b)) :
    OwnDecomp C j d (fun w => ∑ b ∈ B, polMap j (f b * g b) univ w)
      (∑ b ∈ B, (j.choose (k b) : ℝ) * N b * tNorm (polK (j - k b) (g b))) := by
  refine eul_assemble C B (fun b w => polMap j (f b * g b) univ w) _ fun b hb => ?_
  have hkl : k b + (j - k b) = j := Nat.add_sub_cancel' (hk b hb)
  have hc : (0 : ℝ) ≤ (j.choose (k b) : ℝ) := Nat.cast_nonneg _
  rw [eul_polMap_split hkl (hf b hb) (hg b hb)]
  exact eul_term_decomp C hkl (hL b hb hkl) (polK (j - k b) (g b)) hc

theorem eul_generic_rho (C : Circuit ι) {j d : ℕ} {α : Type*} (B : Finset α) (f g : α → MvPolynomial ι ℝ)
    (k : α → ℕ) (ρ : α → ℝ) (hk : ∀ b ∈ B, k b ≤ j) (hf : ∀ b ∈ B, (f b).IsHomogeneous (k b))
    (hg : ∀ b ∈ B, (g b).IsHomogeneous (j - k b)) (hρ : ∀ b ∈ B, 0 ≤ ρ b)
    (hL : ∀ b ∈ B, ∀ hkl : k b + (j - k b) = j,
      LevelDecomp C hkl d (polK (k b) (f b)) (ρ b * tNorm (polK (k b) (f b)))) :
    OwnDecomp C j d (fun w => ∑ b ∈ B, polMap j (f b * g b) univ w)
      (∑ b ∈ B, Real.sqrt (j.choose (k b) : ℝ) * ρ b * tNorm (polMap j (f b * g b) univ)) := by
  refine nu_ownDecomp_mono C ?_ (eul_generic C B f g k (fun b => ρ b * tNorm (polK (k b) (f b))) hk hf hg hL)
  refine Finset.sum_le_sum fun b hb => ?_
  have hkl : k b + (j - k b) = j := Nat.add_sub_cancel' (hk b hb)
  have h := eul_lower hkl (hf b hb) (hg b hb)
  calc (j.choose (k b) : ℝ) * (ρ b * tNorm (polK (k b) (f b))) * tNorm (polK (j - k b) (g b))
      = ρ b * ((j.choose (k b) : ℝ) * tNorm (polK (k b) (f b)) * tNorm (polK (j - k b) (g b))) := by ring
    _ ≤ ρ b * (Real.sqrt (j.choose (k b) : ℝ) * tNorm (polMap j (f b * g b) univ)) :=
        mul_le_mul_of_nonneg_left h (hρ b hb)
    _ = Real.sqrt (j.choose (k b) : ℝ) * ρ b * tNorm (polMap j (f b * g b) univ) := by ring

end GwExponent.Algebra
