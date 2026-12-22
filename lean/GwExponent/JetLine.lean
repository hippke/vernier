-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Derivatives along a line

The `l`-th derivative at `0` of `ε ↦ f (x + ε • s)` is the `l`-th Fréchet derivative
of `f` at `x` applied to `(s, …, s)`, for `f` that is `Cⁿ` near `x` and `l ≤ n`.
(Induction on `l`; Mathlib: `iteratedDeriv_succ`, `iteratedFDeriv_succ_apply_left`,
`ContDiffAt.eventually`, `fderiv_comp`. Possibly useful: `iteratedFDeriv_comp_add_right`,
`ContinuousLinearMap.iteratedFDeriv_comp_right`, `iteratedDerivWithin`.)
Also the coordinatewise statement for maps into `Fin m → ℝ`.
-/

namespace GwExponent

variable {d : ℕ}

/-- The translation `z ↦ x + z` is smooth at every point. -/
private lemma contDiffAt_add_left {x z : Sp d} {n : ℕ} :
    ContDiffAt ℝ n (fun z : Sp d => x + z) z :=
  contDiffAt_const.add contDiffAt_id

theorem iteratedDeriv_line {f : Sp d → ℝ} {x s : Sp d} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    {l : ℕ} (hl : l ≤ n) :
    iteratedDeriv l (fun ε : ℝ => f (x + ε • s)) 0 = iteratedFDeriv ℝ l f x (fun _ => s) := by
  -- an open neighbourhood `t` of `x` on which `f` is `Cⁿ`
  have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ n f y := hf.eventually (by simp)
  obtain ⟨t, hts, ht, hxt⟩ := eventually_nhds_iff.1 hev
  -- the translated function `G z = f (x + z)` is `Cⁿ` on the open set `W = (x + ·)⁻¹' t ∋ 0`
  set G : Sp d → ℝ := fun z => f (x + z) with hGdef
  set W : Set (Sp d) := (fun z : Sp d => x + z) ⁻¹' t with hWdef
  have hW_open : IsOpen W := ht.preimage (continuous_const.add continuous_id)
  have hG : ContDiffOn ℝ n G W := fun z hz =>
    (hts _ hz).comp z contDiffAt_add_left |>.contDiffWithinAt
  have hzW : (0 : Sp d) ∈ W := by simpa [hWdef] using hxt
  -- the linear map `ε ↦ ε • s` and the preimage of `W` under it
  set L : ℝ →L[ℝ] Sp d := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) s with hLdef
  have hL : ∀ ε : ℝ, L ε = ε • s := fun ε => by simp [hLdef]
  have hV_open : IsOpen (L ⁻¹' W) := hW_open.preimage L.continuous
  have hV0 : (0 : ℝ) ∈ L ⁻¹' W := by simpa [hL] using hzW
  have hcomp : (fun ε : ℝ => f (x + ε • s)) = G ∘ L := by
    funext ε; simp [hGdef, hL]
  -- chain rule for the linear reparametrisation, at the points `0` (for `L`) and `L 0 = 0`
  have hL0 : L 0 = 0 := by simp
  have h1 : iteratedFDeriv ℝ l (G ∘ L) 0 = (iteratedFDeriv ℝ l G 0).compContinuousLinearMap
      fun _ => L := by
    have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := G ∘ L) l hV_open hV0
    have e2 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := G) l hW_open hzW
    have key := L.iteratedFDerivWithin_comp_right (x := 0) hG hW_open.uniqueDiffOn
      hV_open.uniqueDiffOn (by simpa [hL0] using hzW) (i := l) (by exact_mod_cast hl)
    rw [hL0] at key
    rw [← e1, key, e2]
  -- evaluate the composition on the vector `1 : Fin l → ℝ` and identify `G` with `f` at `x`
  have e3 : iteratedFDeriv ℝ l G 0 = iteratedFDeriv ℝ l f x := by
    rw [hGdef, iteratedFDeriv_comp_add_left]
    simp
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv, h1, e3]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]

theorem iteratedDeriv_pi {m n : ℕ} {φ : ℝ → Fin m → ℝ} (hφ : ContDiffAt ℝ n φ 0) {l : ℕ}
    (hl : l ≤ n) (j : Fin m) :
    iteratedDeriv l φ 0 j = iteratedDeriv l (fun ε => φ ε j) 0 := by
  -- the coordinate projection `P` is linear, so it commutes with the iterated derivative
  set P : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j with hPdef
  have hcomp : (fun ε => φ ε j) = P ∘ φ := by
    funext ε; simp [hPdef]
  have h1 := P.iteratedFDeriv_comp_left hφ (i := l) (by exact_mod_cast hl)
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, h1]
  simp [hPdef]

end GwExponent
