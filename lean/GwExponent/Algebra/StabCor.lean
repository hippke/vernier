-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabThm31
import GwExponent.Algebra.StabPert
import GwExponent.Algebra.NuCirc
import GwExponent.Algebra.NuFeas
import GwExponent.Algebra.SpineTau

/-!
# Size bound for stable (TF) circuits, finite form (package `StabCor`, STABLE Cor 3.2)

Generic labels (`∑ μ² ≤ h²`, frame bound `C0 h^{2ℓ}` for `ℓ ≥ 8`), H1, `σ_0 > 0`, `(c, K)`-spread, window `[j_lo, j_hi]` with `24 ≤ j_lo`,
tails (L), (U), and on the window: `TFC C (k0 j)` with `k0 j · 3^{d_j} ≤ j`.
* `stab_tf_size_bound`: if `‖P_j(v Q_v)‖ ≤ T √(j!) σ_0` for every gate `v` of formal degree `> k0 j` (STABLE's `Stab'_j ≤ T`), then
  `1 < 4 K s C0 ∑_j |shapes_j| d_j / tauJ c W (2N'') h j d_j` with `N'' = (s + 1) √(j_hi!) T`.
* `stab_tf_size_bound_stabC`: the same from `Stab_j ≤ T` (the homogenised constant), with `N'' = (s+1) √(j_hi!) (j_hi + 1) T`.

Proof plan. For `j` in the window: `dSp_spec` (`1 ≤ d_j`, `8·3^{d_j} ≤ j`); `stab_tf_chain_norm_T` with `T' = T √(j!) σ_0` gives
`∑_c ‖T_c‖ ≤ s √(j!) T √(j!) σ_0 ≤ N'' √(j!) σ_0` (`√(j!) ≤ √(j_hi!)`: `Nat.factorial_le`, `Real.sqrt_le_sqrt`; `s ≤ s + 1`);
`nu_feas_own` (`2·3^d ≤ j`) and `nu_ownDecomp_mono` give `OwnDecomp C j d_j P_j (N'' √(j!) σ_0)`; `nu_circ_size_bound` (NuCirc) with
`N = N'' > 0`. `_stabC`: `stab_plainE_le` and `stab_bound_stabC`-style rewriting: `‖P_j(vQ_v)‖ ≤ (j+1) stabNum = (j+1) Stab_j √(j!) σ_0
≤ (j_hi + 1) T √(j!) σ_0`, then the first theorem with `(j_hi + 1) T`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem stab_tf_size_bound (μ : Θ → ι → ℝ) {h C0 c K T : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (k0 : ℕ → ℕ) (hTF : ∀ j ∈ Icc jlo jhi, TFC C (k0 j) ∧ k0 j * 3 ^ dSp j ≤ j)
    (hStab : ∀ j ∈ Icc jlo jhi, ∀ v ∈ Vset C (k0 j),
      tNorm (plainE C j v) ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T)) h j (dSp j) := by
  have hs0 : (0 : ℝ) ≤ (C.size : ℝ) := Nat.cast_nonneg _
  have hfhi : (0 : ℝ) < Real.sqrt (jhi.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos jhi))
  have hNpos : 0 < ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T :=
    mul_pos (mul_pos (by linarith) hfhi) hT
  refine nu_circ_size_bound μ hh hμ hC0 hF hc hK hNpos C hC hσ hsp hlo hlh hL hU ?_
  intro j hj
  obtain ⟨hTFj, hk0⟩ := hTF j hj
  obtain ⟨hd, hj8⟩ := dSp_spec (le_trans hlo (Finset.mem_Icc.1 hj).1)
  have hj2 : 2 * 3 ^ dSp j ≤ j := by omega
  have hT0 : 0 ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) :=
    mul_nonneg (mul_nonneg hT.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  -- chain norms, with the stability hypothesis as the uniform bound on `V_j`
  have hch := stab_tf_chain_norm_T C hTFj hd hj2 hk0 hT0 (hStab j hj)
  have hA : Real.sqrt (j.factorial : ℝ) ≤ Real.sqrt (jhi.factorial : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (Finset.mem_Icc.1 hj).2)
  have hsj : (C.size : ℝ) * Real.sqrt (j.factorial : ℝ) ≤ ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) :=
    calc (C.size : ℝ) * Real.sqrt (j.factorial : ℝ)
        ≤ (C.size : ℝ) * Real.sqrt (jhi.factorial : ℝ) := mul_le_mul_of_nonneg_left hA hs0
      _ ≤ ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hcost : ∑ c ∈ chains j (dSp j), tNorm (chainTerm C c) ≤
      ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T * Real.sqrt (j.factorial : ℝ) *
        Real.sqrt (nullVar (cubeFn C)) :=
    calc ∑ c ∈ chains j (dSp j), tNorm (chainTerm C c)
        ≤ (C.size : ℝ) * Real.sqrt (j.factorial : ℝ) *
            (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := hch
      _ ≤ ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) *
            (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
          mul_le_mul_of_nonneg_right hsj hT0
      _ = ((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * T * Real.sqrt (j.factorial : ℝ) *
            Real.sqrt (nullVar (cubeFn C)) := by ring
  exact nu_ownDecomp_mono C hcost (nu_feas_own C hC hd hj2)

/-- The stability constant times `√(j!) σ_0` is the sup-norm `stabNum` (the algebra behind `stab_bound_stabC`). -/
private theorem stabC_mul_eq_stabNum (C : Circuit ι) (j : ℕ) (hσ : 0 < nullVar (cubeFn C)) :
    stabC C j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) = stabNum C j := by
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hs : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  have hf' := hf.ne'
  have hs' := hs.ne'
  unfold stabC
  field_simp

theorem stab_tf_size_bound_stabC (μ : Θ → ι → ℝ) {h C0 c K T : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hT : 0 < T) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (k0 : ℕ → ℕ) (hTF : ∀ j ∈ Icc jlo jhi, TFC C (k0 j) ∧ k0 j * 3 ^ dSp j ≤ j)
    (hStab : ∀ j ∈ Icc jlo jhi, stabC C j ≤ T) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1)
          (2 * (((C.size : ℝ) + 1) * Real.sqrt (jhi.factorial : ℝ) * (((jhi : ℝ) + 1) * T))) h j (dSp j) := by
  have hT' : 0 < ((jhi : ℝ) + 1) * T := mul_pos (by positivity) hT
  refine stab_tf_size_bound μ hh hμ hC0 hF hc hK hT' C hC hσ hsp hlo hlh hL hU k0 hTF ?_
  intro j hj v hv
  simp only [Vset, Finset.mem_filter, Finset.mem_range] at hv
  have hvlt : v < C.size := hv.1
  have hjhi : (j : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hj).2
  have hf : (0 : ℝ) ≤ Real.sqrt (j.factorial : ℝ) := Real.sqrt_nonneg _
  have hs : (0 : ℝ) ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  have hX : stabNum C j ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
    rw [← stabC_mul_eq_stabNum C j hσ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hStab j hj) hf) hs
  have hX0 : 0 ≤ T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) :=
    mul_nonneg (mul_nonneg hT.le hf) hs
  have hj1 : (j : ℝ) + 1 ≤ (jhi : ℝ) + 1 := by linarith
  calc tNorm (plainE C j v) ≤ ((j : ℝ) + 1) * stabNum C j := stab_plainE_le C j hvlt
    _ ≤ ((j : ℝ) + 1) * (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ ((jhi : ℝ) + 1) * (T * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) :=
        mul_le_mul_of_nonneg_right hj1 hX0
    _ = ((((jhi : ℝ) + 1) * T)) * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by ring

end GwExponent.Algebra
