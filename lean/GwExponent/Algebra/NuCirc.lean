-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuThm
import GwExponent.Algebra.NuAllDecomp
import GwExponent.Algebra.NuOwnFrame
import GwExponent.Algebra.NuFeas

/-!
# NORMN Thm 1 (finite form): MLS Thm 4.3 with (N) replaced by (N_opt) (package `NuCirc`)

Source: NORMN.md Thm 1 (one chain per shape, `ν_C(P_j) ≤ N'' √(j!) σ_0`), Prop 2 (a) (all chains allowed), and
Thm 7's circuit clause ("If `p` is computed by a circuit of size `s`, (N*) holds with the circuit's own frames
(`r = s`, `M_j ≤` number of shapes), `ε_j = 0`").

Statements (generic labels as in `spine_size_bound`; `W = j_hi - j_lo + 1`, `d_j = dSp j`):
* `nu_circ_size_bound_all`: if for every window `j`, `P_j = Sym(∑_{c ∈ Ch_d(j)} t_c)` with `t_c ∈ V_c` (the circuit's
  own chain spaces) and `∑ ‖t_c‖ ≤ N √(j!) σ`, then `1 < 4 K s C0 ∑_j |shapes_j| d_j / tauJ c W (2N) h j d_j`.
* `nu_circ_size_bound`: the same from (N_opt) (`OwnDecomp`, one prefix chain per shape).
* `nu_circ_size_bound_of_N`: the same from MLS's (N) (`∑_c ‖T_c‖ ≤ N ‖P_j‖`): Spine's theorem is a special case
  (up to `2N` for `N` in `τ_j` and the realised-shape count for `(j+1)^d`).

Proof plan.
* `nu_circ_size_bound_all`: `Ω j := {σ // σ ∈ shapes j (dSp j)}` (`Fintype.card_coe`). Frames: for window `j`
  (`24 ≤ j`, `dSp_spec`: `1 ≤ d`, `8·3^d ≤ j`) and `ρ`, pick `c ∈ chains` with `shapeOf c = ρ.1`
  (`Finset.mem_image`), then `nu_own_frame` (`shapeOf c = ρ.1` rewrites `canonChain`); `choose`. Outside the window use
  a dummy frame (`D = 0`, `ℓ = 0`, `b = j`, `e = finCongr (by simp [pl])`, `G = 0`); it is never used.
  `nu_all_decomp` turns `hAll j` into `NuDecomp (polTensor C j) (Fr j) _ 0`; rewrite
  `polTensor C j = walshT (cubeFn C) j` (`nu_polTensor_eq_walshT hC`) and `0 = 0 * √(j!) σ`.
  Apply `nu_size_bound` with `f = cubeFn C`, `r = C.size`, `d = dSp`, `ε = 0` (`herr`: sum of zeros `≤ c/16`),
  `8 ≤ 24 ≤ jlo`.
* `nu_circ_size_bound`: `nu_own_to_all` and the previous theorem.
* `nu_circ_size_bound_of_N`: `nu_feas_scale` (`2·3^d ≤ 8·3^d ≤ j`, `N > 0`) and the previous theorem.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The circuit's own train frame for a realised shape of window `j` (`dSp_spec` gives `1 ≤ dSp j`, `8·3^dSp j ≤ j`). -/
private theorem nu_circ_frame (C : Circuit ι) {j : ℕ} (hj : 24 ≤ j) (ρ : {σ // σ ∈ shapes j (dSp j)}) :
    ∃ F : TFrame ι j C.size, F.Valid ∧ F.D + 1 = dSp j ∧
      ∀ T : (Fin j → ι) → ℝ, ownSpace C (canonChain j ρ.1) T → F.Mem T := by
  obtain ⟨hd, hj8⟩ := dSp_spec hj
  have hm : ρ.1 ∈ (chains j (dSp j)).image (shapeOf (j := j)) := ρ.2
  obtain ⟨c, hc, hcs⟩ := Finset.mem_image.1 hm
  obtain ⟨F, hV, hD, hF⟩ := nu_own_frame C hd hj8 hc
  refine ⟨F, hV, hD, fun T hT => hF T ?_⟩
  rw [hcs]
  exact hT

/-- Frames for all windows: the own frames inside `[jlo, jhi]` (dummy frames outside, never used). -/
private theorem nu_circ_frames (C : Circuit ι) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) :
    ∃ Fr : (j : ℕ) → {σ // σ ∈ shapes j (dSp j)} → TFrame ι j C.size, ∀ j ∈ Icc jlo jhi, ∀ ρ,
      (Fr j ρ).Valid ∧ (Fr j ρ).D + 1 = dSp j ∧
        ∀ T : (Fin j → ι) → ℝ, ownSpace C (canonChain j ρ.1) T → (Fr j ρ).Mem T := by
  have key : ∀ (j : ℕ) (ρ : {σ // σ ∈ shapes j (dSp j)}), ∃ F : TFrame ι j C.size, j ∈ Icc jlo jhi →
      (F.Valid ∧ F.D + 1 = dSp j ∧
        ∀ T : (Fin j → ι) → ℝ, ownSpace C (canonChain j ρ.1) T → F.Mem T) := by
    intro j ρ
    by_cases hj : j ∈ Icc jlo jhi
    · obtain ⟨F, hF⟩ := nu_circ_frame C (le_trans hlo (Finset.mem_Icc.1 hj).1) ρ
      exact ⟨F, fun _ => hF⟩
    · exact ⟨⟨0, fun _ => 0, j, finCongr (by simp [pl]), fun _ _ _ => 0⟩, fun h => absurd h hj⟩
  choose Fr hFr using key
  exact ⟨Fr, fun j hj ρ => hFr j ρ hj⟩

theorem nu_circ_size_bound_all (μ : Θ → ι → ℝ) {h C0 c K N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hN : 0 < N) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hAll : ∀ j ∈ Icc jlo jhi, AllDecomp C j (dSp j) (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) := by
  obtain ⟨Fr, hFr⟩ := nu_circ_frames C hlo
  have hA : ∀ j ∈ Icc jlo jhi, NuDecomp (walshT (cubeFn C) j) (Fr j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))
      (0 * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by
    intro j hj
    have hAj : AllDecomp C j (dSp j) (walshT (cubeFn C) j)
        (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by
      rw [← nu_polTensor_eq_walshT hC j]
      exact hAll j hj
    have h := nu_all_decomp C (Fr j) (fun ρ T hT => (hFr j hj ρ).2.2 T hT) hAj
    simpa only [zero_mul] using h
  have key := nu_size_bound μ (N := N) hh hμ hC0 hF hc hK hN (cubeFn C) hσ hsp
    (jlo := jlo) (jhi := jhi) (le_trans (by norm_num) hlo) hlh hL hU dSp
    (fun j hj => (dSp_spec (le_trans hlo (Finset.mem_Icc.1 hj).1)).1)
    (r := C.size) (Ω := fun j => {σ // σ ∈ shapes j (dSp j)}) Fr
    (fun j hj ρ => ⟨(hFr j hj ρ).1, (hFr j hj ρ).2.1⟩) (fun _ => (0 : ℝ)) hA
    (by simp only [mul_zero, Finset.sum_const_zero]; exact div_nonneg hc.le (by norm_num))
  simp only [Fintype.card_coe] at key
  exact key

theorem nu_circ_size_bound (μ : Θ → ι → ℝ) {h C0 c K N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hN : 0 < N) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hOwn : ∀ j ∈ Icc jlo jhi, OwnDecomp C j (dSp j) (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)))) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) := by
  exact nu_circ_size_bound_all μ hh hμ hC0 hF hc hK hN C hC hσ hsp hlo hlh hL hU
    (fun j hj => nu_own_to_all C (hOwn j hj))

theorem nu_circ_size_bound_of_N (μ : Θ → ι → ℝ) {h C0 c K N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hK : 0 < K) (hN : 0 < N) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c K) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hNorm : ∀ j ∈ Icc jlo jhi, polTensor C j ≠ 0 →
      ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) ≤ N * tNorm (polTensor C j)) :
    1 < 4 * K * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (dSp j) := by
  have hOwn : ∀ j ∈ Icc jlo jhi, OwnDecomp C j (dSp j) (polTensor C j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C))) := by
    intro j hj
    obtain ⟨hd, hj8⟩ := dSp_spec (le_trans hlo (Finset.mem_Icc.1 hj).1)
    exact nu_feas_scale C hC hd (by omega) hN.le (hNorm j hj)
  exact nu_circ_size_bound μ hh hμ hC0 hF hc hK hN C hC hσ hsp hlo hlh hL hU hOwn

end GwExponent.Algebra
