-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulCor1
import GwExponent.Algebra.NuCirc
import GwExponent.Algebra.NuCircChirp
import GwExponent.Algebra.Unconditional

/-!
# Size bound for homogeneous circuits with any reuse and well-conditioned Euler gates (package `EulCirc`)

Source: CONJS.md Cor 1 + Lean item 6 (`Cor 1 = Thm 1' + nu_circ_size_bound`), NORMN Thm 1/Thm 7 (Lean part Nu).
`N'' = K √(2^{j_hi}) (s+1) T` replaces the norm constant of the existence form.

Statements.
* `eul_circ_size_bound` (generic labels): H1-type frame bound, spread, (L), (U), multilinear output, and on the window
  `[j_lo, j_hi]` (`j_lo ≥ 24`): homogeneous operands (`EulHom` with degree maps `da j`, `db j`), level decompositions of the
  chosen `Pol S_1(π)` at depth `dSp j` with conditioning `≤ K` (`K > 0`), and `Stab_j ≤ T` (`T > 0`)
  ⇒ `1 < 4 K_sp s C0 ∑_j |shapes_j| d_j / τ_j(2 N'')`.
* `eul_circ_chirp`: the chirp instance, `m⁶ < 4 · 729 · Cbox8 · K_sp · s · ∑ …`, no hypothesis on the chirp.

Proof plan.
* `eul_circ_size_bound`: `nu_circ_size_bound` with `N = K √(2^{j_hi}) (s+1) T > 0` (`Real.sqrt_pos`, `pow_pos`); for each
  `j` in the window, `eul_cor1_stabC` (with `2 ≤ j` from `24 ≤ j_lo ≤ j`) and `nu_ownDecomp_mono` with
  `√(2^j) ≤ √(2^{j_hi})` (`pow_le_pow_right₀`, `Real.sqrt_le_sqrt`).
* `eul_circ_chirp`: as `NuCircChirp.nu_circ_chirp_all`: `eul_circ_size_bound` with `μ = chirpMean m h`,
  `C0 = 729 Cbox8 / m⁶` (`chirp_frame_uncond` via `convert … using 1; ring`, `chirp_normSq`), then multiply by `m⁶`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem eul_circ_size_bound (μ : Θ → ι → ℝ) {h C0 c Ksp K T : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    (hc : 0 < c) (hKsp : 0 < Ksp) (hK : 0 < K) (hT : 0 < T) (C : Circuit ι) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread μ (cubeFn C) c Ksp) {jlo jhi : ℕ} (hlo : 24 ≤ jlo)
    (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart (cubeFn C) j (μ θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (da db : ℕ → ℕ → ℕ) (s : ℕ → ℕ → Fin 3) (hH : ∀ j ∈ Icc jlo jhi, EulHom C (da j) (db j))
    (hLev : ∀ j ∈ Icc jlo jhi, ∀ t ∈ eulSet C j (da j) (db j),
      ∀ hkl : selK (da j) (db j) (s j) t + (j - selK (da j) (db j) (s j) t) = j,
        LevelDecomp C hkl (dSp j) (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t))
          (K * tNorm (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t))))
    (hStab : ∀ j ∈ Icc jlo jhi, stabC C j ≤ T) :
    1 < 4 * Ksp * C.size * C0 *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * (K * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * T)) h j
          (dSp j) := by
  have hN : 0 < K * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * T := by
    have h1 : 0 < Real.sqrt ((2 : ℝ) ^ jhi) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < (C.size : ℝ) + 1 := by positivity
    exact mul_pos (mul_pos (mul_pos hK h1) h2) hT
  have hOwn : ∀ j ∈ Icc jlo jhi, OwnDecomp C j (dSp j) (polTensor C j)
      (K * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * T * Real.sqrt (j.factorial : ℝ) *
        Real.sqrt (nullVar (cubeFn C))) := by
    intro j hj
    have hjlo : 24 ≤ j := le_trans hlo (Finset.mem_Icc.1 hj).1
    have hjhi : j ≤ jhi := (Finset.mem_Icc.1 hj).2
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ jhi := pow_le_pow_right₀ (by norm_num) hjhi
    have hs : Real.sqrt ((2 : ℝ) ^ j) ≤ Real.sqrt ((2 : ℝ) ^ jhi) := Real.sqrt_le_sqrt hpow
    have hmono : K * Real.sqrt ((2 : ℝ) ^ j) * ((C.size : ℝ) + 1) * T * Real.sqrt (j.factorial : ℝ) *
        Real.sqrt (nullVar (cubeFn C)) ≤
        K * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * T * Real.sqrt (j.factorial : ℝ) *
          Real.sqrt (nullVar (cubeFn C)) := by
      gcongr
    exact nu_ownDecomp_mono C hmono
      (eul_cor1_stabC C (by omega) (da j) (db j) (hH j hj) (s j) hK.le hT.le hσ (hStab j hj) (hLev j hj))
  exact nu_circ_size_bound μ hh hμ hC0 hF hc hKsp hN C hC hσ hsp hlo hlh hL hU hOwn

theorem eul_circ_chirp (m : ℕ) (hm : 1 ≤ m) {h c Ksp K T : ℝ} (hh : 0 < h) (hc : 0 < c) (hKsp : 0 < Ksp)
    (hK : 0 < K) (hT : 0 < T) (C : Circuit (CIdx m)) (hC : IsML (toPoly C)) (hσ : 0 < nullVar (cubeFn C))
    (hsp : IsSpread (chirpMean m h) (cubeFn C) c Ksp) {jlo jhi : ℕ} (hlo : 24 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8)
    (da db : ℕ → ℕ → ℕ) (s : ℕ → ℕ → Fin 3) (hH : ∀ j ∈ Icc jlo jhi, EulHom C (da j) (db j))
    (hLev : ∀ j ∈ Icc jlo jhi, ∀ t ∈ eulSet C j (da j) (db j),
      ∀ hkl : selK (da j) (db j) (s j) t + (j - selK (da j) (db j) (s j) t) = j,
        LevelDecomp C hkl (dSp j) (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t))
          (K * tNorm (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t))))
    (hStab : ∀ j ∈ Icc jlo jhi, stabC C j ≤ T) :
    (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * Ksp * C.size *
      ∑ j ∈ Icc jlo jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - jlo + 1) (2 * (K * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * T)) h j
          (dSp j) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hmR 6
  have hC0 : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 := by positivity
  -- the chirp frame bound in the form `C0 * h ^ (2 ℓ)` with `C0 = 729 Cbox8 / m⁶`
  have hF : ∀ ℓ : ℕ, 8 ≤ ℓ →
      FrameBound (chirpMean m h) ℓ (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6 * h ^ (2 * ℓ)) := by
    intro ℓ hℓ
    convert chirp_frame_uncond m hm h ℓ hℓ using 1
    ring
  have key := eul_circ_size_bound (chirpMean m h) hh (fun θ => (chirp_normSq m hm h θ).le) hC0 hF hc hKsp
    hK hT C hC hσ hsp hlo hlh hL hU da db s hH hLev hStab
  -- `4 Ksp s C0 S = (4 · 729 Cbox8 Ksp s S) / m⁶`, then `1 < Y / m⁶ ↔ m⁶ < Y`
  refine (one_lt_div hm6).mp ?_
  convert key using 1
  ring

end GwExponent.Algebra
