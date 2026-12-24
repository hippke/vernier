-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.MxDefs

/-!
# MxDepthAlg — Eq. (trackdepth) as the detection boundary (target 4)

**Statements.** With `ρ²(T) = 0.24 g T / D²` (paper) and per-segment non-centrality `ν = ρ²(T)(1 - μ)`
(paper, mismatch `μ ∈ [0,1)`), for `g, T, D > 0` and `v > 4`:
* `4 + ν < v ↔ D² > 0.24 g T (1-μ)/(v-4)` and `v < 4 + ν ↔ D² < 0.24 g T (1-μ)/(v-4)`;
* `ν = v - 4 ↔ D² = 0.24 g T (1-μ)/(v-4)` (Eq. trackdepth at `v = v_δ`);
* `depthSq` is strictly decreasing in `v` on `(4, ∞)` (so the largest union-certifiable boundary is at `v ↓ v_δ`);
* `0 ≤ ν` for `μ ≤ 1`.

**Proof plan.** Unfold `rhoSq`, `depthSq`; `K := 0.24 g T (1-μ) > 0`. `4 + K/D² < v ↔ K/D² < v - 4 ↔
K/(v-4) < D²` (`div_lt_iff₀`, `lt_div_iff₀`, positivity of `D²` and `v - 4`; `mul_comm`). Equality case:
`div_eq_iff`, `eq_div_iff`. Monotonicity: `div_lt_div_of_pos_left`.


-/

noncomputable section

namespace GwPaper.Mx

theorem mx_nu_nonneg {g T D μ : ℝ} (hg : 0 ≤ g) (hT : 0 ≤ T) (hμ : μ ≤ 1) :
    0 ≤ rhoSq g T D * (1 - μ) := by
  unfold rhoSq
  have h1 : 0 ≤ 0.24 * g * T := mul_nonneg (mul_nonneg (by norm_num) hg) hT
  exact mul_nonneg (div_nonneg h1 (sq_nonneg D)) (by linarith)

theorem mx_lt_iff_depth {g T D μ v : ℝ} (hg : 0 < g) (hT : 0 < T) (hD : 0 < D) (hμ : μ < 1)
    (hv : 4 < v) : 4 + rhoSq g T D * (1 - μ) < v ↔ depthSq g T μ v < D ^ 2 := by
  unfold rhoSq depthSq
  have hK : 0 < 0.24 * g * T * (1 - μ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hg) hT) (by linarith)
  have hD2 : 0 < D ^ 2 := pow_pos hD 2
  have hv4 : 0 < v - 4 := by linarith
  have e : 0.24 * g * T / D ^ 2 * (1 - μ) = 0.24 * g * T * (1 - μ) / D ^ 2 := by ring
  rw [e]
  constructor
  · intro h
    have h' : 0.24 * g * T * (1 - μ) / D ^ 2 < v - 4 := by linarith
    rw [div_lt_iff₀ hD2] at h'
    rw [div_lt_iff₀ hv4]
    linarith
  · intro h
    rw [div_lt_iff₀ hv4] at h
    have h' : 0.24 * g * T * (1 - μ) / D ^ 2 < v - 4 := by
      rw [div_lt_iff₀ hD2]
      linarith
    linarith

theorem mx_gt_iff_depth {g T D μ v : ℝ} (hg : 0 < g) (hT : 0 < T) (hD : 0 < D) (hμ : μ < 1)
    (hv : 4 < v) : v < 4 + rhoSq g T D * (1 - μ) ↔ D ^ 2 < depthSq g T μ v := by
  unfold rhoSq depthSq
  have hK : 0 < 0.24 * g * T * (1 - μ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hg) hT) (by linarith)
  have hD2 : 0 < D ^ 2 := pow_pos hD 2
  have hv4 : 0 < v - 4 := by linarith
  have e : 0.24 * g * T / D ^ 2 * (1 - μ) = 0.24 * g * T * (1 - μ) / D ^ 2 := by ring
  rw [e]
  constructor
  · intro h
    have h' : v - 4 < 0.24 * g * T * (1 - μ) / D ^ 2 := by linarith
    rw [lt_div_iff₀ hD2] at h'
    rw [lt_div_iff₀ hv4]
    linarith
  · intro h
    rw [lt_div_iff₀ hv4] at h
    have h' : v - 4 < 0.24 * g * T * (1 - μ) / D ^ 2 := by
      rw [lt_div_iff₀ hD2]
      linarith
    linarith

/-- **Eq. (trackdepth)**: `ν = v - 4 ↔ D² = 0.24 g T (1-μ)/(v-4)`. -/
theorem mx_eq_iff_depth {g T D μ v : ℝ} (hg : 0 < g) (hT : 0 < T) (hD : 0 < D) (hμ : μ < 1)
    (hv : 4 < v) : rhoSq g T D * (1 - μ) = v - 4 ↔ D ^ 2 = depthSq g T μ v := by
  unfold rhoSq depthSq
  have hD2 : 0 < D ^ 2 := pow_pos hD 2
  have hv4 : 0 < v - 4 := by linarith
  have e : 0.24 * g * T / D ^ 2 * (1 - μ) = 0.24 * g * T * (1 - μ) / D ^ 2 := by ring
  rw [e, div_eq_iff hD2.ne', eq_div_iff hv4.ne']
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem mx_depthSq_strictAntiOn {g T μ : ℝ} (hg : 0 < g) (hT : 0 < T) (hμ : μ < 1) {v v' : ℝ}
    (hv : 4 < v) (hvv : v < v') : depthSq g T μ v' < depthSq g T μ v := by
  unfold depthSq
  have hK : 0 < 0.24 * g * T * (1 - μ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hg) hT) (by linarith)
  have hv4 : 0 < v - 4 := by linarith
  exact div_lt_div_of_pos_left hK hv4 (by linarith)

end GwPaper.Mx
