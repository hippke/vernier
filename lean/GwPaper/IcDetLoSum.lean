-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcBndNode
import GwPaper.IcExpDet
import GwPaper.IcDetLoD50Parts
import GwPaper.IcDetLoD95Parts
import GwPaper.IcDetLoD90a3Parts
import GwPaper.IcDetLoD90a1Parts

/-!
# Ic: the four lower detection sums (`ic_det_lo_*` of `IcMain` with explicit `K`, `J = 150`)

Package `IcDetLoSum`. Each theorem is the frozen leaf `ic_det_lo_X` of `IcMain` with the `K`
of `IcDefs` (`ic{Lo…}`) and `J = 150`. Margins (exact, from the block sums):
D50 `2.07e-4`, D95 `1.46e-4`, D90a3 `2.38e-4`, D90a1 `2.48e-4`.

## Proof plan (pattern `GwQ5.hpow_kernel`, GwQ5/Main.lean)
For leaf `X` with threshold `t = 2τ`, `τ = tn/20000`, depth `D`, `K` nodes:
1. Node bound: `ic_bndNode_sound D tn 20000 Cn Cd K 150 k L` with `hC : Rdepth D · 5/32 = Cn/Cd`
   (`unfold GwQ1.Rdepth; norm_num`), `hL` from `ic_exp_loNNN` (`push_cast`, `norm_num` to match `(tn : ℝ)/td`);
   rewrite `2 · (tn/20000) = t` and `((k : ℕ) : ℝ)/((K : ℕ) : ℝ)` (`norm_num`). Note `icLoX k = icBndNode … k` by `rfl`.
2. Sum: `Finset.sum_le_sum`, `← Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_const`, `card_range`,
   `← Finset.sum_div`; with `icDetX_sum_ge` (`div_le_div_of_nonneg_right`).
3. Numeric: `x · K ≤ (L/2^128)(K (1 + τ) + TOT/(2^512 · 2^64))` by `rw [GwQ5.sP_eq]; norm_num` (TOT = the literal of
   `icDetX_sum_ge`), then `le_div_iff₀`.
-/

open Real Finset

-- The statements contain `Finset.range` with literal bounds (8000, 5000, …) under `<` on `ℝ`; the elaborator and the
-- linters then unfold the sum and hit the default recursion limit (checked 2026-12-23). The option does not change
-- any statement.
set_option maxRecDepth 100000

-- `norm_num` must evaluate `2 ^ 512` and `2 ^ 576` in the rational constants (default threshold 256).
set_option exponentiation.threshold 1000

namespace GwPaper.Ik

/-- Glue: the Riemann sum of `c (1 + τ + f k / S)` over `k < K` with `S = 2^512 · 2^64`. -/
private lemma ic_det_lo_glue (K : ℕ) (c τ T : ℝ) (f : ℕ → ℕ) (B : ℕ → ℝ) (hc : 0 ≤ c)
    (hT : T ≤ ∑ k ∈ range K, (f k : ℝ))
    (h : ∀ k ∈ range K, c * (1 + τ + (f k : ℝ) / (GwQ5.sP * 2 ^ 64)) ≤ B k) :
    c * ((K : ℝ) * (1 + τ) + T / (GwQ5.sP * 2 ^ 64)) ≤ ∑ k ∈ range K, B k := by
  have e : ∑ k ∈ range K, c * (1 + τ + (f k : ℝ) / (GwQ5.sP * 2 ^ 64)) =
      c * ((K : ℝ) * (1 + τ) + (∑ k ∈ range K, (f k : ℝ)) / (GwQ5.sP * 2 ^ 64)) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, ← sum_div, nsmul_eq_mul]
  have hmono : c * ((K : ℝ) * (1 + τ) + T / (GwQ5.sP * 2 ^ 64)) ≤
      c * ((K : ℝ) * (1 + τ) + (∑ k ∈ range K, (f k : ℝ)) / (GwQ5.sP * 2 ^ 64)) := by
    apply mul_le_mul_of_nonneg_left _ hc
    have : T / (GwQ5.sP * 2 ^ 64) ≤ (∑ k ∈ range K, (f k : ℝ)) / (GwQ5.sP * 2 ^ 64) :=
      div_le_div_of_nonneg_right hT (by positivity)
    linarith
  rw [← e] at hmono
  exact hmono.trans (sum_le_sum h)

theorem ic_det_lo_D50_K : (1 / 2 : ℝ) ≤
    (∑ k ∈ range 8000, GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (22685 / 100) ((k : ℝ) / ((8000 : ℕ) : ℝ)))) / ((8000 : ℕ) : ℝ) := by
  have hnode : ∀ k : ℕ, ((1343822259210 : ℕ) : ℝ) / 2 ^ 128 * (1 + (1215926 / 20000) + (icLoD50 k : ℝ) / (GwQ5.sP * 2 ^ 64)) ≤
      GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (22685 / 100) ((k : ℝ) / ((8000 : ℕ) : ℝ))) := by
    intro k
    have h := ic_bndNode_sound (22685 / 100) 1215926 20000 11826000000 514609225 8000 150 k 1343822259210
      (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) (by exact_mod_cast ic_exp_lo1215926)
    have e : 2 * (((1215926 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) = 1215926 / 10000 := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hglue := ic_det_lo_glue 8000 (((1343822259210 : ℕ) : ℝ) / 2 ^ 128) (1215926 / 20000) _ icLoD50
    (fun k => GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (22685 / 100) ((k : ℝ) / ((8000 : ℕ) : ℝ))))
    (by positivity) icDetLoD50_sum_ge (fun k _ => hnode k)
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ hglue
  rw [GwQ5.sP_eq]
  norm_num

theorem ic_det_lo_D95_K : (19 / 20 : ℝ) ≤
    (∑ k ∈ range 4000, GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (1371 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ)))) / ((4000 : ℕ) : ℝ) := by
  have hnode : ∀ k : ℕ, ((1343822259210 : ℕ) : ℝ) / 2 ^ 128 * (1 + (1215926 / 20000) + (icLoD95 k : ℝ) / (GwQ5.sP * 2 ^ 64)) ≤
      GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (1371 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ))) := by
    intro k
    have h := ic_bndNode_sound (1371 / 10) 1215926 20000 118260000 1879641 4000 150 k 1343822259210
      (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) (by exact_mod_cast ic_exp_lo1215926)
    have e : 2 * (((1215926 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) = 1215926 / 10000 := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hglue := ic_det_lo_glue 4000 (((1343822259210 : ℕ) : ℝ) / 2 ^ 128) (1215926 / 20000) _ icLoD95
    (fun k => GwQ1.Bnd 150 (1215926 / 10000) (GwQ1.lamOf (1371 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ))))
    (by positivity) icDetLoD95_sum_ge (fun k _ => hnode k)
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ hglue
  rw [GwQ5.sP_eq]
  norm_num

theorem ic_det_lo_D90a3_K : (9 / 10 : ℝ) ≤
    (∑ k ∈ range 4000, GwQ1.Bnd 150 (1262811 / 10000) (GwQ1.lamOf (1425 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ)))) / ((4000 : ℕ) : ℝ) := by
  have hnode : ∀ k : ℕ, ((128898241143 : ℕ) : ℝ) / 2 ^ 128 * (1 + (1262811 / 20000) + (icLoD90a3 k : ℝ) / (GwQ5.sP * 2 ^ 64)) ≤
      GwQ1.Bnd 150 (1262811 / 10000) (GwQ1.lamOf (1425 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ))) := by
    intro k
    have h := ic_bndNode_sound (1425 / 10) 1262811 20000 118260000 2030625 4000 150 k 128898241143
      (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) (by exact_mod_cast ic_exp_lo1262811)
    have e : 2 * (((1262811 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) = 1262811 / 10000 := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hglue := ic_det_lo_glue 4000 (((128898241143 : ℕ) : ℝ) / 2 ^ 128) (1262811 / 20000) _ icLoD90a3
    (fun k => GwQ1.Bnd 150 (1262811 / 10000) (GwQ1.lamOf (1425 / 10) ((k : ℝ) / ((4000 : ℕ) : ℝ))))
    (by positivity) icDetLoD90a3_sum_ge (fun k _ => hnode k)
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ hglue
  rw [GwQ5.sP_eq]
  norm_num

theorem ic_det_lo_D90a1_K : (9 / 10 : ℝ) ≤
    (∑ k ∈ range 4000, GwQ1.Bnd 150 (1168140 / 10000) (GwQ1.lamOf (14815 / 100) ((k : ℝ) / ((4000 : ℕ) : ℝ)))) / ((4000 : ℕ) : ℝ) := by
  have hnode : ∀ k : ℕ, ((14655533621443 : ℕ) : ℝ) / 2 ^ 128 * (1 + (1168140 / 20000) + (icLoD90a1 k : ℝ) / (GwQ5.sP * 2 ^ 64)) ≤
      GwQ1.Bnd 150 (1168140 / 10000) (GwQ1.lamOf (14815 / 100) ((k : ℝ) / ((4000 : ℕ) : ℝ))) := by
    intro k
    have h := ic_bndNode_sound (14815 / 100) 1168140 20000 11826000000 219484225 4000 150 k 14655533621443
      (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) (by exact_mod_cast ic_exp_lo1168140)
    have e : 2 * (((1168140 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ)) = 1168140 / 10000 := by norm_num
    rw [e] at h
    exact_mod_cast h
  have hglue := ic_det_lo_glue 4000 (((14655533621443 : ℕ) : ℝ) / 2 ^ 128) (1168140 / 20000) _ icLoD90a1
    (fun k => GwQ1.Bnd 150 (1168140 / 10000) (GwQ1.lamOf (14815 / 100) ((k : ℝ) / ((4000 : ℕ) : ℝ))))
    (by positivity) icDetLoD90a1_sum_ge (fun k _ => hnode k)
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ hglue
  rw [GwQ5.sP_eq]
  norm_num

end GwPaper.Ik
