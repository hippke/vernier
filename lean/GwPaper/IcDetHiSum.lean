-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcGsum
import GwPaper.IcExpDet
import GwPaper.IcDetHiD50Parts
import GwPaper.IcDetHiD90Parts
import GwPaper.IcDetHiD95Parts
import GwPaper.IcDetHiD90a3Parts
import GwPaper.IcDetHiD90a1Parts

/-!
# Ic: the five upper detection sums (`ic_det_hi_*` of `IcMain` with explicit `K`, `J = 150`)

Package `IcDetHiSum`. Each theorem is the frozen leaf `ic_det_hi_X` of `IcMain` with the `K`
of `IcDefs` (`icHi…`) and `J = 150`. Margins (exact, from the block sums):
D50 `1.92e-4`, D90 `1.84e-4`, D95 `2.72e-4`, D90a3 `3.04e-4`, D90a1 `2.53e-4`.

## Proof plan (mirror image of `GwQ5.hpow_kernel`; pattern also `GwQ9`'s upper sums)
For leaf `X` with threshold `t = 2τ`, `τ = tn/td`, depth `D`, `K` right nodes:
1. Node bound: `ic_detHiNode_sound D E tn td Cn Cd K 150 (k+1)` with `hC` (`unfold GwQ1.Rdepth; norm_num`) and `hE` from
   `ic_exp_hiNNN` (`push_cast`, `norm_num`); `((k+1 : ℕ) : ℝ) = (k : ℝ) + 1` (`push_cast`); `2 · (tn/td) = t`;
   `icHiX (k+1) = icDetHiNode … (k+1)` by `rfl`.
2. Sum: `Finset.sum_le_sum`, `Finset.sum_sub_distrib`, `sum_const`, `card_range`, `← Finset.sum_div`, and
   `icDetX_sum_ge` gives `Σ ≤ K - TOT/(2^512 · 2^128 · 2^128)`.
3. Numeric (`ic_det_hi_X_le`): `(K - TOT/(2^512 2^256))/K ≤ c` by `rw [GwQ5.sP_eq, icHi_sQ_eq]; norm_num`
   (`c` = the bound rounded up at `1e-6`, still `< x` by `1.8e-4 … 3e-4`).
4. `ic_det_hi_X_K` (symbolic `K`, `hK : K = …`): done here (check of the workaround): `subst hK` only
   inside the `≤` goal. A strict inequality on `ℝ` over a literal `Finset.range` makes the elaborator unfold the sum
   (the design notes of part Ic §8).
-/

open Real Finset

-- The statements contain `Finset.range` with literal bounds (8000, 5000, …) under `<` on `ℝ`; the elaborator and the
-- linters then unfold the sum and hit the default recursion limit (checked 2026-12-23). The option does not change
-- any statement.
set_option maxRecDepth 100000

-- Powers 2 ^ 512 in the final numeric step (as in GwQ5/Main.lean).
set_option exponentiation.threshold 2048

namespace GwPaper.Ik

private lemma icHi_sQ_eq : (GwQ9.sQ : ℝ) = 2 ^ 128 := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; push_cast; ring

private lemma icHi_Z_pos : (0 : ℝ) < (GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ)) := by
  rw [GwQ5.sP_eq, icHi_sQ_eq]; positivity

/-- Generic upper sum: symbolic `K` (number of nodes), `M` (node denominator), threshold `t = 2 tn/td`,
lower bound `T` of the node sum. No literal `range` in this statement (the design notes of part Ic §8). -/
private lemma icHi_sum_le (D t : ℝ) (E tn td Cn Cd M J K : ℕ) (T : ℝ)
    (hM : 0 < M) (hCd : 0 < Cd) (htd : 0 < td)
    (hC : GwQ1.Rdepth D * 5 / 32 = (Cn : ℝ) / Cd)
    (hE : Real.exp (-((tn : ℝ) / td)) ≤ (E : ℝ) / (GwQ9.sQ : ℝ))
    (ht : t = 2 * ((tn : ℝ) / td))
    (hT : T ≤ ∑ k ∈ range K, (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ)) :
    ∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / (M : ℝ))) t J) ≤
      (K : ℝ) - T / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
  subst ht
  have hterm : ∀ k ∈ range K,
      1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / (M : ℝ))) (2 * ((tn : ℝ) / td)) J ≤
        1 - (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ) /
          ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    intro k _
    have h := ic_detHiNode_sound D E tn td Cn Cd M J (k + 1) hM hCd htd hC hE
    push_cast at h
    exact h
  have hs : ∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf D (((k : ℝ) + 1) / (M : ℝ))) (2 * ((tn : ℝ) / td)) J) ≤
      ∑ k ∈ range K, (1 - (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ) /
          ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ)))) := sum_le_sum hterm
  have hsum : ∑ k ∈ range K, (1 - (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ) /
          ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ)))) =
      (K : ℝ) - (∑ k ∈ range K, (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ)) /
          ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    rw [sum_sub_distrib, ← sum_div]
    simp
  have hdiv : T / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) ≤
      (∑ k ∈ range K, (icDetHiNode E tn td Cn Cd M J (k + 1) : ℝ)) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    gcongr
  linarith

theorem ic_det_hi_D50_le :
    (∑ k ∈ range 8000, (1 - cdfLo (GwQ1.lamOf (227) (((k : ℝ) + 1) / ((8000 : ℕ) : ℝ))) (121592 / 1000) 150)) / ((8000 : ℕ) : ℝ) ≤
      (499809 / 1000000 : ℝ) := by
  have hE : Real.exp (-(((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ))) ≤ ((icE121592 : ℕ) : ℝ) / (GwQ9.sQ : ℝ) := by
    unfold icE121592
    rw [icHi_sQ_eq, show ((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) = 121592 / 2000 by norm_num]
    exact_mod_cast ic_exp_hi121592
  have h := icHi_sum_le 227 (121592 / 1000) icE121592 121592 2000 1182600 51529 8000 150 8000 _
    (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) hE (by norm_num) icDetHiD50_sum_ge
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [GwQ5.sP_eq, icHi_sQ_eq]
  norm_num

theorem ic_det_hi_D50_K (K : ℕ) (hK : K = 8000) :
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (227) (((k : ℝ) + 1) / (K : ℝ))) (121592 / 1000) 150)) / (K : ℝ) <
      (1 / 2 : ℝ) := by
  refine lt_of_le_of_lt (b := (499809 / 1000000 : ℝ)) ?_ (by norm_num)
  subst hK
  exact ic_det_hi_D50_le

theorem ic_det_hi_D90_le :
    (∑ k ∈ range 5000, (1 - cdfLo (GwQ1.lamOf (1453 / 10) (((k : ℝ) + 1) / ((5000 : ℕ) : ℝ))) (121592 / 1000) 150)) / ((5000 : ℕ) : ℝ) ≤
      (112477 / 125000 : ℝ) := by
  have hE : Real.exp (-(((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ))) ≤ ((icE121592 : ℕ) : ℝ) / (GwQ9.sQ : ℝ) := by
    unfold icE121592
    rw [icHi_sQ_eq, show ((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) = 121592 / 2000 by norm_num]
    exact_mod_cast ic_exp_hi121592
  have h := icHi_sum_le (1453 / 10) (121592 / 1000) icE121592 121592 2000 118260000 2111209 5000 150 5000 _
    (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) hE (by norm_num) icDetHiD90_sum_ge
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [GwQ5.sP_eq, icHi_sQ_eq]
  norm_num

theorem ic_det_hi_D90_K (K : ℕ) (hK : K = 5000) :
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1453 / 10) (((k : ℝ) + 1) / (K : ℝ))) (121592 / 1000) 150)) / (K : ℝ) <
      (9 / 10 : ℝ) := by
  refine lt_of_le_of_lt (b := (112477 / 125000 : ℝ)) ?_ (by norm_num)
  subst hK
  exact ic_det_hi_D90_le

theorem ic_det_hi_D95_le :
    (∑ k ∈ range 3000, (1 - cdfLo (GwQ1.lamOf (1372 / 10) (((k : ℝ) + 1) / ((3000 : ℕ) : ℝ))) (121592 / 1000) 150)) / ((3000 : ℕ) : ℝ) ≤
      (29679 / 31250 : ℝ) := by
  have hE : Real.exp (-(((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ))) ≤ ((icE121592 : ℕ) : ℝ) / (GwQ9.sQ : ℝ) := by
    unfold icE121592
    rw [icHi_sQ_eq, show ((121592 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) = 121592 / 2000 by norm_num]
    exact_mod_cast ic_exp_hi121592
  have h := icHi_sum_le (1372 / 10) (121592 / 1000) icE121592 121592 2000 118260000 1882384 3000 150 3000 _
    (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) hE (by norm_num) icDetHiD95_sum_ge
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [GwQ5.sP_eq, icHi_sQ_eq]
  norm_num

theorem ic_det_hi_D95_K (K : ℕ) (hK : K = 3000) :
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1372 / 10) (((k : ℝ) + 1) / (K : ℝ))) (121592 / 1000) 150)) / (K : ℝ) <
      (19 / 20 : ℝ) := by
  refine lt_of_le_of_lt (b := (29679 / 31250 : ℝ)) ?_ (by norm_num)
  subst hK
  exact ic_det_hi_D95_le

theorem ic_det_hi_D90a3_le :
    (∑ k ∈ range 4000, (1 - cdfLo (GwQ1.lamOf (1426 / 10) (((k : ℝ) + 1) / ((4000 : ℕ) : ℝ))) (1262809 / 10000) 150)) / ((4000 : ℕ) : ℝ) ≤
      (899697 / 1000000 : ℝ) := by
  have hE : Real.exp (-(((1262809 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))) ≤ ((icE1262809 : ℕ) : ℝ) / (GwQ9.sQ : ℝ) := by
    unfold icE1262809
    rw [icHi_sQ_eq, show ((1262809 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ) = 1262809 / 20000 by norm_num]
    exact_mod_cast ic_exp_hi1262809
  have h := icHi_sum_le (1426 / 10) (1262809 / 10000) icE1262809 1262809 20000 118260000 2033476 4000 150 4000 _
    (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) hE (by norm_num) icDetHiD90a3_sum_ge
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [GwQ5.sP_eq, icHi_sQ_eq]
  norm_num

theorem ic_det_hi_D90a3_K (K : ℕ) (hK : K = 4000) :
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (1426 / 10) (((k : ℝ) + 1) / (K : ℝ))) (1262809 / 10000) 150)) / (K : ℝ) <
      (9 / 10 : ℝ) := by
  refine lt_of_le_of_lt (b := (899697 / 1000000 : ℝ)) ?_ (by norm_num)
  subst hK
  exact ic_det_hi_D90a3_le

theorem ic_det_hi_D90a1_le :
    (∑ k ∈ range 4000, (1 - cdfLo (GwQ1.lamOf (14825 / 100) (((k : ℝ) + 1) / ((4000 : ℕ) : ℝ))) (1168137 / 10000) 150)) / ((4000 : ℕ) : ℝ) ≤
      (899747 / 1000000 : ℝ) := by
  have hE : Real.exp (-(((1168137 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ))) ≤ ((icE1168137 : ℕ) : ℝ) / (GwQ9.sQ : ℝ) := by
    unfold icE1168137
    rw [icHi_sQ_eq, show ((1168137 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ) = 1168137 / 20000 by norm_num]
    exact_mod_cast ic_exp_hi1168137
  have h := icHi_sum_le (14825 / 100) (1168137 / 10000) icE1168137 1168137 20000 11826000000 219780625 4000 150 4000 _
    (by norm_num) (by norm_num) (by norm_num) (by unfold GwQ1.Rdepth; norm_num) hE (by norm_num) icDetHiD90a1_sum_ge
  rw [div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [GwQ5.sP_eq, icHi_sQ_eq]
  norm_num

theorem ic_det_hi_D90a1_K (K : ℕ) (hK : K = 4000) :
    (∑ k ∈ range K, (1 - cdfLo (GwQ1.lamOf (14825 / 100) (((k : ℝ) + 1) / (K : ℝ))) (1168137 / 10000) 150)) / (K : ℝ) <
      (9 / 10 : ℝ) := by
  refine lt_of_le_of_lt (b := (899747 / 1000000 : ℝ)) ?_ (by norm_num)
  subst hK
  exact ic_det_hi_D90a1_le

end GwPaper.Ik
