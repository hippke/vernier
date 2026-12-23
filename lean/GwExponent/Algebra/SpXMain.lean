-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXReduce
import GwExponent.Algebra.SpXLetterTrain
import GwExponent.Algebra.SpXContract
import GwExponent.Algebra.SpXGlue
import GwExponent.Algebra.SpXNReduce
import GwExponent.Algebra.SpXWChainSum
import GwExponent.Algebra.SpXWChainSpan
import GwExponent.Algebra.SpXWSym
import GwExponent.Algebra.SpXTails
import GwExponent.Algebra.SpXParams

/-!
# Part SpX headline (first design round): pattern expansion and its multilinear collapse

Source: SPINE2.md Lemma 2.2 and sect. 2.1 (consistency). Imports every package of this round, so building this
module builds the part. Other frozen results of the round: `letter_train`, `letter_train_glue` (Lemma 2.4),
`SpXContract`, the weighted spine chains (`chain_sumW`, `chainTermW_inSpan`, `chainTermW_perm`; Lemma 2.3),
`nX_of_N` ((N_X) from (N) under H1), `spx_low_tail`/`spx_high_tail` and `spx_params_half` (Cor 3.2 inputs, a = 1/2).
Not yet frozen (second round, see the design report sect. 5): the bridge from a pattern term to the local test
functions of `letter_train_glue` (letter frame from (F)), the orbit canonicalisation and type count (Lemma 2.6), and
the assembly Thm 2.5 / Thm 5.1 / chirp headline.

Statements.
- `spx_degPart_bound` (first line of the proof of SPINE2 Thm 2.5): for any circuit of formal degree `≤ Dtop`,
  `|f_j(μ)| ≤ ∑_{D ≤ Dtop} (1/D!) ∑_{deg P = j} |κ_P| |Λ_P(P_D)(μ)|`.
- `spx_ML_collapse`: under H1 the pattern sum is MLS Lemma 2.1 (b): `f_j(μ) = (1/j!) ⟨P_j, μ^{⊗j}⟩`, i.e. Spine's
  `tEval_polTensor` is the special case of Lemma 2.2 (consistency of SPINE2's "Thm 2.5 contains Thm 4.3").

Proof plan. `degPart_eq_patSum`, then `abs_sum_le_sum_abs` twice, `abs_mul`, `1/D! ≥ 0`.
`spx_ML_collapse`: `degPart_eq_patSum` with `Dtop = max j (totalDegree)`, then `patSum_of_ML`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spx_degPart_bound (C : Circuit ι) {Dtop : ℕ} (hdeg : (toPoly C).totalDegree ≤ Dtop) (j : ℕ)
    (μ : ι → ℝ) :
    |degPart (cubeFn C) j μ| ≤ ∑ D ∈ range (Dtop + 1), (1 / (D.factorial : ℝ)) *
      ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j),
        |patKap P| * |patLam P (polTensor C D) μ| := by
  rw [degPart_eq_patSum C hdeg j μ]
  unfold patSum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro D _
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (D.factorial : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro P _
  exact (abs_mul _ _).le

theorem spx_ML_collapse {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) (μ : ι → ℝ) :
    degPart (cubeFn C) j μ = (1 / (j.factorial : ℝ)) * tEval (polTensor C j) μ := by
  have hdeg : (toPoly C).totalDegree ≤ max j (toPoly C).totalDegree := le_max_right _ _
  rw [degPart_eq_patSum C hdeg j μ]
  exact patSum_of_ML hC (le_max_left _ _) μ

end GwExponent.Algebra
