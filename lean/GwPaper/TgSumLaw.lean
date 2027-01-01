-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TgDefs

/-!
# Tg: the law of a sum of independent variables is the convolution of the laws

Sub-part Tg (group Ct), package `TgSumLaw`. Shared definitions: `TgDefs.lean`.
Source: the R8 segment-law notes, Lemma S7 (iii) ("whose law is the convolution of the M pmfs").

## Statement
For independent measurable `X : Fin M → Ω → ℝ` on a probability space,
`P.map (Σ_s X_s) = convN [P.map X_0, ..., P.map X_{M-1}]`.

## Proof plan
Induction on `M` with `Fin.sum_univ_succ` and `List.ofFn_succ`: `Σ_s X_s = X_0 + Σ_{s} X_{s.succ}`;
independence of `X_0` and the partial sum (`ProbabilityTheory.iIndepFun.indepFun_finset_sum_of_not_mem`-type lemma,
or `iIndepFun.indepFun_finset` + `IndepFun.comp` with the measurable sum map); `IndepFun.map_add_eq_map_conv_map₀`
(Mathlib, additive version of `map_mul_eq_map_mconv_map₀`); the tail family is independent
(`iIndepFun.reindex`/`iIndepFun.precomp` with `Fin.succ_injective`). Base `M = 0`: `map` of the constant `0`
(`Measure.map_const`, `measure_univ`).
-/

open MeasureTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

open ProbabilityTheory


theorem tg_sum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    (X : Fin M → Ω → ℝ) (hX : ∀ s, Measurable (X s)) (hind : iIndepFun X P) :
    P.map (fun ω => ∑ s, X s ω) = convN (List.ofFn fun s => P.map (X s)) := by
  induction M with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero, convN]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ M ih =>
    have hind' : iIndepFun (fun (i : Fin M) => X i.succ) P := hind.precomp (Fin.succ_injective M)
    have ih' := ih (fun i => X i.succ) (fun i => hX _) hind'
    have hs : ∀ ω, ∑ s, X s ω = X 0 ω + ∑ i : Fin M, X i.succ ω := fun ω => Fin.sum_univ_succ _
    have hi : IndepFun (∑ j ∈ Finset.univ.map (Fin.succEmb M), X j) (X 0) P :=
      hind.indepFun_finsetSum_of_notMem hX (by simp [Fin.succ_ne_zero])
    have hsum : (∑ j ∈ Finset.univ.map (Fin.succEmb M), X j) = fun ω => ∑ i : Fin M, X i.succ ω := by
      ext ω
      rw [Finset.sum_apply, Finset.sum_map]
      rfl
    rw [hsum] at hi
    have hm : Measurable (fun ω => ∑ i : Fin M, X i.succ ω) :=
      Finset.measurable_fun_sum _ (fun i _ => hX _)
    have key := hi.symm.map_add_eq_map_conv_map₀ (hX 0).aemeasurable hm.aemeasurable
    simp only [List.ofFn_succ, convN]
    rw [← ih']
    simp_rw [hs]
    exact key

end GwPaper.Ct
