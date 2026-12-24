-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CaFinDiff

/-!
# Ca: the difference-quotient jet converges pointwise to the jet of a C² path

**Plan.** `ca_iterDiff_tendsto` with `n = 1`, `v = fun _ => e_k` (subsets of `Fin 1`: `∅`, `{0}`;
`Finset.univ` of `Finset (Fin 1)` by `decide`/`simp [Finset.powerset]`) and with `n = 2`, `v = ![e_k, e_l]`
(four subsets; `Fin.sum_univ_two`), `x = 0`; `ContDiff ℝ 2 → ContDiff ℝ 1` (`ContDiff.of_le`). For the jet: the
coordinate path `θ ↦ X θ ω i` is `C²` (`(ContDiff.comp (contDiff_apply ..) (hsm ω))`); unfold `caJetQ`, `jetVec`,
`jetOrd`, `jetDirs` by cases on `p.2`; for order 0 the sequence is constant
(`iteratedFDeriv_zero_apply`). About 80 lines.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

theorem ca_diff1 (g : Θ → ℝ) (hg : ContDiff ℝ 2 g) (k : Fin 3) :
    Tendsto (fun h : ℝ => (g (h • Pi.single k 1) - g 0) / h) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ 1 g 0 (fun _ => Pi.single k 1))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hs : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hmain := ca_iterDiff_tendsto 1 g hg1 0 (fun _ => Pi.single k 1)
  refine Tendsto.congr (fun h => ?_) hmain
  rw [hs, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
    smul_zero, zero_add, pow_one, pow_zero, Nat.sub_zero, Nat.sub_self, one_mul, neg_one_mul]
  ring

theorem ca_diff2 (g : Θ → ℝ) (hg : ContDiff ℝ 2 g) (k l : Fin 3) :
    Tendsto (fun h : ℝ => (g (h • Pi.single k 1 + h • Pi.single l 1) - g (h • Pi.single k 1) -
        g (h • Pi.single l 1) + g 0) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedFDeriv ℝ 2 g 0 ![Pi.single k 1, Pi.single l 1])) := by
  have hs : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hmain := ca_iterDiff_tendsto 2 g hg 0 ![Pi.single k 1, Pi.single l 1]
  refine Tendsto.congr (fun h => ?_) hmain
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [smul_add, Finset.card_insert_of_notMem]
  ring_nf

theorem ca_jetQ_tendsto {Ω : Type*} {X : Θ → Ω → V4} (hsm : ∀ ω, ContDiff ℝ 2 (fun θ => X θ ω))
    (ω : Ω) (p : JetIdx) :
    Tendsto (fun h : ℝ => caJetQ X h ω p) (𝓝[≠] 0) (𝓝 (jetVec X ω p)) := by
  obtain ⟨c, a⟩ := p
  have hg : ContDiff ℝ 2 (fun θ => X θ ω c) := (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) c).comp (hsm ω)
  cases a with
  | inl u =>
    have e1 : jetVec X ω (c, Sum.inl u) = X 0 ω c := iteratedFDeriv_zero_apply _
    have hc : ∀ h : ℝ, caJetQ X h ω (c, Sum.inl u) = X 0 ω c := fun h => rfl
    simp only [hc]
    rw [e1]
    exact tendsto_const_nhds
  | inr b =>
    cases b with
    | inl k =>
      have e1 : jetVec X ω (c, Sum.inr (Sum.inl k)) =
          iteratedFDeriv ℝ 1 (fun θ => X θ ω c) 0 (fun _ => Pi.single k 1) := rfl
      rw [e1]
      exact ca_diff1 (fun θ => X θ ω c) hg k
    | inr kl =>
      obtain ⟨k, l⟩ := kl
      have e1 : jetVec X ω (c, Sum.inr (Sum.inr (k, l))) =
          iteratedFDeriv ℝ 2 (fun θ => X θ ω c) 0 ![Pi.single k 1, Pi.single l 1] := rfl
      rw [e1]
      exact ca_diff2 (fun θ => X θ ω c) hg k l

end GwPaper.Cr
