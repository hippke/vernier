-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxPipeAcc
import GwPaper.YxThinLaw
import GwPaper.YwRotTV

/-!
# Yx: the null acceptance of the pipeline, exactly (package)

On fair independent signs the pipeline accepts with probability EXACTLY `combAcc thrOr (const α₀)`,
`α₀ = boolNull Bc`: thinned fair signs are `K · 2n` independent fair bits, the sign rotation keeps fair bits fair, so
every copy decision is an independent coin with the null acceptance of `Bc`.

Proof plan. `expect nullLaw (accR pipe ∘ bBits) = expect nullLaw (thinAvg G)` (`yx_pipe_acc`, `Finset.sum_congr`), with
`nullLaw = prodLaw (fun _ => 0)` (`nullLaw`, `rfl`): `yx_thinAvg_law` and `yx_thinLaw_zero` give
`∑_v copyLaw 0 v · G v`; `copyLaw` is `∏_k nullLaw (v k)`; `yx_combAcc_expect` (`X = CIdx m → Bool`,
`Q k = nullLaw`, masses `1` by `yo_prodLaw_sum`) gives `combAcc thrOr (k ↦ expect nullLaw (rotAvg ..))`, and
`yw_rot_null` turns each into `expect nullLaw (accR Bc ∘ bBits) = boolNull Bc` (`boolNull`, `rfl`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

theorem yx_pipe_null (m q S R T r : ℕ) (hm : 1 ≤ m) (hK : S ^ 3 * R ≤ 2 ^ q) (Bc : RCirc) (hB : Bc.N = 2 * m ^ 3) :
    expect (nullLaw (ι := CIdx m)) (fun x => accR (yxPipe m q S R T r Bc) (bBits x)) =
      combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T) (fun _ => boolNull (m := m) Bc) := by
  have hfun : (fun x => accR (yxPipe m q S R T r Bc) (bBits x)) =
      thinAvg m q (S ^ 3 * R) (fun v => combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
        (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k))) := by
    funext x
    exact yx_pipe_acc m q S R T r hm hK Bc hB x
  have hn : (nullLaw (ι := CIdx m) : (CIdx m → Bool) → ℝ) = prodLaw (fun _ : CIdx m => (0 : ℝ)) := rfl
  rw [hfun, hn, yx_thinAvg_law m q (S ^ 3 * R) hK (fun _ : CIdx m => (0 : ℝ))]
  have hz : ∀ v : Fin (S ^ 3 * R) → CIdx m → Bool,
      thinLaw m q (S ^ 3 * R) (fun _ : CIdx m => (0 : ℝ)) v * combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
        (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k)) =
      (∏ k, nullLaw (v k)) * combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T)
        (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)) (v k)) := by
    intro v
    rw [yx_thinLaw_zero]
    rfl
  refine (Finset.sum_congr rfl (fun v _ => hz v)).trans ?_
  refine (yx_combAcc_expect (K := S ^ 3 * R) (X := CIdx m → Bool) (thrOr (S ^ 3) R T) (fun _ => nullLaw)
    (fun _ => yo_prodLaw_sum (fun _ : CIdx m => (0 : ℝ)))
    (fun k => rotAvg m (guessOff S R k) 1 r (fun w => accR Bc (bBits w)))).trans ?_
  congr 1
  funext k
  exact yw_rot_null m (guessOff S R k) 1 r (fun w => accR Bc (bBits w))

end GwPaper.Yw
