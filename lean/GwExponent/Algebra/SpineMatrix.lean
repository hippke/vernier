-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineCore
import GwExponent.Algebra.GoodTail

/-!
# One level of the train: transfer matrix, contraction and frame (package `SpineMatrix`)

`b^(t) = M_t^T b^(t-1)`, `‖b^(t)‖² ≤ ‖M_t‖_F² ‖b^(t-1)‖²`, and `E_θ ‖M_t(μ_θ)‖_F² ≤ K s` from the frame bound
`FrameBound μ b K` on the block of length `b` (MLS Lemma 4.1 proof: "By (F) with k = |X_t| >= 8:
E ||M_t||_F^2 = sum_{k,k'} E <phi_{k k'}, mu^(⊗X_t)>^2 <= C_0 h^(2|X_t|) r_t / N"). Also the first level
(`E_θ ‖b^(0)‖² ≤ K s`). This is the left-canonical train read as a contractive representation along its chain:
`M_t(y)` plays the role of `op y` of a contractive `LinRep` (cf. `MatrixFrame.frob_pow8_frame`), with the block
of length `b` in place of the block of eight letters.

Proof plan.
* `bvec_step`: `tEval_append` on `ψ' k'`, `onz_proj_append` (with `F = ψ' k'`) inside, then
  `Finset.sum_comm`/`Finset.mul_sum` to factor `∑_u ψ_k(u) ∏ y(u)` (= `bvec ψ y k`) and `∑_v φ ∏ y(v)`
  (= `coreM … k k'`).
* `nsq_bvec_step`: `bvec ψ' y = (coreM …)ᵀ.mulVec (bvec ψ y)` (`Matrix.mulVec`, `dotProduct`, `Matrix.transpose_apply`),
  `nsq_mulVec_le_frob` (GoodTail) and `frob Aᵀ = frob A` (`Finset.sum_comm`).
* `frame_coreM`: `frob (coreM …) = ∑_{k,k'} tEval (coreT … k k') (μ θ)²`; `eθ` is additive (as in MatrixFrame's
  private `mf_eθ_sum`); `FrameBound` entrywise (`tEval` is the sum in `FrameBound` by `rfl`); `core_budget`.
* `frame_bvec`: same with `nsq (bvec ψ y) = ∑_k tEval (ψ k) y²` and `tNormSq_le_one_of_onz`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `eθ` is additive over finite sums (the same fact as `mf_eθ_sum` in `MatrixFrame`, which is private there). -/
private theorem sm_eθ_sum {β : Type*} (s : Finset β) (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, eθ (f i) := by
  simp only [eθ]
  rw [Finset.sum_comm, Finset.sum_div]

theorem bvec_step {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ)
    (ψ' : Fin s → (Fin (a + b) → ι) → ℝ)
    (hrep : ∀ k', ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, ψ' k' (Fin.append u v) = ∑ k, ψ k u * R k v)
    (y : ι → ℝ) (k' : Fin s) :
    bvec ψ' y k' = ∑ k, bvec ψ y k * coreM ψ ψ' y k k' := by
  -- the projection identity `onz_proj_append`: ψ'_{k'}(u ++ v) = ∑_k ψ_k(u) φ_{k k'}(v)
  have h1 : ∀ u v, ψ' k' (Fin.append u v) = ∑ k, ψ k u * coreT ψ ψ' k k' v :=
    fun u v => onz_proj_append hψ (ψ' k') (hrep k') u v
  calc bvec ψ' y k'
      = ∑ u : Fin a → ι, ∑ v : Fin b → ι,
          (∑ k, ψ k u * coreT ψ ψ' k k' v) * ((∏ i, y (u i)) * ∏ i, y (v i)) := by
        unfold bvec
        rw [tEval_append]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [h1]
    _ = ∑ k, ∑ u : Fin a → ι, ∑ v : Fin b → ι,
          (ψ k u * ∏ i, y (u i)) * (coreT ψ ψ' k k' v * ∏ i, y (v i)) := by
        simp only [Finset.sum_mul]
        exact (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans Finset.sum_comm |>.trans
          (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)
    _ = ∑ k, bvec ψ y k * coreM ψ ψ' y k k' := by
        unfold bvec coreM tEval
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]

theorem nsq_bvec_step {a b s : ℕ} {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ)
    (ψ' : Fin s → (Fin (a + b) → ι) → ℝ)
    (hrep : ∀ k', ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ u v, ψ' k' (Fin.append u v) = ∑ k, ψ k u * R k v)
    (y : ι → ℝ) :
    nsq (bvec ψ' y) ≤ frob (coreM ψ ψ' y) * nsq (bvec ψ y) := by
  -- the coefficient vector of the next level is the core matrix applied to the current one
  have hb : bvec ψ' y = (coreM ψ ψ' y).transpose.mulVec (bvec ψ y) := by
    funext k'
    rw [bvec_step hψ ψ' hrep y k']
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the Frobenius norm is invariant under transposition
  have hfrob : frob (coreM ψ ψ' y).transpose = frob (coreM ψ ψ' y) := by
    simp only [frob, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [hb]
  calc nsq ((coreM ψ ψ' y).transpose.mulVec (bvec ψ y))
      ≤ frob (coreM ψ ψ' y).transpose * nsq (bvec ψ y) := nsq_mulVec_le_frob _ _
    _ = frob (coreM ψ ψ' y) * nsq (bvec ψ y) := by rw [hfrob]

theorem frame_coreM (μ : Θ → ι → ℝ) {a b s : ℕ} {K : ℝ} (hK : FrameBound μ b K) (hK0 : 0 ≤ K)
    {ψ : Fin s → (Fin a → ι) → ℝ} (hψ : IsONZ ψ) {ψ' : Fin s → (Fin (a + b) → ι) → ℝ} (hψ' : IsONZ ψ') :
    eθ (fun θ => frob (coreM ψ ψ' (μ θ))) ≤ K * s := by
  -- `frob` of the core matrix is the sum of the squared entries `tEval (coreT ψ ψ' k k') (μ θ)`
  have hfun : (fun θ => frob (coreM ψ ψ' (μ θ)))
      = fun θ => ∑ k, ∑ k', tEval (coreT ψ ψ' k k') (μ θ) ^ 2 := funext fun _ => rfl
  calc eθ (fun θ => frob (coreM ψ ψ' (μ θ)))
      = ∑ k, ∑ k', eθ (fun θ => tEval (coreT ψ ψ' k k') (μ θ) ^ 2) := by
        rw [hfun, sm_eθ_sum]
        exact Finset.sum_congr rfl fun k _ => sm_eθ_sum _ _
    _ ≤ ∑ k, ∑ k', K * tNormSq (coreT ψ ψ' k k') :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hK (coreT ψ ψ' k k')
    _ = K * ∑ k, ∑ k', tNormSq (coreT ψ ψ' k k') := by
        simp only [Finset.mul_sum]
    _ ≤ K * s := mul_le_mul_of_nonneg_left (core_budget hψ hψ') hK0

theorem frame_bvec (μ : Θ → ι → ℝ) {n s : ℕ} {K : ℝ} (hK : FrameBound μ n K) (hK0 : 0 ≤ K)
    {ψ : Fin s → (Fin n → ι) → ℝ} (hψ : IsONZ ψ) :
    eθ (fun θ => nsq (bvec ψ (μ θ))) ≤ K * s := by
  calc eθ (fun θ => nsq (bvec ψ (μ θ)))
      = eθ (fun θ => ∑ k, tEval (ψ k) (μ θ) ^ 2) := rfl
    _ = ∑ k, eθ (fun θ => tEval (ψ k) (μ θ) ^ 2) := sm_eθ_sum _ _
    _ ≤ ∑ k : Fin s, K * tNormSq (ψ k) := Finset.sum_le_sum fun k _ => hK (ψ k)
    _ ≤ ∑ _k : Fin s, K := Finset.sum_le_sum fun k _ =>
        (mul_le_mul_of_nonneg_left (tNormSq_le_one_of_onz hψ k) hK0).trans_eq (mul_one K)
    _ = K * s := by simp [mul_comm]

end GwExponent.Algebra
