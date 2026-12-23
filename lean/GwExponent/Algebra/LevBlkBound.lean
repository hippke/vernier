-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevTensorCS
import GwExponent.Algebra.LevBlkEval
import GwExponent.Algebra.LevBlkParseval
import GwExponent.Algebra.LevTLevel

/-!
# Pointwise bound and frame budgets for block-Tucker tensors

Source: LEVELSET.md Thm 4.2 proof: `‖α_V‖² ≤ ∏_t ‖ε^(t)‖² ‖Ω‖_F²`, `E ‖ε^(t)‖² ≤ R_t Γ_t`,
`E ‖Ω‖_F² ≤ Γ_d dim(V)` (here `V = span{T}`, so the last budget is `Γ_d ‖T‖²`: "the last block costs its
Frobenius budget, not its span"); Lemma 1.2 (c) for the set-multilinear `b!` gain.

Statements (`IsBlockTucker T R q D`, pieces `OrthOrZero` and section-supported, `D` section-supported,
`D k = 0` when some `q t (k t) = 0`, `FrameBound μ b Kf`, `0 ≤ Kf`):
* `lev_blk_pointwise`: `bEval T y² ≤ (∏_t ∑_r tEval (q t r) y²) · ∑_k tEval (D k) y²` (any `y`; needs only the
  decomposition).
* `lev_blk_eθ_piece`: `E_θ ‖P_{U_t} m_θ‖² ≤ Kf / b! · R` (`tAlphaSq μ (q t)`).
* `lev_blk_eθ_core`: `E_θ ∑_k tEval (D k) (μ θ)² ≤ Kf / b! · bNormSq T`.

Plan. Pointwise: `lev_blk_eval` and `lev_tensor_cs` with `a t r = tEval (q t r) y`, `c k = tEval (D k) y`.
Frames: `frameSupp_of_sym μ ((frameBound_iff_on μ b Kf).1 hKf) χ (fun s => (t, s))` (injective:
`Prod.mk.inj_right`), `Fintype.card_fin`; `BlkSec χ t v` is `IsSecOn χ (fun s => (t, s)) v` by definition.
Pieces: `lev_eθ_tAlphaSq_le_supp`. Core: `lev_eθ_sum` over `k`, frame per `k` (`D k` supported on sections
of the free block), `∑_k tNormSq (D k) = bNormSq T` (`lev_blk_parseval`, `tNormSq`), `Finset.mul_sum`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

theorem lev_blk_pointwise {e b R : ℕ} {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ}
    {q : Fin e → Fin R → (Fin b → ι) → ℝ} {D : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hTk : IsBlockTucker T R q D) (y : ι → ℝ) :
    bEval T y ^ 2 ≤ (∏ t, ∑ r, tEval (q t r) y ^ 2) * ∑ k : Fin e → Fin R, tEval (D k) y ^ 2 := by
  rw [lev_blk_eval hTk y]
  exact lev_tensor_cs (fun t r => tEval (q t r) y) (fun k => tEval (D k) y)

theorem lev_blk_eθ_piece (μ : Θ → ι → ℝ) {e b R : ℕ} (χ : ι → Fin (e + 1) × Fin b)
    {q : Fin e → Fin R → (Fin b → ι) → ℝ} (hq : ∀ t, OrthOrZero (q t))
    (hqs : ∀ t r v, ¬ BlkSec χ t.castSucc v → q t r v = 0) {Kf : ℝ} (hKf : FrameBound μ b Kf)
    (hKf0 : 0 ≤ Kf) (t : Fin e) :
    eθ (tAlphaSq μ (q t)) ≤ Kf / (b.factorial : ℝ) * R := by
  -- frame bound for coefficients supported on the sections of block `t`
  have hF : FrameBoundSupp μ (Fin b) (IsSecOn χ (fun s : Fin b => (t.castSucc, s)))
      (Kf / (b.factorial : ℝ)) := by
    have h := frameSupp_of_sym μ ((frameBound_iff_on μ b Kf).1 hKf) χ
      (fun s : Fin b => (t.castSucc, s)) (fun s1 s2 h => by simpa using h)
    rwa [Fintype.card_fin] at h
  exact lev_eθ_tAlphaSq_le_supp μ (fun v => BlkSec χ t.castSucc v) hF
    (div_nonneg hKf0 (Nat.cast_nonneg _)) (hq t) (fun k w hw => hqs t k w hw)

theorem lev_blk_eθ_core (μ : Θ → ι → ℝ) {e b R : ℕ} (χ : ι → Fin (e + 1) × Fin b)
    {T : (Fin e → Fin b → ι) → (Fin b → ι) → ℝ}
    {q : Fin e → Fin R → (Fin b → ι) → ℝ} {D : (Fin e → Fin R) → (Fin b → ι) → ℝ}
    (hq : ∀ t, OrthOrZero (q t)) (hDs : ∀ k z, ¬ BlkSec χ (Fin.last e) z → D k z = 0)
    (hD : ∀ k, (∃ t, q t (k t) = 0) → D k = 0) (hTk : IsBlockTucker T R q D)
    {Kf : ℝ} (hKf : FrameBound μ b Kf) (hKf0 : 0 ≤ Kf) :
    eθ (fun θ => ∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2) ≤ Kf / (b.factorial : ℝ) * bNormSq T := by
  -- frame bound for the free block: coefficients supported on the sections of block `Fin.last e`
  have hF : FrameBoundSupp μ (Fin b) (IsSecOn χ (fun s : Fin b => (Fin.last e, s)))
      (Kf / (b.factorial : ℝ)) := by
    have h := frameSupp_of_sym μ ((frameBound_iff_on μ b Kf).1 hKf) χ
      (fun s : Fin b => (Fin.last e, s)) (fun s1 s2 h => by simpa using h)
    rwa [Fintype.card_fin] at h
  have hpar := lev_blk_parseval hq hD hTk
  calc eθ (fun θ => ∑ k : Fin e → Fin R, tEval (D k) (μ θ) ^ 2)
      = ∑ k : Fin e → Fin R, eθ (fun θ => tEval (D k) (μ θ) ^ 2) :=
        lev_eθ_sum univ (fun k θ => tEval (D k) (μ θ) ^ 2)
    _ ≤ ∑ k : Fin e → Fin R, Kf / (b.factorial : ℝ) * tNormSq (D k) := by
        apply Finset.sum_le_sum
        intro k _
        exact hF (D k) (fun z hz => hDs k z hz)
    _ = Kf / (b.factorial : ℝ) * bNormSq T := by
        rw [← Finset.mul_sum]
        exact congrArg (fun x => Kf / (b.factorial : ℝ) * x) hpar.symm

end GwExponent.Algebra
