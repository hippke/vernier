-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulAbsorb
import GwExponent.Algebra.NuSymT

/-!
# One split term is feasible for the circuit's own spaces (package `EulTerm`, CONJS Thm 1' (iii)-(iv))

Source: CONJS.md Thm 1' (iii): with `(y_σ)` a level decomposition of `F` (on the first `k` rows),
`t_σ := M · y_σ ⊗ v ∈ V_σ` and `Sym(∑_σ t_σ) = M · Sym(F ⊗ v)`, cost `M · N · ‖v‖`.

Statement. `eul_term_decomp`: `LevelDecomp C hkl d F N`, `0 ≤ M` ⇒
`OwnDecomp C j d (M · Sym(F ⊗ v)) (M · N · ‖v‖)`.

Proof plan. From `hF` get `y`. Put `t σ := if σ ∈ headShapes j d k then fun z => M * tprod hkl (y σ) v z else 0`.
* `ownSpace`: unfold `ownSpace InSpan`. For `σ ∈ headShapes`, `(canonChain j σ).headD ∅ = iseg j k` (cases `σ`: `[]` forces
  `k = 0` and `iseg j 0 = ∅`; `k' :: _` gives `iseg j k'` with `k' = k`), `tail` as in `LevelMem`. Witness
  `Q h z := M * c h * v (tailW hkl z)` (`eul_rowsDep_tail`); the identity is `LevelMem`'s equation times `M * v (tailW z)`
  (`Finset.sum_mul`, `ring`). Otherwise `t = 0`, `Q = 0`.
* `Sym`: `∑_σ t σ = M · tprod hkl (∑_{σ ∈ headShapes} y σ) v` (`Finset.sum_ite_mem`/`sum_filter`, `eul_tprod_finsum_left`,
  `Finset.mul_sum`); `symT` commutes with the scalar (unfold); `eul_sym_absorb` with `Y = ∑ y σ` and `hF`'s
  `F = symT (∑ y σ)` (`funext`).
* cost: `nu_tNorm_smul`, `eul_tNorm_tprod`, `Finset.sum_filter`, `Finset.sum_mul`, `hF`'s cost bound, `M ≥ 0`, `‖v‖ ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The chain of initial segments has head `iseg j (σ.headD 0)` (for `σ = []` both sides are `∅`). -/
private theorem eul_canonChain_headD (j : ℕ) (σ : List ℕ) :
    (canonChain j σ).headD ∅ = iseg j (σ.headD 0) := by
  cases σ <;> simp [canonChain, iseg]

omit [Fintype ι] [DecidableEq ι] in
/-- Scalars pass through `symT`. -/
private theorem eul_symT_smul {j : ℕ} (a : ℝ) (T : (Fin j → ι) → ℝ) (w : Fin j → ι) :
    symT (fun w' => a * T w') w = a * symT T w := by
  unfold symT
  rw [← Finset.mul_sum, mul_div_assoc]

omit [DecidableEq ι] in
/-- Norms are nonnegative. -/
private theorem eul_tNorm_nonneg {j : ℕ} (T : (Fin j → ι) → ℝ) : 0 ≤ tNorm T := by
  unfold tNorm
  exact Real.sqrt_nonneg _

omit [DecidableEq ι] in
/-- The zero tensor has zero norm. -/
private theorem eul_tNorm_zero {j : ℕ} : tNorm (fun _ : Fin j → ι => (0 : ℝ)) = 0 := by
  unfold tNorm tNormSq
  simp

theorem eul_term_decomp (C : Circuit ι) {j k l d : ℕ} (hkl : k + l = j) {F : (Fin k → ι) → ℝ} {N : ℝ}
    (hF : LevelDecomp C hkl d F N) (v : (Fin l → ι) → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    OwnDecomp C j d (fun w => M * symT (tprod hkl F v) w) (M * N * tNorm v) := by
  obtain ⟨y, hy1, hy2, hy3⟩ := hF
  have hsub : headShapes j d k ⊆ shapes j d := Finset.filter_subset _ _
  refine ⟨fun σ => if σ ∈ headShapes j d k then (fun z => M * tprod hkl (y σ) v z) else (fun _ => 0), ?_, ?_, ?_⟩
  · -- ownSpace membership
    intro σ _
    dsimp only
    unfold ownSpace
    by_cases hσ : σ ∈ headShapes j d k
    · simp only [hσ, ↓reduceIte]
      have hA : (canonChain j σ).headD ∅ = iseg j k := by
        rw [eul_canonChain_headD, (Finset.mem_filter.mp hσ).2]
      rw [hA]
      obtain ⟨c, hc⟩ := hy1 σ hσ
      unfold InSpan
      refine ⟨fun h z => M * c h * v (tailW hkl z), fun h => eul_rowsDep_tail hkl (fun u => M * c h * v u), ?_⟩
      intro w
      simp only [tprod]
      rw [hc w, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    · simp only [hσ, ↓reduceIte]
      unfold InSpan
      refine ⟨fun _ _ => 0, fun _ => fun w w' _ => rfl, fun w => by simp⟩
  · -- Sym identity
    intro w
    dsimp only
    have hF' : F = symT (fun x' => ∑ σ ∈ headShapes j d k, y σ x') := funext hy2
    have hT : tprod hkl (fun x' => ∑ σ ∈ headShapes j d k, y σ x') v
        = fun z => ∑ σ ∈ headShapes j d k, tprod hkl (y σ) v z :=
      eul_tprod_finsum_left hkl _ y v
    have key : ∀ w' : Fin j → ι,
        ∑ σ ∈ shapes j d, (if σ ∈ headShapes j d k then (fun z => M * tprod hkl (y σ) v z)
          else (fun _ => (0 : ℝ))) w'
          = M * tprod hkl (fun x' => ∑ σ ∈ headShapes j d k, y σ x') v w' := by
      intro w'
      have hL : ∀ σ ∈ shapes j d, (if σ ∈ headShapes j d k then (fun z => M * tprod hkl (y σ) v z)
          else (fun _ => (0 : ℝ))) w'
          = if σ ∈ headShapes j d k then M * tprod hkl (y σ) v w' else 0 := by
        intro σ _
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl hL, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, hT]
      show _ = M * ∑ σ ∈ headShapes j d k, tprod hkl (y σ) v w'
      rw [Finset.mul_sum]
    rw [hF', eul_sym_absorb hkl _ v, ← eul_symT_smul]
    congr 1
    funext w'
    exact (key w').symm
  · -- cost
    dsimp only
    have h1 : ∀ σ ∈ shapes j d, tNorm (if σ ∈ headShapes j d k then (fun z => M * tprod hkl (y σ) v z)
        else (fun _ => (0 : ℝ)))
          = if σ ∈ headShapes j d k then M * tNorm (y σ) * tNorm v else 0 := by
      intro σ _
      by_cases h : σ ∈ headShapes j d k
      · simp only [h, ↓reduceIte]
        rw [nu_tNorm_smul, eul_tNorm_tprod, abs_of_nonneg hM]
        ring
      · simp only [h, ↓reduceIte]
        exact eul_tNorm_zero
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    calc ∑ σ ∈ headShapes j d k, M * tNorm (y σ) * tNorm v
        = (M * tNorm v) * ∑ σ ∈ headShapes j d k, tNorm (y σ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          ring
      _ ≤ (M * tNorm v) * N := mul_le_mul_of_nonneg_left hy3 (mul_nonneg hM (eul_tNorm_nonneg v))
      _ = M * N * tNorm v := by ring

end GwExponent.Algebra
