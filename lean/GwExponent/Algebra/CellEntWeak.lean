-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellEntInfo
import GwExponent.Algebra.CellEntBlocks

/-!
# The weak-block lemma with the null entropy (package `CellEntWeak`)

Source: CELL.md Lemma 4.1 (`κ ≤ C_ST(Λ H₀(T) + Σ v_c²)`), gap form with the constants of `Streaming.weak_block`.

`cell_weak_block_ent`: same hypotheses as `weak_block`; conclusion
  `(mixture gap of g ∘ H)² ≤ 4 Λ H₀(H) + 100 Σ_b v_b²`.
Since `H₀(H) ≤ log |T|` (`cell_nullEnt_le_log`) this strengthens `weak_block`.

Proof plan. Copy `weak_block_aux_body` (Streaming/WeakBlock.lean lines 352-438) with the public copies of
`CellEntBlocks`, replacing `info_bound H` by `cell_info_ent H` and `Real.log (Fintype.card T)` by `nullEnt H` throughout
(`hI2`, `hfin`, `hKL`, `hfin3`); `0 ≤ nullEnt H` (`cell_nullEnt_nonneg`) replaces nonnegativity of the log.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The fair law is strictly positive on every input (copy of the private `nullLaw_pos`). -/
private lemma cw_nullLaw_pos (x : ι → Bool) : 0 < nullLaw x := by
  have h : nullLaw x = ∏ _j : ι, (1 / 2 : ℝ) := by simp [nullLaw, prodLaw]
  rw [h]
  exact Finset.prod_pos (fun _ _ => by norm_num)

/-- Weak-block lemma with the null entropy `H₀(H)` in place of `log |T|`: the proof of
`weak_block_aux_body` with `info_bound` replaced by `cell_info_ent` and the final `log |T|`
replaced by `nullEnt H`. -/
theorem cell_weak_block_ent {κ Θ T : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ] [Nonempty Θ]
    [Fintype T] [DecidableEq T] (blk : ι → κ) (H : (ι → Bool) → T) (hH : RectTranscript blk H)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) (g : T → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    (mixExpect μ (fun x => g (H x)) - expect nullLaw (fun x => g (H x))) ^ 2 ≤
      4 * Λ * nullEnt H + 100 * ∑ b, v b ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hp0 : ∀ t, 0 ≤ tLaw nullLaw H t := fun t =>
    Finset.sum_nonneg fun x _ => (cw_nullLaw_pos x).le
  have hq0 : ∀ θ t, 0 ≤ tLaw (prodLaw (μ θ)) H t := fun θ t =>
    cell_tLaw_nonneg H (μ θ) (hμ θ) t
  have hpq : ∀ θ t, tLaw (prodLaw (μ θ)) H t = 0 → tLaw nullLaw H t = 0 := fun θ t h =>
    cell_tLaw_abs_cont H (μ θ) (hμ θ) t h
  have hd : ∀ θ, (expect (prodLaw (μ θ)) (fun x => g (H x)) -
      expect nullLaw (fun x => g (H x))) ^ 2 ≤
      klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) / 2 := by
    intro θ
    simp only [cell_expect_comp]
    exact cell_diff_sq_le _ _ _ hp0 (hq0 θ) (hpq θ) (cell_tLaw_null_sum H) (cell_tLaw_sum H (μ θ)) hg
  have hmix : mixExpect μ (fun x => g (H x)) - expect nullLaw (fun x => g (H x)) =
      (∑ θ, (expect (prodLaw (μ θ)) (fun x => g (H x)) -
        expect nullLaw (fun x => g (H x)))) / (Fintype.card Θ : ℝ) := by
    unfold mixExpect
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hV : 0 ≤ ∑ b, v b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  -- label-averaged reverse divergence
  have hKL : ∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) ≤
      (Fintype.card Θ : ℝ) * (8 * Λ * nullEnt H + 116 * ∑ b, v b ^ 2) := by
    have hkey : ∀ t, ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2 ≤
        (Fintype.card Θ : ℝ) * (Λ * ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2) :=
      fun t => cell_block_energy blk μ hΛ (fun j => condE0 H (fun x => sgn (x j)) t)
    have e3 : ∑ θ, ∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) =
        ∑ t, tLaw nullLaw H t * (4 * ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
          μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ t, tLaw nullLaw H t * (4 * ∑ θ, ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
        μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) ≤
        ∑ t, tLaw nullLaw H t * (4 * ((Fintype.card Θ : ℝ) * (Λ *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2))) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (by linarith [hkey t]) (hp0 t)
    have hI : ∑ t, tLaw nullLaw H t * (4 * ((Fintype.card Θ : ℝ) * (Λ *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2))) =
        (4 * (Fintype.card Θ : ℝ) * Λ) * ∑ t, tLaw nullLaw H t *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hI2 : (4 * (Fintype.card Θ : ℝ) * Λ) * ∑ t, tLaw nullLaw H t *
          ∑ j, condE0 H (fun x => sgn (x j)) t ^ 2 ≤
        (4 * (Fintype.card Θ : ℝ) * Λ) * (2 * nullEnt H) :=
      mul_le_mul_of_nonneg_left (cell_info_ent H)
        (mul_nonneg (mul_nonneg (by norm_num) hN.le) hΛ0)
    have hsumKL : ∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) ≤
        ∑ θ, (∑ t, tLaw nullLaw H t * (4 * ∑ b, (∑ j ∈ univ.filter (fun j => blk j = b),
          μ θ j * condE0 H (fun x => sgn (x j)) t) ^ 2) + 116 * ∑ b, v b ^ 2) :=
      Finset.sum_le_sum fun θ _ => cell_kl_blocks_le blk H hH (μ θ) (hμ θ) v (hv θ) hv1
    rw [Finset.sum_add_distrib, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumKL
    have hfin : (4 * (Fintype.card Θ : ℝ) * Λ) * (2 * nullEnt H) =
        (Fintype.card Θ : ℝ) * (8 * Λ * nullEnt H) := by ring
    nlinarith [hsumKL, hA, hI, hI2, hfin]
  -- Jensen over the labels and Pinsker for each label
  have hfin1 : ((∑ θ, (expect (prodLaw (μ θ)) (fun x => g (H x)) -
        expect nullLaw (fun x => g (H x)))) / (Fintype.card Θ : ℝ)) ^ 2 ≤
      (∑ θ, (expect (prodLaw (μ θ)) (fun x => g (H x)) -
        expect nullLaw (fun x => g (H x))) ^ 2) / (Fintype.card Θ : ℝ) :=
    cell_avg_sq_le (fun θ => expect (prodLaw (μ θ)) (fun x => g (H x)) -
      expect nullLaw (fun x => g (H x)))
  have hfin2 : (∑ θ, (expect (prodLaw (μ θ)) (fun x => g (H x)) -
        expect nullLaw (fun x => g (H x))) ^ 2) / (Fintype.card Θ : ℝ) ≤
      (∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) / 2) / (Fintype.card Θ : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => hd θ) hN.le
  have hfin3 : (∑ θ, klFin (tLaw nullLaw H) (tLaw (prodLaw (μ θ)) H) / 2) /
      (Fintype.card Θ : ℝ) ≤ 4 * Λ * nullEnt H + 58 * ∑ b, v b ^ 2 := by
    rw [div_le_iff₀ hN, ← Finset.sum_div]
    nlinarith [hKL]
  rw [hmix]
  nlinarith [hfin1, hfin2, hfin3, hV]

end GwExponent.Algebra
