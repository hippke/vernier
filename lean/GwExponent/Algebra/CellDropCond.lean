-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDropCore
import GwExponent.Algebra.CellSplit
import GwExponent.Algebra.CellTV

/-!
# The dropping lemma, conditional form (package `CellDropCond`)

Source: CELL.md Thm 5.1, in the form needed by the hybrid step of Thm 6.1 ("condition on x_{-b} … Thm 5.1 with Y_c =
the fixed rest of column c"). All data may depend on the bits outside `B`; every hypothesis is required only for each
fixed value `z` of those bits (`condIn B z x` = `z` outside `B`, `x` on `B`).

`cell_drop_cond`: if for every `z` the sections `I(condIn B z ·)` and `leaf a (condIn B z ·)` are cell-rectangle
partitions of `B`, `leaf a (condIn B z ·)` takes at most `N₂` values, and every residual section has `InjBound … ρ`,
then for `|μ| ≤ 1`
  `tvFin (lawAug P I g leaf) (lawRes P I s leaf) ≤ (1/2) ρ |α| √(|Ι| N₂) (∏_{j∈B} (1 + μ_j²))^{1/2}`,  `P = prodLaw μ`.

This is stronger than the notes' Thm 5.1: the later protocol only has to be a rectangle protocol over the cells *for each
fixed outside input*, and `N₂` counts leaves for each fixed outside input (see `cell_drop_cols` for the notes' form).

Proof plan. For each `t`, `cell_expect_split B μ` applied to the integrands of `lawAug t` and `lawRes t` writes both laws
as mixtures `Σ_z w_z · law_z(t)` with `w_z = prodLaw (restrictMean μ (univ \ B)) z ≥ 0` (`cell_prodLaw_nonneg`;
`|restrictMean μ _ j| ≤ 1`), `Σ_z w_z = 1` (`cell_sum_prodLaw`), and `law_z` the laws of the sections under
`prodLaw (restrictMean μ B)`. `cell_tvFin_mix_le`, then `cell_drop_core` for each `z` with the sections
(`cell_condIn_dep` gives the `CellDep B` hypotheses; the remainder of the sections is the section of the remainder),
and `∏_{j∈B} (1 + (restrictMean μ B j)²) = ∏_{j∈B} (1 + μ_j²)` (`Finset.prod_congr`, `if_pos`). Finally `Σ_z w_z · C = C`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Mixture form of the augmented law: `lawAug (prodLaw μ)` at `t` is `Σ_z w_z` times the law of the sections
`condIn B z ·` under `prodLaw (restrictMean μ B)`, with `w_z = prodLaw (restrictMean μ (univ \ B)) z`. -/
private lemma cell_lawAug_mix (B : Finset ι) (μ : ι → ℝ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [DecidableEq Lf] (I : (ι → Bool) → Ι) (g : (ι → Bool) → α)
    (leaf : α → (ι → Bool) → Lf) (t : Ι × α × Lf) :
    lawAug (prodLaw μ) I g leaf t = ∑ z, prodLaw (restrictMean μ (univ \ B)) z *
      lawAug (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun x => g (condIn B z x))
        (fun a x => leaf a (condIn B z x)) t := by
  have h := cell_expect_split B μ
    (fun x => if I x = t.1 ∧ g x = t.2.1 ∧ leaf t.2.1 x = t.2.2 then (1 : ℝ) else 0)
  unfold GwExponent.Streaming.expect at h
  unfold lawAug
  rw [h]

/-- Mixture form of the resampled law: `lawRes (prodLaw μ)` at `t` is `Σ_z w_z` times the law of the sections under
`prodLaw (restrictMean μ B)`. -/
private lemma cell_lawRes_mix (B : Finset ι) (μ : ι → ℝ) {α Ι Lf : Type*} [DecidableEq Ι] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (s : α → (ι → Bool) → ℝ) (leaf : α → (ι → Bool) → Lf) (t : Ι × α × Lf) :
    lawRes (prodLaw μ) I s leaf t = ∑ z, prodLaw (restrictMean μ (univ \ B)) z *
      lawRes (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun a x => s a (condIn B z x))
        (fun a x => leaf a (condIn B z x)) t := by
  have h := cell_expect_split B μ
    (fun x => if I x = t.1 ∧ leaf t.2.1 x = t.2.2 then s t.2.1 x else 0)
  unfold GwExponent.Streaming.expect at h
  unfold lawRes
  rw [h]

omit [Fintype κ] in
/-- A section of a rectangle transcript, conditioned on the bits outside `B`, is a cell-rectangle partition of `B`
as soon as it is rectangular. -/
private lemma cell_condIn_partition (B : Finset ι) (col : ι → κ) {Ι : Type*} (I : (ι → Bool) → Ι) (z : ι → Bool)
    (h : RectTranscript col (fun x => I (condIn B z x))) :
    CellPartition B col (fun x => I (condIn B z x)) := by
  unfold CellPartition
  exact ⟨cell_condIn_dep B I z, h⟩

theorem cell_drop_cond [Nonempty κ] (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : ∀ z, RectTranscript col (fun x => I (condIn B z x)))
    (g : (ι → Bool) → α) (leaf : α → (ι → Bool) → Lf)
    (hleaf : ∀ a z, RectTranscript col (fun x => leaf a (condIn B z x))) (N₂ : ℕ)
    (hN₂ : ∀ a z, (univ.image (fun x => leaf a (condIn B z x))).card ≤ N₂) (s : α → (ι → Bool) → ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a z, InjBound B col (fun x => cellResid g s a (condIn B z x)) ρ)
    (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) :
    tvFin (lawAug (prodLaw μ) I g leaf) (lawRes (prodLaw μ) I s leaf) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * N₂) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
  -- The outside weights are nonnegative and sum to one.
  have hμC : ∀ j, |restrictMean μ (univ \ B) j| ≤ 1 := by
    intro j
    unfold restrictMean
    split_ifs
    · exact hμ j
    · simp
  have hw : ∀ z, 0 ≤ prodLaw (restrictMean μ (univ \ B)) z :=
    fun z => cell_prodLaw_nonneg _ hμC z
  -- Each section is a cell-rectangle setting of `cell_drop_core` (with `μ` restricted to `B`).
  have hdrop : ∀ z, tvFin
      (lawAug (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun x => g (condIn B z x))
        (fun a x => leaf a (condIn B z x)))
      (lawRes (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun a x => s a (condIn B z x))
        (fun a x => leaf a (condIn B z x))) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * N₂) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
    intro z
    have h := cell_drop_core B col (fun x => I (condIn B z x)) (cell_condIn_partition B col I z (hI z))
      (fun x => g (condIn B z x)) (cell_condIn_dep B g z)
      (fun a x => leaf a (condIn B z x)) (fun a => cell_condIn_partition B col (leaf a) z (hleaf a z)) N₂
      (fun a => hN₂ a z) (fun a x => s a (condIn B z x)) (fun a => cell_condIn_dep B (s a) z) hρ0
      (fun a => hρ a z) (restrictMean μ B)
    have hprod : ∏ j ∈ B, (1 + restrictMean μ B j ^ 2) = ∏ j ∈ B, (1 + μ j ^ 2) :=
      Finset.prod_congr rfl (fun j hj => by simp [restrictMean, hj])
    rw [hprod] at h
    exact h
  -- Mix the two laws over the outside bits, apply the mixture bound, and use `Σ_z w_z = 1`.
  have e1 : lawAug (prodLaw μ) I g leaf = fun t => ∑ z, prodLaw (restrictMean μ (univ \ B)) z *
      lawAug (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun x => g (condIn B z x))
        (fun a x => leaf a (condIn B z x)) t :=
    funext (cell_lawAug_mix B μ I g leaf)
  have e2 : lawRes (prodLaw μ) I s leaf = fun t => ∑ z, prodLaw (restrictMean μ (univ \ B)) z *
      lawRes (prodLaw (restrictMean μ B)) (fun x => I (condIn B z x)) (fun a x => s a (condIn B z x))
        (fun a x => leaf a (condIn B z x)) t :=
    funext (cell_lawRes_mix B μ I s leaf)
  rw [e1, e2]
  refine (cell_tvFin_mix_le _ hw _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hdrop z) (hw z))) ?_
  rw [← Finset.sum_mul, cell_sum_prodLaw, one_mul]

end GwExponent.Algebra
