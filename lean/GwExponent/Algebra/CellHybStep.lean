-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybLocal
import GwExponent.Algebra.CellCoinProd
import GwExponent.Algebra.CellDropCond
import GwExponent.Algebra.CellRectProd

/-!
# One hybrid step (package `CellHybStep`)

Source: CELL.md Thm 6.1 proof, step `E_{b-1} → E_b` (Thm 5.1 applied conditionally on the bits outside row `b`).

`cell_hyb_step`: for fixed coin tables `u` and any law `prodLaw μ` with `|μ| ≤ 1`,
  `|E_μ[hybAcc j u] - Σ_t hybW j t · E_μ[hybAcc (j+1) (u with row j's coin t)]| ≤ (1/2) ρ_j |α| √(|Ι| |Lf|) (∏_{i ∈ row j} (1 + μ_i²))^{1/2}`.

Proof plan. Put `σ x = hybStage j u x j`, `g1 x = msg j (σ x) x`, `I x = part j (σ x) x`, `s a x = hybKer j (σ x) a (I x)`,
`leaf a x = (hybForce j a u x K, T.leaf (hybForce j a u x K) x)` (values in `board × Lf`), `G (i, a, (σ', l)) = g σ' l`.
(1) `E_μ[hybAcc j u] = Σ_t lawAug t · G t` (`cell_hybStage_eq_force`; regroup by the transcript value).
(2) `Σ_t hybW j t · E_μ[hybAcc (j+1) (update u j t)] = Σ_t lawRes t · G t` (`cell_hybStage_succ_eq_force`,
`cell_hybStage_update`, `cell_hybForce_update`, `Finset.sum_comm`, `cell_hybW_marg`).
(3) `Σ lawAug = Σ lawRes = Σ_x P x` (`Σ_a s a x = 1` by `cell_hybKer_sum`), so `cell_abs_sum_sub_mul_le` bounds the
difference by `tvFin lawAug lawRes`.
(4) `cell_drop_cond` with `B = rowSet j`, `N₂ = |Lf|`: for fixed `z` the board `σ (condIn _ z x)` = `σ z`
(`cell_hybStage_condIn`) and the forced board are constant (`cell_hybForce_condIn`), so the sections are
`part j (σ z)` (rectangle by `hpart`, `cell_rect_merge`), `(const, T.leaf const)` (`cell_rect_pair`, `cell_rect_const`,
`hT.2`, at most `|Lf|` values: `Finset.card_image_le`, `Finset.card_le_univ` after projecting), and the residual section is
`cellRem (part j (σ z)) (msg j (σ z)) a` (`cell_hybKer_real`, `cell_msg_condIn`, `cell_part_condIn`, `cell_cellRem_dep`,
`cell_condIn_of_dep`), which has `InjBound … (ρ j)` by `hρ`. Cast `Fintype.card (board × Lf)` is not used: the bound uses
the per-`z` image count `≤ |Lf|`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
  {K : ℕ}

namespace TwoLayer

/-- Summing a transcript indicator `1[i0 = t.1 ∧ ℓ t.2.1 = t.2.2]·w t.2.1` against `H`: only the transcripts
`(i0, a, ℓ a)` survive, one for each `a`. -/
private lemma hyb_sum_tr {Ι' A L : Type*} [Fintype Ι'] [DecidableEq Ι'] [Fintype A] [DecidableEq A]
    [Fintype L] [DecidableEq L] (i0 : Ι') (ℓ : A → L) (w : A → ℝ) (H : Ι' × A × L → ℝ) :
    ∑ t : Ι' × A × L, (if i0 = t.1 ∧ ℓ t.2.1 = t.2.2 then w t.2.1 else 0) * H t =
      ∑ a, w a * H (i0, a, ℓ a) := by
  have hinj : Function.Injective (fun a : A => ((i0, a, ℓ a) : Ι' × A × L)) := by
    intro a b h
    exact (Prod.mk.inj (Prod.mk.inj h).2).1
  have hzero : ∀ t ∉ Set.range (fun a : A => ((i0, a, ℓ a) : Ι' × A × L)),
      (if i0 = t.1 ∧ ℓ t.2.1 = t.2.2 then w t.2.1 else 0) * H t = 0 := by
    rintro ⟨i, a, l⟩ hnot
    have hc : ¬ (i0 = i ∧ ℓ a = l) := by
      rintro ⟨h1, h2⟩
      subst h1
      subst h2
      exact hnot ⟨a, rfl⟩
    dsimp only
    rw [if_neg hc, zero_mul]
  exact (Fintype.sum_of_injective (fun a : A => ((i0, a, ℓ a) : Ι' × A × L)) hinj
    (fun a => w a * H (i0, a, ℓ a))
    (fun t => (if i0 = t.1 ∧ ℓ t.2.1 = t.2.2 then w t.2.1 else 0) * H t) hzero
    (fun a => by simp)).symm

/-- Summing the augmented transcript law against a test function: `Σ_t lawAug t · H t = Σ_x P x · H (I x, g x, leaf)`. -/
private lemma cell_lawAug_sum (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (gm : (ι → Bool) → α)
    (leaf : α → (ι → Bool) → Lf) (H : Ι × α × Lf → ℝ) :
    ∑ t, lawAug P I gm leaf t * H t = ∑ x, P x * H (I x, gm x, leaf (gm x) x) := by
  unfold lawAug
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have e1 : ∑ t : Ι × α × Lf, (if I x = t.1 ∧ gm x = t.2.1 ∧ leaf t.2.1 x = t.2.2 then (1 : ℝ) else 0) * H t =
      ∑ t : Ι × α × Lf, (if I x = t.1 ∧ leaf t.2.1 x = t.2.2 then (if gm x = t.2.1 then (1 : ℝ) else 0) else 0) * H t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : I x = t.1 <;> by_cases h2 : leaf t.2.1 x = t.2.2 <;> by_cases h3 : gm x = t.2.1 <;>
      simp [h1, h2, h3]
  rw [e1]
  refine (hyb_sum_tr (I x) (fun a => leaf a x) (fun a => if gm x = a then (1 : ℝ) else 0) H).trans ?_
  simp

/-- Summing the resampled transcript law against a test function:
`Σ_t lawRes t · H t = Σ_x P x · Σ_a s a x · H (I x, a, leaf a x)`. -/
private lemma cell_lawRes_sum (P : (ι → Bool) → ℝ) (I : (ι → Bool) → Ι) (s : α → (ι → Bool) → ℝ)
    (leaf : α → (ι → Bool) → Lf) (H : Ι × α × Lf → ℝ) :
    ∑ t, lawRes P I s leaf t * H t = ∑ x, P x * ∑ a, s a x * H (I x, a, leaf a x) := by
  unfold lawRes
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  exact hyb_sum_tr (I x) (fun a => leaf a x) (fun a => s a x) H

/-- Marginal of the coin of row `b` at a board `σ` and atom `i`: `Σ_t hybW t · F (t σ i) = Σ_a hybKer σ a i · F a`. -/
private lemma hyb_marg {Ι : Type*} [Fintype Ι] [DecidableEq Ι] (T : TwoLayer ι κ α Lf K)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) (b : Fin K) (σ : Fin K → Option α) (i : Ι)
    (F : α → ℝ) :
    ∑ t, T.hybW part b t * F (t σ i) = ∑ a, T.hybKer part b σ a i * F a := by
  have h1 : ∀ t : (Fin K → Option α) → Ι → α,
      F (t σ i) = ∑ a, (if t σ i = a then (1 : ℝ) else 0) * F a := by
    intro t
    simp
  calc ∑ t, T.hybW part b t * F (t σ i)
      = ∑ t, ∑ a, T.hybW part b t * ((if t σ i = a then (1 : ℝ) else 0) * F a) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, ← h1 t]
    _ = ∑ a, ∑ t, T.hybW part b t * ((if t σ i = a then (1 : ℝ) else 0) * F a) := Finset.sum_comm
    _ = ∑ a, T.hybKer part b σ a i * F a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← cell_hybW_marg T part b σ i a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring

/-- Cell-rectangle step: the hybrid step of Thm 6.1, the main theorem of this file. -/
theorem cell_hyb_step [Nonempty κ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) (ρ : Fin K → ℝ) (hρ0 : ∀ b, 0 ≤ ρ b)
    (hρ : ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) (ρ b))
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1)
    (μ : ι → ℝ) (hμ : ∀ i, |μ i| ≤ 1) (j : Fin K) (u : Fin K → (Fin K → Option α) → Ι → α) :
    |expect (prodLaw μ) (T.hybAcc part g j u) -
        ∑ t, T.hybW part j t * expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j t))| ≤
      1 / 2 * ρ j * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.sqrt (∏ i ∈ T.rowSet j, (1 + μ i ^ 2)) := by
  -- Abbreviations as generic functions with their defining equations.
  obtain ⟨σ, hσ⟩ : ∃ σ : (ι → Bool) → (Fin K → Option α), ∀ x, σ x = T.hybStage part j u x j :=
    ⟨fun x => T.hybStage part j u x j, fun x => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : (ι → Bool) → Ι, ∀ x, I x = part j (σ x) x :=
    ⟨fun x => part j (σ x) x, fun x => rfl⟩
  obtain ⟨gm, hgm⟩ : ∃ gm : (ι → Bool) → α, ∀ x, gm x = T.msg j (σ x) x :=
    ⟨fun x => T.msg j (σ x) x, fun x => rfl⟩
  obtain ⟨leaf, hleaf⟩ : ∃ leaf : α → (ι → Bool) → (Fin K → Option α) × Lf,
      ∀ a x, leaf a x = (T.hybForce part j a u x K, T.leaf (T.hybForce part j a u x K) x) :=
    ⟨fun a x => (T.hybForce part j a u x K, T.leaf (T.hybForce part j a u x K) x), fun a x => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : α → (ι → Bool) → ℝ, ∀ a x, s a x = T.hybKer part j (σ x) a (I x) :=
    ⟨fun a x => T.hybKer part j (σ x) a (I x), fun a x => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Ι × α × ((Fin K → Option α) × Lf) → ℝ, ∀ t, G t = g t.2.2.1 t.2.2.2 :=
    ⟨fun t => g t.2.2.1 t.2.2.2, fun t => rfl⟩
  -- (0) Bounds on the decision values.
  have hGb : ∀ t, 0 ≤ G t ∧ G t ≤ 1 := fun t => by rw [hG]; exact hg _ _
  -- Locality of the board before row `j` and of the rows' messages and partitions.
  have hσc : ∀ z x, σ (condIn (T.rowSet j) z x) = T.hybStage part j u z j := by
    intro z x
    rw [hσ]
    exact cell_hybStage_condIn T hT part (fun b σ => (hpart b σ).1) (j : ℕ) j u z x (j : ℕ) le_rfl
  have hIc : ∀ z x, I (condIn (T.rowSet j) z x) = part j (T.hybStage part j u z j) x := by
    intro z x
    rw [hI, hσc, cell_part_condIn T part (fun b σ => (hpart b σ).1) j _ z x]
  have hgc : ∀ z x, gm (condIn (T.rowSet j) z x) = T.msg j (T.hybStage part j u z j) x := by
    intro z x
    rw [hgm, hσc, cell_msg_condIn T hT j _ z x]
  have hsc : ∀ a z x, s a (condIn (T.rowSet j) z x) =
      T.hybKer part j (T.hybStage part j u z j) a (part j (T.hybStage part j u z j) x) := by
    intro a z x
    rw [hs, hσc, hIc]
  -- The forced run with row `j` forced to `gm x` is the hybrid board.
  have hAx : ∀ x, T.hybAcc part g j u x = G (I x, gm x, leaf (gm x) x) := by
    intro x
    simp only [TwoLayer.hybAcc, hG, hleaf, hgm, hσ]
    rw [cell_hybStage_eq_force T part j u x]
  -- Hybrid `j+1` with coin `c` at row `j` is the forced run with row `j` sending `c` at its atom.
  have hstage : ∀ c x, T.hybStage part ((j : ℕ) + 1) (Function.update u j c) x K =
      T.hybForce part j (c (T.hybStage part j u x j) (part j (T.hybStage part j u x j) x)) u x K := by
    intro c x
    rw [cell_hybStage_succ_eq_force T part j (Function.update u j c) x, cell_hybStage_update,
      Function.update_self, cell_hybForce_update]
  have hB : ∀ c, expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j c)) =
      ∑ x, prodLaw μ x * G (I x, c (σ x) (I x), leaf (c (σ x) (I x)) x) := by
    intro c
    unfold GwExponent.Streaming.expect
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [TwoLayer.hybAcc, hG, hleaf, hI, hσ]
    rw [hstage c x]
  -- The sum over coins of row `j`, with the forced run, is the resampled law.
  have hC : ∑ c, T.hybW part j c * expect (prodLaw μ) (T.hybAcc part g ((j : ℕ) + 1) (Function.update u j c)) =
      ∑ t, lawRes (prodLaw μ) I s leaf t * G t := by
    rw [cell_lawRes_sum (prodLaw μ) I s leaf G]
    simp only [hB]
    conv_lhs => simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ c, T.hybW part j c * (prodLaw μ x * G (I x, c (σ x) (I x), leaf (c (σ x) (I x)) x))
        = prodLaw μ x * ∑ c, T.hybW part j c * G (I x, c (σ x) (I x), leaf (c (σ x) (I x)) x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ = prodLaw μ x * ∑ a, T.hybKer part j (σ x) a (I x) * G (I x, a, leaf a x) := by
          congr 1
          exact hyb_marg T part j (σ x) (I x) (fun a => G (I x, a, leaf a x))
      _ = prodLaw μ x * ∑ a, s a x * G (I x, a, leaf a x) := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [hs]
  -- The augmented transcript law sums to the same mass as the resampled one.
  have hpq : ∑ t, lawAug (prodLaw μ) I gm leaf t = ∑ t, lawRes (prodLaw μ) I s leaf t := by
    have hL := cell_lawAug_sum (prodLaw μ) I gm leaf (fun _ => 1)
    have hR := cell_lawRes_sum (prodLaw μ) I s leaf (fun _ => 1)
    simp only [mul_one] at hL hR
    rw [hL, hR]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsum : ∑ a, s a x = 1 := by
      simp only [hs]
      exact T.cell_hybKer_sum part j (σ x) (I x)
    rw [hsum, mul_one]
  -- The rectangle hypotheses of `cell_drop_cond`.
  have hI_rect : ∀ z, RectTranscript T.col (fun x => I (condIn (T.rowSet j) z x)) := by
    intro z
    have e : (fun x => I (condIn (T.rowSet j) z x)) = fun x => part j (T.hybStage part j u z j) x :=
      funext fun x => hIc z x
    rw [e]
    exact (hpart j _).2
  have hleaf_rect : ∀ a z, RectTranscript T.col (fun x => leaf a (condIn (T.rowSet j) z x)) := by
    intro a z
    have e : (fun x => leaf a (condIn (T.rowSet j) z x)) =
        fun x => ((fun _ : ι → Bool => T.hybForce part j a u z K) x,
          (fun y => T.leaf (T.hybForce part j a u z K) (condIn (T.rowSet j) z y)) x) := by
      funext x
      rw [hleaf, cell_hybForce_condIn T hT part (fun b σ => (hpart b σ).1) j a u z x K]
    rw [e]
    exact cell_rect_pair T.col _ _ (cell_rect_const T.col _)
      (cell_rect_merge T.col _ (hT.2 _) (univ \ T.rowSet j) z)
  have hN : ∀ a z, (univ.image (fun x => leaf a (condIn (T.rowSet j) z x))).card ≤ Fintype.card Lf := by
    intro a z
    calc (univ.image (fun x => leaf a (condIn (T.rowSet j) z x))).card
        ≤ (univ : Finset Lf).card := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
          intro p hp q hq hpq
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
          have h1 : (leaf a (condIn (T.rowSet j) z x)).1 = (leaf a (condIn (T.rowSet j) z y)).1 := by
            rw [hleaf, hleaf, cell_hybForce_condIn T hT part (fun b σ => (hpart b σ).1) j a u z x K,
              cell_hybForce_condIn T hT part (fun b σ => (hpart b σ).1) j a u z y K]
          exact Prod.ext h1 hpq
      _ = Fintype.card Lf := Finset.card_univ
  have hρ_inj : ∀ a z, InjBound (T.rowSet j) T.col
      (fun x => cellResid gm s a (condIn (T.rowSet j) z x)) (ρ j) := by
    intro a z
    have e : (fun x => cellResid gm s a (condIn (T.rowSet j) z x)) =
        cellRem (part j (T.hybStage part j u z j)) (T.msg j (T.hybStage part j u z j)) a := by
      funext x
      simp only [cellResid, cellRem]
      rw [hgc, hsc, cell_hybKer_real]
    rw [e]
    exact hρ j _ a
  -- Dropping lemma and assembly.
  have hdrop := cell_drop_cond (T.rowSet j) T.col I hI_rect gm leaf hleaf_rect (Fintype.card Lf) hN s
    (hρ0 j) hρ_inj μ hμ
  have hsplit : ∑ t, lawAug (prodLaw μ) I gm leaf t * G t - ∑ t, lawRes (prodLaw μ) I s leaf t * G t =
      ∑ t, (lawAug (prodLaw μ) I gm leaf t - lawRes (prodLaw μ) I s leaf t) * G t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hmain := cell_abs_sum_sub_mul_le (lawAug (prodLaw μ) I gm leaf) (lawRes (prodLaw μ) I s leaf) hpq G hGb
  have hA : expect (prodLaw μ) (T.hybAcc part g j u) = ∑ t, lawAug (prodLaw μ) I gm leaf t * G t := by
    rw [cell_lawAug_sum (prodLaw μ) I gm leaf G]
    unfold GwExponent.Streaming.expect
    exact Finset.sum_congr rfl fun x _ => by rw [hAx x]
  rw [hA, hC, hsplit]
  exact hmain.trans hdrop

end TwoLayer

end GwExponent.Algebra
