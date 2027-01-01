-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDropCols
import GwExponent.Algebra.CellResample
import GwExponent.Algebra.CellRecut
import GwExponent.Algebra.CellChirp
import GwExponent.Algebra.CellHan

/-!
# Part Cell: headline theorems (design notes `CELL.md`)

Restatements (closed by `exact`) of
* Thm 5.1, dropping lemma (`cell_main_drop` = `cell_drop_lemma`; conditional strengthening `cell_drop_cond`;
  public-coin realisation `cell_exists_coins`, `cell_lawRes_coins`, `cell_coin_rect`);
* Thm 4.2, rectangle re-cut, entropy form (`cell_main_recut` = `TwoLayer.cell_recut_ent`; log-cardinality form
  `TwoLayer.cell_recut`);
* Thm 6.1, assembly (`cell_main_assembly` = `TwoLayer.cell_two_layer`);
* Cor 6.2 on the chirp, two passes in two arbitrary orders (`cell_main_chirp` = `cell_two_pass_chirp`);
* Facts 3.1, 3.2 (`cell_main_han` = `cell_han_event`; `cell_fact31`, `cell_han`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem cell_main_drop {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (B : Finset ι) (col : ι → κ) {α Ι Lf : Type*} [Fintype α] [DecidableEq α]
    [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    (I : (ι → Bool) → Ι) (hI : CellPartition B col I) (g : (ι → Bool) → α) (hg : CellDep B g)
    (leaf : α → (ι → Bool) → Lf) (hleaf : ∀ a, RectTranscript col (leaf a))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, InjLe B col (cellRem I g a) ρ) (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) :
    tvFin (lawAug (prodLaw μ) I g leaf) (lawRes (prodLaw μ) I (fun a x => cellCond I g a (I x)) leaf) ≤
      1 / 2 * ρ * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) := by
  exact cell_drop_lemma B col I hI g hg leaf hleaf hρ0 hρ μ hμ

theorem cell_main_recut {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    {K : ℕ} {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ))
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ c, ∑ j ∈ univ.filter (fun j => T.col j = c), μ θ j ^ 2 ≤ v c)
    (hv1 : ∀ c, v c ≤ 1) (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    (mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) ^ 2 ≤
      4 * Λ * nullEnt (T.recutTr part) + 100 * ∑ c, v c ^ 2 := by
  exact T.cell_recut_ent hT part hpart hconst μ hμ hΛ0 hΛ v hv hv1 g hg

theorem cell_main_assembly {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
    {K : ℕ} {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) (ρ : Fin K → ℝ) (hρ0 : ∀ b, 0 ≤ ρ b)
    (hρ : ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) (ρ b))
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ c, ∑ j ∈ univ.filter (fun j => T.col j = c), μ θ j ^ 2 ≤ v c)
    (hv1 : ∀ c, v c ≤ 1) (w : Fin K → ℝ) (hw : ∀ θ b, ∑ j ∈ T.rowSet b, μ θ j ^ 2 ≤ w b)
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    |mixExpect μ (T.acc g) - expect nullLaw (T.acc g)| ≤
      Real.sqrt (4 * Λ * Real.log ((Fintype.card Ι : ℝ) ^ K * Fintype.card Lf) + 100 * ∑ c, v c ^ 2) +
        ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
          (1 + Real.exp (w b / 2)) := by
  exact T.cell_two_layer hT part hpart ρ hρ0 hρ μ hμ hΛ0 hΛ v hv hv1 w hw g hg

theorem cell_main_chirp {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 288) {St κ : Type*} [Fintype St] [DecidableEq St] [Fintype κ]
    [DecidableEq κ] {K NI : ℕ} (M : TwoPass (CIdx m) St K) (row : CIdx m → Option (Fin K))
    (hrow : ∀ b, ∀ j ∈ M.chunks b, row j = some b) (col : CIdx m → κ) (ℓ : ℕ)
    (hrowℓ : ∀ b, (univ.filter (fun j => row j = some b)).card ≤ ℓ)
    (hcolℓ : ∀ c, (univ.filter (fun j => col j = c)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 3600 * (m : ℝ) ^ 3) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hI : ∀ b σ, ∃ I : (CIdx m → Bool) → Fin NI, CellPartition (univ.filter (fun j => row j = some b)) col I ∧
      ∀ a, InjBound (univ.filter (fun j => row j = some b)) col (cellRem I (M.chunkMap b σ) a) ρ)
    (hρ : (K : ℝ) * ρ * Fintype.card St *
      Real.sqrt ((NI : ℝ) * (Fintype.card St : ℝ) ^ (switches col M.order₂ + 1)) ≤ Δ / 8)
    (hgap : Δ ≤ mixExpect (chirpMean m h) M.acc - expect nullLaw M.acc) :
    rereadC (2 * Δ / 3) * (m : ℝ) ^ 3 / h ^ 6 ≤
      K * Real.logb 2 NI + (switches col M.order₂ + 1 : ℕ) * Real.logb 2 (Fintype.card St) := by
  exact cell_two_pass_chirp hΔ hΔ1 m hm h hh hβ M row hrow col ℓ hrowℓ hcolℓ hℓh ρ hρ0 hI hρ hgap

theorem cell_main_han {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) (col : ι → Fin k)
    (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    ∑ a : Fin k, ∑ b ∈ Ioi a, pairMI (unifOn A) col a b ≤
      ((k : ℝ) - 1) * Real.log ((2 : ℝ) ^ Fintype.card ι / A.card) := by
  exact cell_han_event hk col A hA

end GwExponent.Algebra
