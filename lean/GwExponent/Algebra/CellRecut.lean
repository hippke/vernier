-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybFinal
import GwExponent.Algebra.CellEntWeak

/-!
# Rectangle re-cut (package `CellRecut`, CELL.md Thm 4.2)

Source: CELL.md Thm 4.2: rows `B_1, …, B_K` speak once each in order; for every row `b` and board `σ` a cell-rectangle
partition `I_b^σ` of `B_b` on whose atoms the message `f_b(σ, ·)` is constant; then a column protocol. Then
`κ(G) ≤ C_ST(Λ(Σ_b H₀(I_b | σ_b) + H₀(G₂ | I, G₁)) + Σ_c v_c²)`.

* `cell_recut_rect`: the re-cut transcript `T.recutTr part = (atoms of all rows, leaf)` is a rectangle transcript over the
  columns and the acceptance factors through it.
* `cell_recut` (log-cardinality form): `gap² ≤ 4 Λ log(|Ι|^K |Lf|) + 100 Σ_c v_c²`.
* `cell_recut_ent` (entropy form): `gap² ≤ 4 Λ H₀(recutTr) + 100 Σ_c v_c²`; `H₀` of the joint transcript, which by the
  chain rule equals `Σ_b H₀(I_b | earlier) + H₀(leaf | atoms)` (chain rule not formalised).

Proof plan. Coin table `u⋆ b σ i = T.msg b σ x_i` for a representative `x_i` of the atom (`Classical.choose`, any value if
the atom is empty). By `hconst`, `T.stage x n = T.hybStage part K u⋆ x n` (induction; on the atom of `x` the message
equals the representative's), so `recutTr` is the transcript of `cell_hyb_final` with `u⋆` and `T.acc g = T.hybAcc part g K u⋆`.
Then `weak_block` (`Fintype.card_prod`, `Fintype.card_fun`, `Fintype.card_fin`, `Nat.cast_pow`, `Nat.cast_mul`), resp.
`cell_weak_block_ent`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
  {K : ℕ}

namespace TwoLayer

/-- Coin table of the re-cut: row `b` at board `σ` sends, on atom `i`, the message of a representative input of
`i` (`Classical.epsilon`; any value on an empty atom, where it is never read). -/
private noncomputable def crCoin (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι) :
    Fin K → (Fin K → Option α) → Ι → α :=
  fun b σ i => T.msg b σ (Classical.epsilon (fun y => part b σ y = i))

/-- On the atom of `x`, the coin table returns the message of `x` (the representative has the same atom, so
`hconst` gives the same message). -/
private lemma cr_coin_msg (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y)
    (b : Fin K) (σ : Fin K → Option α) (x : ι → Bool) :
    T.crCoin part b σ (part b σ x) = T.msg b σ x := by
  unfold crCoin
  exact hconst b σ _ x (Classical.epsilon_spec (p := fun y => part b σ y = part b σ x) ⟨x, rfl⟩)

/-- With the coin table `crCoin`, the hybrid with `j = K` reproduces the original run: induction on the number of
rows, the message of row `n` on the original board equals its coin on the atom of the same board. -/
private lemma cr_hybStage (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y) (x : ι → Bool) (n : ℕ) :
    T.hybStage part K (T.crCoin part) x n = T.stage x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hK : n < K
    · simp only [hybStage, stage, dif_pos hK, if_pos hK, ih, cr_coin_msg T part hconst]
    · simp only [hybStage, stage, dif_neg hK, ih]

/-- The re-cut transcript is the transcript of the fully resampled hybrid with coin table `crCoin`. -/
private lemma cr_recutTr (T : TwoLayer ι κ α Lf K) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y) :
    T.recutTr part = fun x => ((fun b : Fin K => part b (T.hybStage part K (T.crCoin part) x b) x),
        T.leaf (T.hybStage part K (T.crCoin part) x K) x) := by
  funext x
  unfold recutTr atoms board
  simp only [cr_hybStage T part hconst]

theorem cell_recut_rect (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ))
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y)
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    RectTranscript T.col (T.recutTr part) ∧
      ∃ G : (Fin K → Ι) × Lf → ℝ, (∀ t, 0 ≤ G t ∧ G t ≤ 1) ∧ ∀ x, T.acc g x = G (T.recutTr part x) := by
  obtain ⟨hrect, G, hG, hacc⟩ := cell_hyb_final T hT part hpart g hg (T.crCoin part)
  have hfun := cr_recutTr T part hconst
  refine ⟨by rw [hfun]; exact hrect, G, hG, fun x => ?_⟩
  have h1 : T.acc g x = T.hybAcc part g K (T.crCoin part) x := by
    simp only [acc, hybAcc, board, cr_hybStage T part hconst]
  rw [h1, hacc x, hfun]

theorem cell_recut {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ))
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ c, ∑ j ∈ univ.filter (fun j => T.col j = c), μ θ j ^ 2 ≤ v c)
    (hv1 : ∀ c, v c ≤ 1) (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    (mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) ^ 2 ≤
      4 * Λ * Real.log ((Fintype.card Ι : ℝ) ^ K * Fintype.card Lf) + 100 * ∑ c, v c ^ 2 := by
  obtain ⟨hrect, G, hG, hacc⟩ := T.cell_recut_rect hT part hpart hconst g hg
  have hfun : T.acc g = fun x => G (T.recutTr part x) := funext hacc
  have hcard : ((Fintype.card ((Fin K → Ι) × Lf) : ℕ) : ℝ) = (Fintype.card Ι : ℝ) ^ K * Fintype.card Lf := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hw := weak_block T.col (T.recutTr part) hrect μ hμ hΛ0 hΛ v hv hv1 G hG
  rw [hcard] at hw
  rw [hfun]
  exact hw

theorem cell_recut_ent {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
    (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ))
    (hconst : ∀ b σ x y, part b σ x = part b σ y → T.msg b σ x = T.msg b σ y)
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ c, ∑ j ∈ univ.filter (fun j => T.col j = c), μ θ j ^ 2 ≤ v c)
    (hv1 : ∀ c, v c ≤ 1) (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    (mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) ^ 2 ≤
      4 * Λ * nullEnt (T.recutTr part) + 100 * ∑ c, v c ^ 2 := by
  obtain ⟨hrect, G, hG, hacc⟩ := T.cell_recut_rect hT part hpart hconst g hg
  have hfun : T.acc g = fun x => G (T.recutTr part x) := funext hacc
  rw [hfun]
  exact cell_weak_block_ent T.col (T.recutTr part) hrect μ hμ hΛ0 hΛ v hv hv1 G hG

end TwoLayer

end GwExponent.Algebra
