-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellHybTotal
import GwExponent.Algebra.CellHybFinal
import GwExponent.Algebra.CellCoinWeak
import GwExponent.Algebra.CellLR

/-!
# Assembly: TL for structured-plus-pseudorandom row messages (package `CellAssembly`, CELL.md Thm 6.1)

Source: CELL.md Thm 6.1, gap form. Rows speak once each in order, then a column protocol with leaves in `Lf`; for every
row `b` and board `σ` a cell-rectangle partition `part b σ` of `B_b` with atoms in `Ι` such that every remainder
`1[f_b(σ,·) = a] - P₀(f_b(σ,·) = a | atom)` has injective norm `≤ ρ_b`. Then
  `|gap| ≤ √(4 Λ log(|Ι|^K |Lf|) + 100 Σ_c v_c²) + Σ_b (1/2) ρ_b |α| √(|Ι| |Lf|) (1 + e^{w_b/2})`,
with `w_b ≥ Σ_{j∈B_b} μ_{θ,j}²` for all labels (the notes' `2^s`, `2^L`, `A` are `|Ι|`, `|Lf|`, `|α|`).

Proof plan. `cell_two_layer_hyb` first: for each label `θ` (`|μ θ| ≤ 1/2 ≤ 1`) `cell_hyb_total` bounds `|E_θ acc - Σ_u coinW u E_θ hybAcc K u|`
by `Σ_b (1/2) ρ_b |α| √(|Ι||Lf|) √(∏(1+μ²))`, and `√(∏_{B_b}(1+μ²)) ≤ √(exp w_b) = exp(w_b/2)` (`cell_prod_le_exp`,
`Real.sqrt_le_sqrt`, `Real.exp_monotone`, `Real.sqrt_eq_iff`/`Real.exp_half`-style identity `√(e^w) = e^{w/2}`:
`Real.sqrt_eq_iff_mul_self_eq`, `← Real.exp_add`); average over `θ` (`mixExpect`, `Finset.sum_div`). The null is the
case `μ = 0` (`prodLaw 0 = nullLaw`, `∏ 1 = 1`). The fully resampled gap is `Σ_u coinW u · gap(H_u)` with `H_u` from
`cell_hyb_final`; `cell_coin_weak` (`cell_coinW_nonneg`, `cell_coinW_sum`) bounds its square; `Real.abs_le_sqrt`;
`Fintype.card_prod`, `Fintype.card_fun`. Triangle inequality (`abs_sub_le`, `abs_add`). Then `cell_two_layer` from `cell_two_layer_hyb` (`|μ| ≤ 1/2 ≤ 1`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α Ι Lf : Type*} [Fintype α] [DecidableEq α] [Fintype Ι] [DecidableEq Ι] [Fintype Lf] [DecidableEq Lf]
  {K : ℕ}

namespace TwoLayer

/-- The square root of `∏_{j∈B}(1+μ_j²)` is at most `exp (w/2)` when `∑_{j∈B} μ_j² ≤ w`. -/
private lemma sqrt_prod_le_exp_half (B : Finset ι) (μ : ι → ℝ) (w : ℝ) (hw : ∑ j ∈ B, μ j ^ 2 ≤ w) :
    Real.sqrt (∏ j ∈ B, (1 + μ j ^ 2)) ≤ Real.exp (w / 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  calc ∏ j ∈ B, (1 + μ j ^ 2) ≤ Real.exp (∑ j ∈ B, μ j ^ 2) := cell_prod_le_exp B μ
    _ ≤ Real.exp w := Real.exp_le_exp.2 hw
    _ = Real.exp (w / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf

/-- An average of `N` numbers, each bounded by `M` in absolute value, is bounded by `M`. -/
private lemma avg_abs_le {Θ : Type*} [Fintype Θ] [Nonempty Θ] (d : Θ → ℝ) (M : ℝ) (h : ∀ θ, |d θ| ≤ M) :
    |(∑ θ, d θ) / Fintype.card Θ| ≤ M := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ θ, d θ| ≤ ∑ θ, |d θ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _θ : Θ, M := Finset.sum_le_sum fun θ _ => h θ
    _ = M * Fintype.card Θ := by simp [mul_comm]

/-- Algebra of the mixture gap: the mixture of the coin-averaged gaps equals the label average of the label-wise
coin-averaged gaps, minus the null one. -/
private lemma mix_split {Θ U : Type*} [Fintype Θ] [Fintype U] (P : Θ → (ι → Bool) → ℝ) (P0 : (ι → Bool) → ℝ)
    (f : (ι → Bool) → ℝ) (h : U → (ι → Bool) → ℝ) (w : U → ℝ) :
    (∑ θ, expect (P θ) f) / Fintype.card Θ - expect P0 f -
        ∑ u, w u * ((∑ θ, expect (P θ) (h u)) / Fintype.card Θ - expect P0 (h u)) =
      (∑ θ, (expect (P θ) f - ∑ u, w u * expect (P θ) (h u))) / Fintype.card Θ -
        (expect P0 f - ∑ u, w u * expect P0 (h u)) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, mul_sub, mul_div_assoc, sub_div]
  have hc : ∑ u, ∑ θ, w u * (expect (P θ) (h u) / (Fintype.card Θ : ℝ)) =
      ∑ θ, ∑ u, w u * (expect (P θ) (h u) / (Fintype.card Θ : ℝ)) := Finset.sum_comm
  rw [hc]
  ring

/-- Hybrid form used by the chirp instance: the original mixture gap is within the remainder term of the coin-averaged
gap of the rectangle transcripts `H_u` of `cell_hyb_final`. -/
theorem cell_two_layer_hyb [Nonempty κ] {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K)
    (hT : T.WF) (part : Fin K → (Fin K → Option α) → (ι → Bool) → Ι)
    (hpart : ∀ b σ, CellPartition (T.rowSet b) T.col (part b σ)) (ρ : Fin K → ℝ) (hρ0 : ∀ b, 0 ≤ ρ b)
    (hρ : ∀ b σ a, InjBound (T.rowSet b) T.col (cellRem (part b σ) (T.msg b σ) a) (ρ b))
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1) (w : Fin K → ℝ) (hw : ∀ θ b, ∑ j ∈ T.rowSet b, μ θ j ^ 2 ≤ w b)
    (g : (Fin K → Option α) → Lf → ℝ) (hg : ∀ σ l, 0 ≤ g σ l ∧ g σ l ≤ 1) :
    |(mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) -
        ∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))| ≤
      ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        (1 + Real.exp (w b / 2)) := by
  -- label-wise bound from `cell_hyb_total`, with `√∏(1+μ²) ≤ exp (w_b/2)`
  have hlab : ∀ θ, |expect (prodLaw (μ θ)) (T.acc g) -
      ∑ u, T.coinW part u * expect (prodLaw (μ θ)) (T.hybAcc part g K u)| ≤
      ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.exp (w b / 2) := by
    intro θ
    refine (cell_hyb_total T hT part hpart ρ hρ0 hρ g hg (μ θ) (hμ θ)).trans (Finset.sum_le_sum fun b _ => ?_)
    refine mul_le_mul_of_nonneg_left (sqrt_prod_le_exp_half _ _ _ (hw θ b)) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hρ0 b)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  -- the null law is the product law with all means zero
  have hnull : |expect nullLaw (T.acc g) - ∑ u, T.coinW part u * expect nullLaw (T.hybAcc part g K u)| ≤
      ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) := by
    have h := cell_hyb_total T hT part hpart ρ hρ0 hρ g hg (fun _ => (0 : ℝ)) (fun i => by simp)
    simp only [sq, mul_zero, add_zero, Finset.prod_const_one, Real.sqrt_one, mul_one] at h
    exact h
  -- the mixture gap splits into the label average minus the null gap
  have hmix := mix_split (fun θ => prodLaw (μ θ)) nullLaw (T.acc g) (T.hybAcc part g K) (T.coinW part)
  unfold mixExpect
  rw [hmix]
  have hsum : ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        Real.exp (w b / 2) + ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) =
      ∑ b, 1 / 2 * ρ b * Fintype.card α * Real.sqrt ((Fintype.card Ι : ℝ) * Fintype.card Lf) *
        (1 + Real.exp (w b / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  calc _ ≤ |(∑ θ, (expect (prodLaw (μ θ)) (T.acc g) -
              ∑ u, T.coinW part u * expect (prodLaw (μ θ)) (T.hybAcc part g K u))) / Fintype.card Θ| +
            |expect nullLaw (T.acc g) - ∑ u, T.coinW part u * expect nullLaw (T.hybAcc part g K u)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add (avg_abs_le _ _ hlab) hnull
    _ = _ := by linarith [hsum]

theorem cell_two_layer [Nonempty κ] {Θ : Type*} [Fintype Θ] [Nonempty Θ] (T : TwoLayer ι κ α Lf K) (hT : T.WF)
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
  have hμ1 : ∀ θ j, |μ θ j| ≤ 1 := fun θ j => (hμ θ j).trans (by norm_num)
  have hH := cell_two_layer_hyb T hT part hpart ρ hρ0 hρ μ hμ1 w hw g hg
  -- the coin tables give rectangle transcripts `H u` with decisions `G u` in `[0, 1]`
  have hfin : ∀ u, ∃ G : (Fin K → Ι) × Lf → ℝ, (∀ t, 0 ≤ G t ∧ G t ≤ 1) ∧
      ∀ x, T.hybAcc part g K u x = G ((fun b : Fin K => part b (T.hybStage part K u x b) x),
        T.leaf (T.hybStage part K u x K) x) :=
    fun u => (cell_hyb_final T hT part hpart g hg u).2
  choose G hG hGeq using hfin
  have hcw := cell_coin_weak T.col (T.coinW part) (cell_coinW_nonneg T part) (cell_coinW_sum T part)
    (fun u x => ((fun b : Fin K => part b (T.hybStage part K u x b) x), T.leaf (T.hybStage part K u x K) x))
    (fun u => (cell_hyb_final T hT part hpart g hg u).1) μ hμ hΛ0 hΛ v hv hv1 G hG
  -- the coin-averaged hybrid gap is square-bounded by the weak-block lemma
  have hY : (∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))) ^ 2 ≤
      4 * Λ * Real.log ((Fintype.card Ι : ℝ) ^ K * Fintype.card Lf) + 100 * ∑ c, v c ^ 2 := by
    have e : ∀ u, T.hybAcc part g K u = fun x => G u ((fun b : Fin K => part b (T.hybStage part K u x b) x),
        T.leaf (T.hybStage part K u x K) x) := fun u => funext fun x => hGeq u x
    simp only [e]
    have hcard : ((Fintype.card ((Fin K → Ι) × Lf) : ℕ) : ℝ) = (Fintype.card Ι : ℝ) ^ K * Fintype.card Lf := by
      simp [Fintype.card_prod]
    rw [← hcard]
    exact hcw
  have hYabs := Real.abs_le_sqrt hY
  calc _ = |((mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) -
          ∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))) +
          ∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))| := by
        congr 1
        ring
    _ ≤ |(mixExpect μ (T.acc g) - expect nullLaw (T.acc g)) -
          ∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))| +
        |∑ u, T.coinW part u * (mixExpect μ (T.hybAcc part g K u) - expect nullLaw (T.hybAcc part g K u))| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add hH hYabs
    _ = _ := add_comm _ _

end TwoLayer

end GwExponent.Algebra
