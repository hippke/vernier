-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshEpochKL
import GwExponent.Streaming.Pinsker

/-!
# Generic epoch theorem: acceptance gap (package `FreshEpochGap`)

Source: FRESH.md, proof, last paragraph ("Choose `c_Δ` sufficiently small. Pinsker forces `p(S+1) = Ω_Δ(n/h⁶)`"):
the generic form before the chirp is plugged in. For any fresh epoch machine (no bit read twice in the whole run),
epochs of depth `≤ q`, means `|μ_θ| ≤ β ≤ 1/2`, `q β² ≤ 1/4`, `Λ` as in `weak_block`:

  `(E_mix acc - E₀ acc)² ≤ 4 Λ p log |St| + 608 q β⁴ |ι|`.

Compare `Streaming.weak_block`: `(gap)² ≤ 4 Λ log |T| + 100 ∑_b v_b²`. Here no fixed partition is needed: epochs
may read dispersed, adaptively chosen bits.

Statements.
* `expect_acc_eq`: `expect (prodLaw μ) (M.acc p) = ∑_s law_μ (tree p) s · [accept s]`.
* `epoch_gap`: the display above.

Proof plan.
* `expect_acc_eq`: `FreshBridge.expect_eval_eq_sum_law` with `T = M.tree p` (nodup = `Fresh p`) and
  `g s = if M.accept s then 1 else 0` (`EpochMachine.acc`, `EpochMachine.run`).
* `epoch_gap`: write the gap as `(1/|Θ|) ∑_θ (P_θ(A) - P₀(A))` with `A = univ.filter (M.accept ·)`
  (`mixExpect`, `expect_acc_eq`, `Finset.sum_filter`); Jensen `(∑_θ d_θ / N)² ≤ ∑_θ d_θ² / N`
  (`sq_sum_le_card_mul_sum_sq` / `inner_mul_le_norm_mul_norm`); per label `pinsker_fin` with
  `p = law₀ (tree p)`, `q = law_θ (tree p)` (`law_nonneg` with `|μ| ≤ 1/2 ≤ 1`, `sum_law`, `law_abs_cont`):
  `(P₀(A) - P_θ(A))² ≤ KL/2`; then `epoch_kl` and `nR_tree_le_card` (`β⁴ ≥ 0`, `q ≥ 0`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace EpochMachine

variable {ι St : Type*} [Fintype ι] [DecidableEq ι] [Fintype St] [DecidableEq St]

theorem expect_acc_eq (M : EpochMachine ι St) {p : ℕ} (hF : M.Fresh p) (μ : ι → ℝ) :
    expect (prodLaw μ) (M.acc p) = ∑ s, (M.tree p).law μ s * (if M.accept s then 1 else 0) := by
  exact QTree.expect_eval_eq_sum_law μ (M.tree p) (fun x => hF x) (fun s => if M.accept s then 1 else 0)

/-- The acceptance expectation under a product law is the tree-law mass of the accepting states. -/
private theorem acc_sum (M : EpochMachine ι St) {p : ℕ} (hF : M.Fresh p) (ν : ι → ℝ) :
    expect (prodLaw ν) (M.acc p) =
      ∑ s ∈ univ.filter (fun s => M.accept s = true), (M.tree p).law ν s := by
  rw [expect_acc_eq M hF ν, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : M.accept s = true <;> simp [h]

theorem epoch_gap (M : EpochMachine ι St) {p q : ℕ} (hF : M.Fresh p) (hD : M.EpochDepth q)
    (hq1 : 1 ≤ q) {Θ : Type*} [Fintype Θ] [Nonempty Θ] (μ : Θ → ι → ℝ) {β : ℝ}
    (hμ : ∀ θ j, |μ θ j| ≤ β) (hβ : β ≤ 1 / 2) (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2) :
    (mixExpect μ (M.acc p) - expect nullLaw (M.acc p)) ^ 2 ≤
      4 * Λ * p * Real.log (Fintype.card St) + 608 * q * β ^ 4 * Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hβ' : ∀ θ j, |μ θ j| ≤ 1 / 2 := fun θ j => (hμ θ j).trans hβ
  have hμ1 : ∀ θ j, |μ θ j| ≤ 1 := fun θ j => (hβ' θ j).trans (by norm_num)
  set A : Finset St := univ.filter (fun s => M.accept s = true) with hA
  -- Pinsker on each label, for the accepting set `A`.
  have hd : ∀ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s) ^ 2 ≤
      klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ)) / 2 := by
    intro θ
    exact pinsker_fin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))
      (fun s => QTree.law_nonneg (fun _ => (0 : ℝ)) (fun _ => by norm_num) (M.tree p) s)
      (fun s => QTree.law_nonneg (μ θ) (hμ1 θ) (M.tree p) s)
      (fun s h => QTree.law_abs_cont (μ θ) (hβ' θ) (M.tree p) s h)
      (QTree.sum_law _ _) (QTree.sum_law _ _) A
  -- Sum over labels: Cauchy-Schwarz (Jensen) for the average.
  have hJ : (∑ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s)) ^ 2 ≤
      Fintype.card Θ * ∑ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s -
        ∑ s ∈ A, (M.tree p).law (μ θ) s) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Θ))
      (f := fun θ => ∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s)
    simpa using this
  -- The mixture gap is the average of the label gaps.
  have h0 : expect nullLaw (M.acc p) = ∑ s ∈ A, (M.tree p).law (fun _ => 0) s :=
    acc_sum M hF (fun _ => 0)
  have hgap : mixExpect μ (M.acc p) - expect nullLaw (M.acc p) =
      -((∑ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s)) /
        Fintype.card Θ) := by
    unfold mixExpect
    rw [h0]
    simp only [acc_sum M hF]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  have hsq : (mixExpect μ (M.acc p) - expect nullLaw (M.acc p)) ^ 2 ≤
      (∑ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s) ^ 2) /
        Fintype.card Θ := by
    rw [hgap, neg_sq, div_pow, div_le_div_iff₀ (by positivity) hN]
    have := mul_le_mul_of_nonneg_right hJ hN.le
    nlinarith [this]
  -- Sum of the label divergences, Pinsker summed.
  have hQ : (∑ θ, (∑ s ∈ A, (M.tree p).law (fun _ => 0) s - ∑ s ∈ A, (M.tree p).law (μ θ) s) ^ 2) ≤
      (∑ θ, klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun θ _ => hd θ
  have hQN := div_le_div_of_nonneg_right hQ hN.le
  have hK : (∑ θ, klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))) / 2 / Fintype.card Θ =
      ((∑ θ, klFin ((M.tree p).law (fun _ => 0)) ((M.tree p).law (μ θ))) / Fintype.card Θ) / 2 := by
    ring
  have hKL := epoch_kl M hF hD hq1 μ hμ hβ hqβ hΛ0 hΛ
  have hnR := nR_tree_le_card M hF
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hb4 : (0 : ℝ) ≤ β ^ 4 := by positivity
  have hmul : 608 * (q : ℝ) * β ^ 4 * (M.tree p).nR ≤
      608 * (q : ℝ) * β ^ 4 * (Fintype.card ι : ℝ) :=
    mul_le_mul_of_nonneg_left hnR (by positivity)
  linarith [hsq, hQN, hK, hKL, hmul]

end EpochMachine

end GwExponent.Algebra
