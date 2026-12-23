-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxTwoTerm
import GwExponent.Algebra.RmxLam
import GwExponent.Algebra.StrMain

/-!
# Rmx: headline theorems (package 13)

Source: `RECMIX.md` sect. 3 (Thm 2T, Thm U, Prop L), sect. 5 items 6, 7, 10.

1. `rmx_two_term` (Thm 2T, finite core, mode model, general factors). Cells `ι` = cells of the common refinement of
   two partitions `A`, `B` (`(A, B)` injective), `r = card ι`, nonempty finite mode types. For ANY product `f` along `A`
   and `g` along `B`, with `δ = ‖f - g‖`: rank-one (refinement) tensors `f_hat`, `g_hat`, lists `QA`, `QB` of at most
   `r` products along `A` resp. `B`, with `f - g = ∑ QA - ∑ QB + (f_hat - g_hat)` and
   `‖∑ QA‖ ≤ √r δ`, `‖∑ QB‖ ≤ √r δ`, `‖f_hat - g_hat‖ ≤ (2√r + 1) δ`; total l1 constant `≤ (4√r + 1) δ`
   (sharper than the notes' `5√r + 1.5`, which includes their `√2` from splitting `psi` in letter language; in the
   mode model `f_hat - g_hat` is one 2-term sum along the refinement). No condition on the cancellation.
2. `rmx_two_term_equal`: degenerate case `δ = 0`: a tensor that is a product along both `A` and `B` is rank one.
3. `rmx_disjoint_orth` (Thm U, key lemma only): pieces with pairwise disjoint supports satisfy
   `∑ ‖T_k‖ ≤ √M ‖∑ T_k‖` (root/Riesz constant `√M` of an unambiguous `+` gate with `M` summands; orthogonality).
   The full Thm U (unique parse trees + SPLIT Cor 3.1 (S1)) is NOT formalised here: (S1) is not in Lean.
4. `rmx_laminar_lower` (Prop L + `str_lower_asymp_syn`): circuits with syntactically multilinear product gates whose
   operand supports and their unions form a laminar family, oriented, obey the structured lower bound with no loss.

## Proof plans
* `rmx_two_term`: `rmx_two_term_core`; take square roots (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_mul_self`);
  `fh - gh = (fh - f) + (f - g) + (g - gh)` and `rmx_sqrt_n2_add_le` twice (with `rmxN2 (-X) = rmxN2 X`); the l1 sum
  by adding (`linarith`). The decomposition identity by `abel`/`funext; ring` after the two sum identities.
* `rmx_two_term_equal`: `rmx_two_term_core` with `g = f`: `rmxN2 (f - fh) ≤ r * 0 = 0`, so every square is `0`
  (`Finset.sum_eq_zero_iff_of_nonneg`, `pow_eq_zero_iff`), `f = fh` (`funext`, `sub_eq_zero`).
* `rmx_disjoint_orth`: `(∑ k, T k x)^2 = ∑ k, T k x ^ 2` pointwise (cross terms vanish: `Finset.sum_mul_sum`,
  `hdisj`), so `‖∑ T‖² = ∑ ‖T_k‖²`; then Cauchy-Schwarz `(∑ k ∈ s, √n_k)² ≤ card s · ∑ n_k`
  (`Finset.sum_mul_sq_le_sq_mul_sq` with the constant `1`, `inner_mul_le_norm_mul_norm`), `Real.sqrt_le_sqrt`,
  `Real.sqrt_mul`.
* `rmx_laminar_lower`: `str_lower_asymp_syn` with `sp := rmxLamSplit C` and `rmx_laminar_structuredSyn`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section TwoTerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)]
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [∀ c, DecidableEq (V c)] in
/-- A tensor with zero squared norm is zero. -/
theorem rmxN2_eq_zero_iff (T : (∀ j, V j) → ℝ) (h : rmxN2 T = 0) : T = 0 := by
  unfold rmxN2 at h
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (T y))).mp h x (Finset.mem_univ x)
  simpa using hx

theorem rmx_two_term [∀ c, Nonempty (V c)] (A : ι → α) (B : ι → β)
    (hAB : Function.Injective fun j => (A j, B j)) (f g : (∀ j, V j) → ℝ)
    (hf : RmxIsProdAlong A f) (hg : RmxIsProdAlong B g) :
    ∃ (fh gh : (∀ j, V j) → ℝ) (QA QB : List ((∀ j, V j) → ℝ)),
      rmxIsRankOne fh ∧ rmxIsRankOne gh ∧
      QA.length ≤ Fintype.card ι ∧ QB.length ≤ Fintype.card ι ∧
      (∀ Q ∈ QA, RmxIsProdAlong A Q) ∧ (∀ Q ∈ QB, RmxIsProdAlong B Q) ∧
      f - g = QA.sum - QB.sum + (fh - gh) ∧
      Real.sqrt (rmxN2 QA.sum) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) ∧
      Real.sqrt (rmxN2 QB.sum) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) ∧
      Real.sqrt (rmxN2 (fh - gh)) ≤ (2 * Real.sqrt (Fintype.card ι) + 1) * Real.sqrt (rmxN2 (f - g)) ∧
      Real.sqrt (rmxN2 QA.sum) + Real.sqrt (rmxN2 QB.sum) + Real.sqrt (rmxN2 (fh - gh)) ≤
        (4 * Real.sqrt (Fintype.card ι) + 1) * Real.sqrt (rmxN2 (f - g)) := by
  obtain ⟨fh, gh, QA, QB, hfh, hgh, hQAl, hQBl, hQAp, hQBp, hQAs, hQBs, hfA, hfB⟩ :=
    rmx_two_term_core A B hAB f g hf hg
  have hneg : ∀ T : (∀ j, V j) → ℝ, rmxN2 (-T) = rmxN2 T := fun T => by
    unfold rmxN2
    simp only [Pi.neg_apply, neg_sq]
  have hA : Real.sqrt (rmxN2 QA.sum) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) :=
    calc Real.sqrt (rmxN2 QA.sum) ≤ Real.sqrt ((Fintype.card ι : ℝ) * rmxN2 (f - g)) :=
          Real.sqrt_le_sqrt (by rw [hQAs]; exact hfA)
      _ = _ := Real.sqrt_mul (Nat.cast_nonneg _) _
  have hB : Real.sqrt (rmxN2 QB.sum) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) :=
    calc Real.sqrt (rmxN2 QB.sum) ≤ Real.sqrt ((Fintype.card ι : ℝ) * rmxN2 (f - g)) :=
          Real.sqrt_le_sqrt (by rw [hQBs]; exact hfB)
      _ = _ := Real.sqrt_mul (Nat.cast_nonneg _) _
  -- fh - gh = (-(f - fh) + (f - g)) + (g - gh)
  have hdec : fh - gh = (-(f - fh) + (f - g)) + (g - gh) := by abel
  have hC1 := rmx_sqrt_n2_add_le (-(f - fh) + (f - g)) (g - gh)
  have hC2 := rmx_sqrt_n2_add_le (-(f - fh)) (f - g)
  rw [hneg] at hC2
  have hC4 : Real.sqrt (rmxN2 (f - fh)) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) := by
    rw [← hQAs]
    exact hA
  have hC5 : Real.sqrt (rmxN2 (g - gh)) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (rmxN2 (f - g)) := by
    rw [← hQBs]
    exact hB
  have hC : Real.sqrt (rmxN2 (fh - gh)) ≤
      (2 * Real.sqrt (Fintype.card ι) + 1) * Real.sqrt (rmxN2 (f - g)) := by
    rw [hdec]
    linarith
  refine ⟨fh, gh, QA, QB, hfh, hgh, hQAl, hQBl, hQAp, hQBp, ?_, hA, hB, hC, ?_⟩
  · rw [hQAs, hQBs]
    abel
  · linarith

theorem rmx_two_term_equal [∀ c, Nonempty (V c)] (A : ι → α) (B : ι → β)
    (hAB : Function.Injective fun j => (A j, B j)) (f : (∀ j, V j) → ℝ)
    (hfA : RmxIsProdAlong A f) (hfB : RmxIsProdAlong B f) : rmxIsRankOne f := by
  obtain ⟨fh, gh, QA, QB, hfh, -, -, -, -, -, hQAs, -, hfA', -⟩ :=
    rmx_two_term_core A B hAB f f hfA hfB
  -- `rmxN2 (f - f) = 0`, so the bound `rmxN2 (f - fh) ≤ r * 0` forces `f - fh = 0`
  have h0 : rmxN2 (f - f) = 0 := by
    unfold rmxN2
    simp
  rw [h0, mul_zero] at hfA'
  have hzero : rmxN2 (f - fh) = 0 := le_antisymm hfA' (rmxN2_nonneg _)
  have heq : f = fh := sub_eq_zero.mp (rmxN2_eq_zero_iff _ hzero)
  rw [heq]
  exact hfh

end TwoTerm

theorem rmx_disjoint_orth {κ X : Type*} [Fintype X] (s : Finset κ) (T : κ → X → ℝ)
    (hdisj : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ x, T k x = 0 ∨ T k' x = 0) :
    ∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2) ≤ Real.sqrt s.card * Real.sqrt (∑ x, (∑ k ∈ s, T k x) ^ 2) := by
  -- pointwise: the cross terms vanish, so the square of the sum is the sum of the squares
  have hpt : ∀ x, (∑ k ∈ s, T k x) ^ 2 = ∑ k ∈ s, T k x ^ 2 := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    refine (Finset.sum_eq_single k (fun k' hk' hne => ?_) (fun hk'' => absurd hk hk'')).trans ?_
    · rcases hdisj k hk k' hk' (Ne.symm hne) x with h | h
      · simp [h]
      · simp [h]
    · ring
  have hsum : ∑ x, (∑ k ∈ s, T k x) ^ 2 = ∑ k ∈ s, ∑ x, T k x ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => hpt x)]
    exact Finset.sum_comm
  have hN : ∀ k ∈ s, 0 ≤ ∑ x, T k x ^ 2 := fun k _ => Finset.sum_nonneg (fun x _ => sq_nonneg _)
  -- Cauchy-Schwarz: (∑ √n_k)² ≤ card s · ∑ n_k
  have hCS : (∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2)) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ∑ x, T k x ^ 2 := by
    have h : (∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2)) ^ 2
        ≤ (s.card : ℝ) * ∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [Finset.sum_congr rfl (fun k hk => Real.sq_sqrt (hN k hk))] at h
    exact h
  rw [hsum]
  calc ∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2)
      ≤ |∑ k ∈ s, Real.sqrt (∑ x, T k x ^ 2)| := le_abs_self _
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ k ∈ s, ∑ x, T k x ^ 2) := Real.abs_le_sqrt hCS
    _ = Real.sqrt s.card * Real.sqrt (∑ k ∈ s, ∑ x, T k x ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

theorem rmx_laminar_lower {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K : ℝ), 0 < K →
      RmxSynML C → RmxLaminar (rmxMulSupp C) → RmxOriented C → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨N0, hN0⟩ := str_lower_asymp_syn (a := a) (c := c) (ε := ε) ha hc hε
  refine ⟨N0, fun m hm C K hK hml hlam hor hσ hsp => ?_⟩
  exact hN0 m hm C (rmxLamSplit C) K hK (rmx_laminar_structuredSyn C hml hlam hor) hσ hsp

end GwExponent.Algebra
