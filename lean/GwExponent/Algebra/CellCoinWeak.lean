-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.WeakBlock

/-!
# The weak-block lemma for coin mixtures of rectangle transcripts (package `CellCoinWeak`)

Source: CELL.md Lemma 4.1 ("T a finite-valued function of (x, U) with U public coins … κ(U, T) ≤ C_ST(Λ H₀(T | U) + …)"),
in the gap form of `Streaming.weak_block` (log-cardinality, gap squared).

* `cell_coin_weak`: if `acc = Σ_u w_u · G_u(H_u(x))` with `w` a probability vector, each `H_u` a rectangle transcript into
  `T` and `0 ≤ G_u ≤ 1`, then `(Σ_u w_u · gap_u)² ≤ 4 Λ log|T| + 100 Σ_b v_b²`.
* `cell_exists_ge_avg`: some coin has `a_u ≥ Σ_u' w_u' a_u'` (used to pick one transcript for the chirp instance).

Proof plan. Jensen: `(Σ w a)² ≤ Σ w a²` (`inner_mul_le_norm_mul_norm`, or `Finset.sum_mul_sq_le_sq_mul_sq` with
`√w`, `√w a`; `Σ w = 1`), then `weak_block` for each `u`, `Finset.sum_le_sum`, `Finset.sum_mul`.
`cell_exists_ge_avg`: by contradiction, `Finset.sum_lt_sum_of_nonempty` with weights (`U` nonempty since `Σ w = 1`);
cf. `RereadCond.exists_hardwire_gap`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jensen for a probability vector: `(∑ w d)² ≤ ∑ w d²`. -/
private lemma sq_weighted_sum_le {U : Type*} [Fintype U] (w d : U → ℝ) (hw0 : ∀ u, 0 ≤ w u)
    (hw1 : ∑ u, w u = 1) : (∑ u, w u * d u) ^ 2 ≤ ∑ u, w u * d u ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset U) (r := fun u => w u * d u)
    (f := w) (g := fun u => w u * d u ^ 2) (fun u _ => hw0 u)
    (fun u _ => mul_nonneg (hw0 u) (sq_nonneg _)) (fun u _ => by ring_nf; rfl)
  rw [hw1, one_mul] at h
  exact h

theorem cell_coin_weak {κ Θ T U : Type*} [Fintype κ] [DecidableEq κ] [Fintype Θ] [Nonempty Θ]
    [Fintype T] [DecidableEq T] [Fintype U] (blk : ι → κ) (w : U → ℝ) (hw0 : ∀ u, 0 ≤ w u)
    (hw1 : ∑ u, w u = 1) (H : U → (ι → Bool) → T) (hH : ∀ u, RectTranscript blk (H u))
    (μ : Θ → ι → ℝ) (hμ : ∀ θ j, |μ θ j| ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a : ι → ℝ, (∑ θ, (∑ j, μ θ j * a j) ^ 2) / Fintype.card Θ ≤ Λ * ∑ j, a j ^ 2)
    (v : κ → ℝ) (hv : ∀ θ b, ∑ j ∈ univ.filter (fun j => blk j = b), μ θ j ^ 2 ≤ v b)
    (hv1 : ∀ b, v b ≤ 1) (G : U → T → ℝ) (hG : ∀ u t, 0 ≤ G u t ∧ G u t ≤ 1) :
    (∑ u, w u * (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x)))) ^ 2 ≤
      4 * Λ * Real.log (Fintype.card T) + 100 * ∑ b, v b ^ 2 := by
  set B := 4 * Λ * Real.log (Fintype.card T) + 100 * ∑ b, v b ^ 2 with hB
  have hd : ∀ u, (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x))) ^ 2 ≤ B :=
    fun u => weak_block blk (H u) (hH u) μ hμ hΛ0 hΛ v hv hv1 (G u) (hG u)
  calc (∑ u, w u * (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x)))) ^ 2
      ≤ ∑ u, w u * (mixExpect μ (fun x => G u (H u x)) - expect nullLaw (fun x => G u (H u x))) ^ 2 :=
        sq_weighted_sum_le w _ hw0 hw1
    _ ≤ ∑ u, w u * B := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hd u) (hw0 u)
    _ = B := by rw [← Finset.sum_mul, hw1, one_mul]

theorem cell_exists_ge_avg {U : Type*} [Fintype U] (w : U → ℝ) (hw0 : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1)
    (a : U → ℝ) : ∃ u, ∑ u', w u' * a u' ≤ a u := by
  by_contra h
  simp only [not_exists, not_le] at h
  set m := ∑ u', w u' * a u' with hm
  -- the weights `w u * (m - a u)` are nonnegative and sum to `m - m = 0`
  have hsum : ∑ u, w u * (m - a u) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← hm, sub_self]
  have hnn : ∀ u ∈ (univ : Finset U), 0 ≤ w u * (m - a u) := fun u _ =>
    mul_nonneg (hw0 u) (sub_nonneg.2 (h u).le)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  have hw : ∀ u, w u = 0 := fun u => by
    rcases mul_eq_zero.mp (hzero u (mem_univ u)) with h0 | h0
    · exact h0
    · exact absurd h0 (sub_pos.2 (h u)).ne'
  simp [hw] at hw1

end GwExponent.Algebra
