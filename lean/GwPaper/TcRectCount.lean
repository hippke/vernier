-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TcIntCount
import GwPaper.TcFiber

/-!
# TcRectCount: shifted upper-triangular lattice points in a box (package of sub-part Tc, group Ct)

Statements:
* `tc_mulVec_upper`: for upper-triangular `A` the coordinates of `A v` are `A₂₂ v₂`, `A₁₁ v₁ + A₁₂ v₂`,
  `A₀₀ v₀ + A₀₁ v₁ + A₀₂ v₂`;
* `tc_rect_count_aux` (restated as the headline `tc_rect_count` in `TcMain`): the points `O + A (c + s)`,
  `c ∈ ℤ³`, of an upper-triangular generator `A` (diagonal non-zero) inside the box `[blo, bhi]` number at most
  `∏_d (⌊(bhi_d - blo_d)/|A_dd|⌋₊ + 1)`, for every shift `s` (`planner_shapes._stage_box_count`, rectangular and
  `fftgrid` banks; `bank.c` geometry `θ = O + gen (N + s)`, gen upper triangular).

Proof plans.
* `tc_mulVec_upper` (5-10 lines): `simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA 1 0 (by decide),
  hA 2 0 (by decide), hA 2 1 (by decide)]`.
* `tc_rect_count_aux` (40-80 lines): `rw [Fin.prod_univ_three]`; apply `tc_card_fiber3 S n₀ n₁ n₂` with
  `n_d = ⌊(bhi d - blo d)/|A d d|⌋₊ + 1`, then reorder the product (`mul_comm`, `mul_assoc`; the goal is
  `n₀ * n₁ * n₂`). The three hypotheses, each from `tc_card_int_scaled` with `α = A d d` (`hAd d`):
  - `h2`: elements `j = c 2` of `S.image (· 2)` satisfy `(O 2 + A 2 2 * s 2) + A 2 2 * j ∈ Icc (blo 2) (bhi 2)`
    (`hS c hc 2`, `tc_mulVec_upper`, `ring_nf`);
  - `h1 b`: elements `j = c 1` with `c 2 = b` satisfy `(O 1 + A 1 1 * s 1 + A 1 2 * (b + s 2)) + A 1 1 * j ∈ Icc ..`;
  - `h0 a b`: elements `j = c 0` with `c 1 = a`, `c 2 = b` satisfy
    `(O 0 + A 0 0 * s 0 + A 0 1 * (a + s 1) + A 0 2 * (b + s 2)) + A 0 0 * j ∈ Icc ..`.
  Membership in an image: `Finset.mem_image` gives the witness `c ∈ S` (with `Finset.mem_filter` for the fibres).
-/

open Matrix

namespace GwPaper.Ct

theorem tc_mulVec_upper (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i j, j < i → A i j = 0) (v : Fin 3 → ℝ) :
    (A *ᵥ v) 2 = A 2 2 * v 2 ∧ (A *ᵥ v) 1 = A 1 1 * v 1 + A 1 2 * v 2 ∧
      (A *ᵥ v) 0 = A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2 := by
  have h10 := hA 1 0 (by decide)
  have h20 := hA 2 0 (by decide)
  have h21 := hA 2 1 (by decide)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h21]

theorem tc_rect_count_aux (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i j, j < i → A i j = 0)
    (hAd : ∀ i, A i i ≠ 0) (O s blo bhi : Fin 3 → ℝ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ c ∈ S, ∀ d, O d + (A.mulVec (fun e => (c e : ℝ) + s e)) d ∈ Set.Icc (blo d) (bhi d)) :
    S.card ≤ ∏ d, (⌊(bhi d - blo d) / |A d d|⌋₊ + 1) := by
  classical
  rw [Fin.prod_univ_three]
  have key : ∀ c ∈ S, (O 2 + (A *ᵥ (fun e => (c e : ℝ) + s e)) 2 ∈ Set.Icc (blo 2) (bhi 2)) ∧
      (O 1 + (A *ᵥ (fun e => (c e : ℝ) + s e)) 1 ∈ Set.Icc (blo 1) (bhi 1)) ∧
      (O 0 + (A *ᵥ (fun e => (c e : ℝ) + s e)) 0 ∈ Set.Icc (blo 0) (bhi 0)) :=
    fun c hc => ⟨hS c hc 2, hS c hc 1, hS c hc 0⟩
  have hmul := tc_mulVec_upper A hA
  have h := tc_card_fiber3 S (⌊(bhi 0 - blo 0) / |A 0 0|⌋₊ + 1) (⌊(bhi 1 - blo 1) / |A 1 1|⌋₊ + 1)
    (⌊(bhi 2 - blo 2) / |A 2 2|⌋₊ + 1) ?_ ?_ ?_
  · calc S.card ≤ _ := h
      _ = _ := by ring
  · apply tc_card_int_scaled _ (O 2 + A 2 2 * s 2) (A 2 2) _ _ (hAd 2)
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    have := (key c hc).1
    rw [(hmul _).1] at this
    have e : O 2 + A 2 2 * s 2 + A 2 2 * (c 2 : ℝ) = O 2 + A 2 2 * ((c 2 : ℝ) + s 2) := by ring
    rw [e]; exact this
  · intro b
    apply tc_card_int_scaled _ (O 1 + A 1 1 * s 1 + A 1 2 * (b + s 2)) (A 1 1) _ _ (hAd 1)
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hcS, hcb⟩ := Finset.mem_filter.mp hc
    have := (key c hcS).2.1
    rw [(hmul _).2.1, hcb] at this
    have e : O 1 + A 1 1 * s 1 + A 1 2 * ((b : ℝ) + s 2) + A 1 1 * (c 1 : ℝ) =
        O 1 + (A 1 1 * ((c 1 : ℝ) + s 1) + A 1 2 * ((b : ℝ) + s 2)) := by ring
    rw [e]; exact this
  · intro a b
    apply tc_card_int_scaled _ (O 0 + A 0 0 * s 0 + A 0 1 * (a + s 1) + A 0 2 * (b + s 2)) (A 0 0) _ _ (hAd 0)
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hcS, hcab⟩ := Finset.mem_filter.mp hc
    obtain ⟨hca, hcb⟩ := hcab
    have := (key c hcS).2.2
    rw [(hmul _).2.2, hca, hcb] at this
    have e : O 0 + A 0 0 * s 0 + A 0 1 * ((a : ℝ) + s 1) + A 0 2 * ((b : ℝ) + s 2) + A 0 0 * (c 0 : ℝ) =
        O 0 + (A 0 0 * ((c 0 : ℝ) + s 0) + A 0 1 * ((a : ℝ) + s 1) + A 0 2 * ((b : ℝ) + s 2)) := by ring
    rw [e]; exact this

end GwPaper.Ct
