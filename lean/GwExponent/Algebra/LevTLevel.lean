-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevL1
import GwExponent.Algebra.LevTAlpha
import GwExponent.Algebra.CutSym
import GwExponent.Algebra.CutReindex
import GwExponent.Algebra.Unconditional

/-!
# Level-set lemma for subspaces of coefficient tensors (brief item 2, an addition to the notes)

Source: LEVELSET.md Def 1.1 (`E ‖α_V‖² ≤ dim V · Γ(V)`), sect. 4.1/4.2 (frame on a basis, then Markov),
Lemma 1.2 (c) (set-multilinear `j!` gain). **Addition:** the notes do not state this lemma separately.

Statements (`e : Fin R → (α → ι) → ℝ` with `OrthOrZero e`, i.e. orthonormal up to zero vectors):
* `lev_eθ_tAlphaSq_le`: `FrameBoundOn μ α K`, `0 ≤ K` ⇒ `E_θ ‖P_V m_θ‖² ≤ K R`.
* `lev_eθ_tAlphaSq_le_supp`: same with `FrameBoundSupp μ α P K` when every `e k` is supported on `P`.
* `levelset_tensor`: for `τ > 0`, `P(‖P_V m_θ‖² ≥ τ²) ≤ K R / τ²`.
* `levelset_tensor_chirp` (`m ≥ 1`, `j ≥ 8`, `α = Fin j`): `P(…) ≤ 729 Cbox8 h^{2j}/m⁶ · R / τ²`.
* `levelset_tensor_chirp_setML` (also `e k` set-multilinear for a colouring `χ : CIdx m → Fin j`):
  `P(…) ≤ 729 Cbox8 λ_j R / τ²`, `λ_j = lamJ m h j` (the `j!` gain).

Plan. `tAlphaSq = ∑_k tEval (e k) (μ θ)²`; `lev_eθ_sum`; frame per `k`: `E tEval(e_k)² ≤ K ‖e_k‖²`
and `‖e_k‖² ≤ 1` (`OrthOrZero`: `= 1` or `e k = 0`, `tNormSq 0 = 0`), `Finset.sum_le_card_nsmul`.
Level sets: `mean_levelset` with `lev_tAlphaSq_nonneg`. Chirp: `(frameBound_iff_on _ _ _).1 (chirp_frame_uncond m hm h j hj)`;
set-multilinear: `frameSupp_of_sym` with `g = χ`, `e = id` (injective), `card (Fin j) = j`
(`Fintype.card_fin`), `IsSection χ w ↔ IsSecOn χ id w` (by `rfl`/`Iff.rfl`), and
`729 Cbox8 h^{2j}/m⁶ / j! = 729 Cbox8 lamJ m h j` (`lamJ`, `field_simp`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

omit [DecidableEq ι] in
/-- A pairwise-orthogonal family with `OrthOrZero` has every member of squared norm at most one. -/
private theorem tNormSq_le_one_of_orthOrZero {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    {e : Fin R → (α → ι) → ℝ} (he : OrthOrZero e) (k : Fin R) : tNormSq (e k) ≤ 1 := by
  rcases he.2 k with h | h
  · unfold tNormSq
    exact h.le
  · unfold tNormSq
    rw [h]
    simp

omit [DecidableEq ι] in
/-- Summing a per-member bound `E_θ ⟨e_k, m_θ⟩² ≤ K` over `k` gives `E_θ ‖P_V m_θ‖² ≤ K R`. -/
private theorem eθ_tAlphaSq_le_of_terms {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ)
    {R : ℕ} {e : Fin R → (α → ι) → ℝ} {K : ℝ}
    (hterm : ∀ k, eθ (fun θ => tEval (e k) (μ θ) ^ 2) ≤ K) :
    eθ (tAlphaSq μ e) ≤ K * R := by
  have hsum : eθ (tAlphaSq μ e) = ∑ k, eθ (fun θ => tEval (e k) (μ θ) ^ 2) :=
    lev_eθ_sum univ (fun k θ => tEval (e k) (μ θ) ^ 2)
  rw [hsum]
  calc ∑ k, eθ (fun θ => tEval (e k) (μ θ) ^ 2) ≤ ∑ _k : Fin R, K :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = K * R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem lev_eθ_tAlphaSq_le {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {K : ℝ}
    (hK : FrameBoundOn μ α K) (hK0 : 0 ≤ K) {R : ℕ} {e : Fin R → (α → ι) → ℝ} (he : OrthOrZero e) :
    eθ (tAlphaSq μ e) ≤ K * R := by
  refine eθ_tAlphaSq_le_of_terms μ fun k => ?_
  exact (hK (e k)).trans (mul_le_of_le_one_right hK0 (tNormSq_le_one_of_orthOrZero he k))

theorem lev_eθ_tAlphaSq_le_supp {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ)
    (P : (α → ι) → Prop) {K : ℝ} (hK : FrameBoundSupp μ α P K) (hK0 : 0 ≤ K) {R : ℕ}
    {e : Fin R → (α → ι) → ℝ} (he : OrthOrZero e) (hsupp : ∀ k w, ¬ P w → e k w = 0) :
    eθ (tAlphaSq μ e) ≤ K * R := by
  refine eθ_tAlphaSq_le_of_terms μ fun k => ?_
  exact (hK (e k) (hsupp k)).trans (mul_le_of_le_one_right hK0 (tNormSq_le_one_of_orthOrZero he k))

theorem levelset_tensor {α : Type*} [Fintype α] [DecidableEq α] (μ : Θ → ι → ℝ) {K : ℝ}
    (hK : FrameBoundOn μ α K) (hK0 : 0 ≤ K) {R : ℕ} {e : Fin R → (α → ι) → ℝ} (he : OrthOrZero e)
    {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ tAlphaSq μ e θ)) ≤ K * R / τ ^ 2 := by
  exact mean_levelset (X := tAlphaSq μ e) (lev_tAlphaSq_nonneg μ e)
    (lev_eθ_tAlphaSq_le μ hK hK0 he) hτ

theorem levelset_tensor_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (hj : 8 ≤ j) {R : ℕ}
    {e : Fin R → (Fin j → CIdx m) → ℝ} (he : OrthOrZero e) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ tAlphaSq (chirpMean m h) e θ)) ≤
      729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 * R / τ ^ 2 := by
  have hK : FrameBoundOn (chirpMean m h) (Fin j) (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) :=
    (frameBound_iff_on _ _ _).1 (chirp_frame_uncond m hm h j hj)
  have hK0 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 := by
    have hh : 0 ≤ h ^ (2 * j) := Even.pow_nonneg (even_two_mul j) h
    have hC : (0 : ℝ) ≤ (Cbox8 : ℝ) := Nat.cast_nonneg _
    have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hh) hm6
  exact levelset_tensor (chirpMean m h) hK hK0 he hτ

theorem levelset_tensor_chirp_setML (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j : ℕ} (hj : 8 ≤ j)
    (χ : CIdx m → Fin j) {R : ℕ} {e : Fin R → (Fin j → CIdx m) → ℝ} (he : OrthOrZero e)
    (hset : ∀ k, SetML χ (e k)) {τ : ℝ} (hτ : 0 < τ) :
    lmass (univ.filter (fun θ => τ ^ 2 ≤ tAlphaSq (chirpMean m h) e θ)) ≤
      729 * (Cbox8 : ℝ) * lamJ m h j * R / τ ^ 2 := by
  have hK : FrameBoundOn (chirpMean m h) (Fin j) (729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6) :=
    (frameBound_iff_on _ _ _).1 (chirp_frame_uncond m hm h j hj)
  -- Symmetrised frame: coefficients supported on the sections of `χ`, constant `K / j!`.
  have hsym := frameSupp_of_sym (chirpMean m h) hK χ id Function.injective_id
  rw [Fintype.card_fin] at hsym
  have hsupp : ∀ k w, ¬ IsSecOn χ id w → e k w = 0 := fun k w hw =>
    hset k w (fun hs => hw hs)
  have hK0 : 0 ≤ 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 / (j.factorial : ℝ) := by
    have hh : 0 ≤ h ^ (2 * j) := Even.pow_nonneg (even_two_mul j) h
    have hC : (0 : ℝ) ≤ (Cbox8 : ℝ) := Nat.cast_nonneg _
    have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hh) hm6)
      (Nat.cast_nonneg _)
  have key := lev_eθ_tAlphaSq_le_supp (chirpMean m h) (IsSecOn χ id) hsym hK0 he hsupp
  have hconst : 729 * (Cbox8 : ℝ) * h ^ (2 * j) / (m : ℝ) ^ 6 / (j.factorial : ℝ)
      = 729 * (Cbox8 : ℝ) * lamJ m h j := by
    unfold lamJ
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp
  rw [hconst] at key
  exact mean_levelset (X := tAlphaSq (chirpMean m h) e) (lev_tAlphaSq_nonneg _ e) key hτ

end GwExponent.Algebra
