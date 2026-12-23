-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValLowDeg
import GwExponent.Algebra.ValChirpBasics
import GwExponent.Algebra.ChirpFrame

/-!
# Lemma 4 for the chirp at `J = 4` (package `ValChirpLowDeg`)

Statements (under `ChirpBoxCount8 C`, the only chirp-specific analytic input; `m ≥ 1`, `h ≥ 1`):
* `chirp_frames`: frame bounds at the word lengths `q_j j ∈ {8, 8, 9, 8}` (`j = 1..4`) with constants
  `chirpK C m h j = 729 C h^{2 q_j j}/m⁶` (part A's `chirp_frame`, all lengths `≥ 8`).
* `lCount_chirp_le`: for `0 < δ ≤ 1`: `m⁶ · lCount (chirpK C m h) 4 δ ≤ 4 · 729 · C · h¹⁸ (4/δ)¹⁶`
  (VALIANT.md: "For J = 4 this is ≤ 4C h¹⁸ (4/δ)¹⁶", with `C_VALIANT = 729 C`).
* `lemma4_chirp`: a cube function of Walsh degree `≤ 4` on the chirp bits detects at level `δ √V`
  (`V ≥ Var₀ f`, `V > 0`) at most `4 · 729 · C · h¹⁸ (4/δ)¹⁶` of the `n²` labels.

Source: VALIANT.md 3.2, Lemmas 3-4; ORDERED.md (1); part A `ChirpFrame.lean`.

Proof plan.
1. `chirpK_nonneg`: `chirpBoxCount8_one_le` gives `C ≥ 0`; `h^{2k} = (h^k)² ≥ 0` (`pow_mul`, `sq_nonneg`);
   `div_nonneg`, `positivity`.
2. `chirp_frames`: `chirp_frame hC m hm h (qExp j * j) (le_qExp_mul _)`; `Finset.mem_Icc` gives `1 ≤ j`.
   The constant is `chirpK` by `rfl`/`unfold chirpK`.
3. `lCount_chirp_le`: `qExp 1 = 8`, `qExp 2 = 4`, `qExp 3 = 3`, `qExp 4 = 2` (`decide`/`rfl`);
   expand `∑_{j ∈ Icc 1 4}` (`Finset.sum_Icc_succ_top` or `decide`-able `Icc 1 4 = {1,2,3,4}`, `Finset.sum_insert`).
   Then with `u = 4/δ ≥ 4 ≥ 1` (`le_div_iff₀`) and `h ≥ 1`: `h¹⁶ ≤ h¹⁸`, `u^k ≤ u¹⁶` for `k ≤ 16`
   (`pow_le_pow_right₀`), `m⁶ · (729 C h^k / m⁶) = 729 C h^k` (`mul_div_cancel₀`, `m ≠ 0`). `nlinarith`/`gcongr`.
4. `lemma4_chirp`: `lowdeg_count` (ValLowDeg) with `J = 4`, `K = chirpK C m h` (steps 1-2), `card_label`,
   then step 3 with `δ`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The chirp frame constant is nonnegative: `C ≥ 0` (from `C ≥ 1`) and `h^{2k} = (h^k)² ≥ 0`. -/
theorem chirpK_nonneg {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (h : ℝ) (j : ℕ) : 0 ≤ chirpK C m h j := by
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have e : h ^ (2 * (qExp j * j)) = (h ^ (qExp j * j)) ^ 2 := by
    rw [← pow_mul, mul_comm]
  unfold chirpK
  rw [e]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _)) (by positivity)

/-- Frame bounds of the chirp at the word lengths `q_j · j`, `j = 1..4` (from `chirp_frame`, all lengths `≥ 8`). -/
theorem chirp_frames {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    ∀ j ∈ Icc 1 4, FrameBound (chirpMean m h) (qExp j * j) (chirpK C m h j) := by
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact chirp_frame hC m hm h (qExp j * j) (le_qExp_mul hj1)

/-- Monomial bound: for exponents `e ≤ 18`, `k ≤ 16` and `h ≥ 1`, `u ≥ 1`, the term `729 C h^e u^k` is at most
`729 C h^18 u^16`. -/
private lemma chirp_term_le {C h u : ℝ} (hC0 : 0 ≤ C) (hh : 1 ≤ h) (hu : 1 ≤ u) {e k : ℕ}
    (he : e ≤ 18) (hk : k ≤ 16) :
    729 * C * h ^ e * u ^ k ≤ 729 * C * h ^ 18 * u ^ 16 := by
  have h1 : h ^ e ≤ h ^ 18 := pow_le_pow_right₀ hh he
  have h2 : u ^ k ≤ u ^ 16 := pow_le_pow_right₀ hu hk
  have hpos : (0 : ℝ) ≤ 729 * C := mul_nonneg (by norm_num) hC0
  have hue : 0 ≤ u ^ k := pow_nonneg (by linarith) k
  have hhe : 0 ≤ h ^ 18 := pow_nonneg (by linarith) 18
  calc 729 * C * h ^ e * u ^ k = (729 * C) * h ^ e * u ^ k := by ring
    _ ≤ (729 * C) * h ^ 18 * u ^ k := by gcongr
    _ ≤ (729 * C) * h ^ 18 * u ^ 16 := by gcongr

/-- Clearing the denominator `m⁶` of one term of `lCount` for the chirp. -/
private lemma chirp_term_eq (C : ℝ) (m : ℕ) (hm : 1 ≤ m) (h u : ℝ) (j : ℕ) :
    (m : ℝ) ^ 6 * (chirpK C m h j * u ^ (2 * qExp j)) =
      729 * C * h ^ (2 * (qExp j * j)) * u ^ (2 * qExp j) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold chirpK
  field_simp

theorem lCount_chirp_le {C : ℝ} (hC0 : 0 ≤ C) (m : ℕ) (hm : 1 ≤ m) {h δ : ℝ} (hh : 1 ≤ h)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (m : ℝ) ^ 6 * lCount (chirpK C m h) 4 δ ≤ 4 * 729 * C * h ^ 18 * (4 / δ) ^ 16 := by
  have hu : 1 ≤ (4 : ℝ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hsum : (m : ℝ) ^ 6 * lCount (chirpK C m h) 4 δ =
      ∑ j ∈ Icc 1 4, 729 * C * h ^ (2 * (qExp j * j)) * ((4 : ℝ) / δ) ^ (2 * qExp j) := by
    unfold lCount
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← chirp_term_eq C m hm h ((4 : ℝ) / δ) j]
    norm_num
  rw [hsum]
  calc ∑ j ∈ Icc 1 4, 729 * C * h ^ (2 * (qExp j * j)) * ((4 : ℝ) / δ) ^ (2 * qExp j)
      ≤ ∑ _j ∈ Icc 1 4, 729 * C * h ^ 18 * ((4 : ℝ) / δ) ^ 16 := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj' : 1 ≤ j ∧ j ≤ 4 := Finset.mem_Icc.mp hj
        obtain ⟨hj1, hj4⟩ := hj'
        interval_cases j <;> exact chirp_term_le hC0 hh hu (by decide) (by decide)
    _ = 4 * 729 * C * h ^ 18 * (4 / δ) ^ 16 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        norm_num
        ring

/-- **VALIANT.md Lemma 4 for the chirp, `J = 4`.** -/
theorem lemma4_chirp {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 1 ≤ h)
    (f : (CIdx m → Bool) → ℝ) (hdeg : ∀ S : Finset (CIdx m), 4 < S.card → walsh f S = 0)
    {V δ : ℝ} (hV : 0 < V) (hfV : nullVar f ≤ V) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((univ.filter (fun θ => δ * Real.sqrt V ≤ |shift (chirpMean m h) f θ|)).card : ℝ) ≤
      4 * 729 * C * h ^ 18 * (4 / δ) ^ 16 := by
  have hC0 : 0 ≤ C := le_trans zero_le_one (chirpBoxCount8_one_le hC)
  have hcard := lowdeg_count (chirpMean m h) f (J := 4) (by norm_num) hdeg hV hfV hδ
    (chirpK C m h) (fun j _ => chirpK_nonneg hC m h j) (chirp_frames hC m hm h)
  rw [card_label, Nat.cast_pow] at hcard
  exact hcard.trans (lCount_chirp_le hC0 m hm hh hδ hδ1)

end GwExponent.Algebra
