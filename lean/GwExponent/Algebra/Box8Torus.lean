-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Tq

/-!
# Box8 (part C): from the torus box of `ChirpBoxCount8` to at most 8 real boxes

Difficulty: medium.

Statement: for `m ≥ 1`, every sign pattern `e` and shift `z`, the tuples `l : Fin 8 → Fin (m³)` with
`fract(tupleVec (chirpVec m) e l d - z d) < 1/M_d` for all `d` number at most
`∑_{κ : Fin 3 → Fin 2} cnt8 (m³) e (torusCorner z κ) (wch m)`.

Plan.
1. `chirp_tupleVec_eq`: `tupleVec (chirpVec m) e l d = mom8 (m^3) e (fun k => (l k : ℕ)) d / 16`
   (unfold `tupleVec`, `chirpVec`, `ctime`, `mom8`, `tq`; `Nat.cast_pow`; `Finset.sum_div`; `ring`).
2. `abs_mom8_le`: for `l ∈ grid8 n`, `|mom8 n e l d| ≤ 4`: triangle inequality
   (`Finset.abs_sum_le_sum_abs`), `|esgn| = 1`, `|tq|^(d+1) ≤ (1/2)^(d+1) ≤ 1/2` (`abs_tq_le`,
   `pow_le_pow_left₀`), `8 · 1/2 = 4`.
3. `torus_le_real`: put `y = mom8/16 ∈ [-1/4, 1/4]`, `K = ⌊y - z_d⌋`, `k₀ = ⌊-1/4 - z_d⌋`; then
   `K ∈ {k₀, k₀ + 1}` (`Int.floor_le`, `Int.lt_floor_add_one`, `Int.floor_mono`; the interval
   `[-1/4 - z, 1/4 - z]` has length `1/2 < 1`), and `Int.fract (y - z) = y - z - K < 1/M_d` gives
   `16(z + K) ≤ mom8 < 16(z + K) + 16/M_d`, i.e. `inBox (torusCorner z κ) (wch m)` with
   `κ_d = K - k₀ ∈ Fin 2` (`chirpM`, `wch`: `16 / m^(d+1)`, `Nat.cast_pow`).
   The set is contained in the union over `κ` of the images of the real-box sets under the
   injective map `l ↦ (fun k => (l k : ℕ))` (`Fin.val_injective`); conclude with
   `Finset.card_biUnion_le` and `Finset.card_le_card_of_injOn` (or `card_image_le` + `subset`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The chirp phase vector is the unscaled moment vector divided by `16`. -/
theorem chirp_tupleVec_eq (m : ℕ) (e : Fin 8 → Bool) (l : Fin 8 → Fin (m ^ 3)) (d : Fin 3) :
    tupleVec (chirpVec m) e l d = mom8 (m ^ 3) e (fun k => (l k : ℕ)) d / 16 := by
  simp only [tupleVec, chirpVec, mom8]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ctime, tq]
  push_cast
  ring

/-- On the grid `grid8 n`, every moment is bounded by `4` in absolute value. -/
theorem abs_mom8_le (n : ℕ) (hn : 0 < n) (e : Fin 8 → Bool) (l : Fin 8 → ℕ) (hl : l ∈ grid8 n)
    (d : Fin 3) : |mom8 n e l d| ≤ 4 := by
  have hl' : ∀ k, l k < n := by
    have h := hl
    simp only [grid8, Fintype.mem_piFinset, Finset.mem_range] at h
    exact h
  have hterm : ∀ k : Fin 8, |esgn (e k) * tq n (l k) ^ ((d : ℕ) + 1)| ≤ 1 / 2 := by
    intro k
    have ht : |tq n (l k)| ≤ 1 / 2 := abs_tq_le n (l k) hn (hl' k)
    have hs : |esgn (e k)| = 1 := by
      unfold esgn
      split_ifs <;> simp
    rw [abs_mul, hs, one_mul, abs_pow]
    exact (pow_le_of_le_one (abs_nonneg _) (by linarith) (by omega)).trans ht
  unfold mom8
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin 8, |esgn (e k) * tq n (l k) ^ ((d : ℕ) + 1)| ≤ ∑ _k : Fin 8, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 4 := by norm_num

/-- Window lemma: for `|y| ≤ 1/4` the floor `⌊y - z⌋` is one of the two integers
`⌊-1/4 - z⌋` and `⌊-1/4 - z⌋ + 1`. -/
private lemma box8t_floor_window (y z : ℝ) (hy : |y| ≤ 1 / 4) :
    ∃ c : Fin 2, ((c : ℕ) : ℤ) = ⌊y - z⌋ - ⌊-1 / 4 - z⌋ := by
  have hy' := abs_le.mp hy
  have hlo : ⌊-1 / 4 - z⌋ ≤ ⌊y - z⌋ := Int.floor_mono (by linarith [hy'.1])
  have hhi : ⌊y - z⌋ < ⌊-1 / 4 - z⌋ + 2 := by
    rw [Int.floor_lt]
    have h1 := Int.sub_one_lt_floor (-1 / 4 - z)
    push_cast
    linarith [hy'.2]
  rcases (show ⌊y - z⌋ - ⌊-1 / 4 - z⌋ = 0 ∨ ⌊y - z⌋ - ⌊-1 / 4 - z⌋ = 1 by omega) with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨1, by rw [h]; simp⟩

/-- Chirp moments of a tuple of chirp times are at most `1/4` in absolute value. -/
private lemma box8t_abs_tupleVec_le (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool)
    (l : Fin 8 → Fin (m ^ 3)) (d : Fin 3) :
    |tupleVec (chirpVec m) e l d| ≤ 1 / 4 := by
  have hn : 0 < m ^ 3 := pow_pos (by omega) 3
  have hmem : (fun k => (l k : ℕ)) ∈ grid8 (m ^ 3) := by
    simp only [grid8, Fintype.mem_piFinset, Finset.mem_range]
    intro k
    exact (l k).isLt
  have h := abs_mom8_le (m ^ 3) hn e (fun k => (l k : ℕ)) hmem d
  rw [chirp_tupleVec_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  linarith

theorem torus_le_real (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (z : Fin 3 → ℝ) :
    ((univ : Finset (Fin 8 → Fin (m ^ 3))).filter
      (fun l => ∀ d, Int.fract (tupleVec (chirpVec m) e l d - z d) < 1 / (chirpM m d : ℝ))).card
      ≤ ∑ κ : Fin 3 → Fin 2, cnt8 (m ^ 3) e (torusCorner z κ) (wch m) := by
  -- every torus tuple lies in the piece indexed by its floor offsets `κ`
  have hcover : ((univ : Finset (Fin 8 → Fin (m ^ 3))).filter
      (fun l => ∀ d, Int.fract (tupleVec (chirpVec m) e l d - z d) < 1 / (chirpM m d : ℝ))) ⊆
      (univ : Finset (Fin 3 → Fin 2)).biUnion (fun κ =>
        (univ : Finset (Fin 8 → Fin (m ^ 3))).filter (fun l =>
          (∀ d, Int.fract (tupleVec (chirpVec m) e l d - z d) < 1 / (chirpM m d : ℝ)) ∧
          ∀ d, ((κ d : ℕ) : ℤ) = ⌊tupleVec (chirpVec m) e l d - z d⌋ - ⌊-1 / 4 - z d⌋)) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hex : ∀ d, ∃ c : Fin 2,
        ((c : ℕ) : ℤ) = ⌊tupleVec (chirpVec m) e l d - z d⌋ - ⌊-1 / 4 - z d⌋ :=
      fun d => box8t_floor_window (tupleVec (chirpVec m) e l d) (z d)
        (box8t_abs_tupleVec_le m hm e l d)
    choose κ hκ using hex
    rw [Finset.mem_biUnion]
    exact ⟨κ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2, hκ⟩⟩
  refine (Finset.card_le_card hcover).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum fun κ _ => ?_
  unfold cnt8
  refine Finset.card_le_card_of_injOn (fun l => fun k => (l k : ℕ)) ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_filter] at hl
    rw [Finset.mem_coe, Finset.mem_filter]
    dsimp only
    obtain ⟨_, hfr, hκ⟩ := hl
    refine ⟨?_, ?_⟩
    · simp only [grid8, Fintype.mem_piFinset, Finset.mem_range]
      intro k
      exact (l k).isLt
    · intro d
      have hmom : mom8 (m ^ 3) e (fun k => (l k : ℕ)) d = 16 * tupleVec (chirpVec m) e l d := by
        rw [chirp_tupleVec_eq]
        ring
      have hfr' := hfr d
      unfold Int.fract at hfr'
      have hF : ((⌊tupleVec (chirpVec m) e l d - z d⌋ : ℤ) : ℝ) ≤
          tupleVec (chirpVec m) e l d - z d := Int.floor_le _
      have hκR : ((κ d : ℕ) : ℝ) = ((⌊tupleVec (chirpVec m) e l d - z d⌋ : ℤ) : ℝ) -
          ((⌊-1 / 4 - z d⌋ : ℤ) : ℝ) := by
        have h := congrArg (fun x : ℤ => (x : ℝ)) (hκ d)
        push_cast at h
        linarith
      have hP : (1 : ℝ) / (chirpM m d : ℝ) = 1 / ((m : ℝ) ^ ((d : ℕ) + 1)) := by
        simp [chirpM]
      have hw : wch m d = 16 * (1 / ((m : ℝ) ^ ((d : ℕ) + 1))) := by
        unfold wch
        ring
      have hcorner : torusCorner z κ d =
          16 * (z d + ((⌊tupleVec (chirpVec m) e l d - z d⌋ : ℤ) : ℝ)) := by
        unfold torusCorner
        rw [hκR]
        ring
      rw [hmom, hcorner, hw]
      rw [hP] at hfr'
      constructor <;> linarith
  · intro a _ b _ h
    exact funext fun k => Fin.ext (congrFun h k)

end GwExponent.Algebra
