-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinShift
import GwExponent.Algebra.Box8Torus

/-!
# Window tuples: from a torus box to at most 8 real boxes (package `WinTorus`)

Difficulty: medium (a near-verbatim copy of part-C `torus_le_real`).

Statement: for `m ≥ 1`, every sign pattern `e` and shift `z`, the 8-tuples of window samples
`l : Fin 8 → IntL m a nA` with `fract(tupleVec (chirpVec ∘ val) e l d - z d) < 1/M_d` for all `d` number at most
`∑_{κ : Fin 3 → Fin 2} wcnt8 (m³) a nA e (torusCorner z κ) (wch m)`.
Source: part-C `Box8Torus` (FACTORS Lemma 1.1 (c), see `WinDefs`).

Proof plan. Copy the proof of `torus_le_real` (Box8Torus.lean, lines 94-155) with the letter type
`IntL m a nA` and `wcnt8` in place of `Fin (m³)` and `cnt8`:
1. `tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l = tupleVec (chirpVec m) e (fun k => (l k).1)` (`rfl`
   after `unfold tupleVec`), so `chirp_tupleVec_eq` gives `mom8 (m³) e (fun k => ((l k).1 : ℕ)) d / 16`.
2. `|tupleVec … d| ≤ 1/4`: `abs_mom8_le` (the tuple `fun k => ((l k).1 : ℕ)` is in `grid8 (m³)` by
   `Fin.isLt`), divide by `16`. The private part-C lemmas `box8t_floor_window`, `box8t_abs_tupleVec_le` are
   not exported: re-prove the floor window as a local `have` (its proof is 12 lines: `Int.floor_mono`,
   `Int.floor_lt`, `Int.sub_one_lt_floor`, then `⟨⟨(⌊y - z⌋ - ⌊-1/4 - z⌋).toNat, _⟩, _⟩` with `omega`).
3. Cover by the `8` pieces `κ` (`choose κ hκ`), `Finset.card_biUnion_le`, and in each piece
   `Finset.card_le_card_of_injOn (fun l k => ((l k).1 : ℕ))` into the `wcnt8` filter set: window membership by
   `mem_wgrid8` and `(l k).2`; the box inequalities exactly as in `torus_le_real` (`linarith`);
   injectivity `funext k; Subtype.ext (Fin.ext (congrFun h k))`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem wtorus_le_real (m : ℕ) (hm : 1 ≤ m) (a nA : ℕ) (e : Fin 8 → Bool) (z : Fin 3 → ℝ) :
    ((univ : Finset (Fin 8 → IntL m a nA)).filter
      (fun l => ∀ d, Int.fract (tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d) <
        1 / (chirpM m d : ℝ))).card
      ≤ ∑ κ : Fin 3 → Fin 2, wcnt8 (m ^ 3) a nA e (torusCorner z κ) (wch m) := by
  -- the chirp phase vector of window letters is the unscaled moment vector divided by `16`
  have hT : ∀ (l : Fin 8 → IntL m a nA) (d : Fin 3),
      tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d
        = mom8 (m ^ 3) e (fun k => ((l k).1 : ℕ)) d / 16 := by
    intro l d
    simp only [tupleVec, chirpVec, mom8]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ctime, tq]
    push_cast
    ring
  -- every chirp moment of a window tuple is at most `1/4` in absolute value
  have hmomb : ∀ (l : Fin 8 → IntL m a nA) (d : Fin 3),
      |tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d| ≤ 1 / 4 := by
    intro l d
    have hn : 0 < m ^ 3 := pow_pos (by omega) 3
    have hmem : (fun k => ((l k).1 : ℕ)) ∈ grid8 (m ^ 3) := by
      simp only [grid8, Fintype.mem_piFinset, Finset.mem_range]
      intro k
      exact (l k).1.isLt
    have h := abs_mom8_le (m ^ 3) hn e (fun k => ((l k).1 : ℕ)) hmem d
    rw [hT, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  -- window lemma: for `|y| ≤ 1/4` the floor `⌊y - w⌋` is `⌊-1/4 - w⌋` or that plus one
  have hfloor : ∀ (y w : ℝ), |y| ≤ 1 / 4 →
      ∃ c : Fin 2, ((c : ℕ) : ℤ) = ⌊y - w⌋ - ⌊-1 / 4 - w⌋ := by
    intro y w hy
    have hy' := abs_le.mp hy
    have hlo : ⌊-1 / 4 - w⌋ ≤ ⌊y - w⌋ := Int.floor_mono (by linarith [hy'.1])
    have hhi : ⌊y - w⌋ < ⌊-1 / 4 - w⌋ + 2 := by
      rw [Int.floor_lt]
      have h1 := Int.sub_one_lt_floor (-1 / 4 - w)
      push_cast
      linarith [hy'.2]
    rcases (show ⌊y - w⌋ - ⌊-1 / 4 - w⌋ = 0 ∨ ⌊y - w⌋ - ⌊-1 / 4 - w⌋ = 1 by omega) with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
  -- every window torus tuple lies in the piece indexed by its floor offsets `κ`
  have hcover : ((univ : Finset (Fin 8 → IntL m a nA)).filter
      (fun l => ∀ d, Int.fract (tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d) <
        1 / (chirpM m d : ℝ))) ⊆
      (univ : Finset (Fin 3 → Fin 2)).biUnion (fun κ =>
        (univ : Finset (Fin 8 → IntL m a nA)).filter (fun l =>
          (∀ d, Int.fract (tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d) <
            1 / (chirpM m d : ℝ)) ∧
          ∀ d, ((κ d : ℕ) : ℤ) = ⌊tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d⌋
            - ⌊-1 / 4 - z d⌋)) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hex : ∀ d, ∃ c : Fin 2,
        ((c : ℕ) : ℤ) = ⌊tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d⌋
          - ⌊-1 / 4 - z d⌋ :=
      fun d => hfloor _ (z d) (hmomb l d)
    choose κ hκ using hex
    rw [Finset.mem_biUnion]
    exact ⟨κ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2, hκ⟩⟩
  refine (Finset.card_le_card hcover).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  refine Finset.sum_le_sum fun κ _ => ?_
  unfold wcnt8
  refine Finset.card_le_card_of_injOn (fun l => fun k => ((l k).1 : ℕ)) ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_filter] at hl
    rw [Finset.mem_coe, Finset.mem_filter]
    dsimp only
    obtain ⟨_, hfr, hκ⟩ := hl
    refine ⟨?_, ?_⟩
    · rw [mem_wgrid8]
      intro k
      exact (l k).2
    · intro d
      have hmom : mom8 (m ^ 3) e (fun k => ((l k).1 : ℕ)) d
          = 16 * tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d := by
        rw [hT]
        ring
      have hfr' := hfr d
      unfold Int.fract at hfr'
      have hF : ((⌊tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d⌋ : ℤ) : ℝ) ≤
          tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d := Int.floor_le _
      have hκR : ((κ d : ℕ) : ℝ) =
          ((⌊tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d⌋ : ℤ) : ℝ) -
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
          16 * (z d + ((⌊tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d⌋ : ℤ) : ℝ)) := by
        unfold torusCorner
        rw [hκR]
        ring
      rw [hmom, hcorner, hw]
      rw [hP] at hfr'
      constructor <;> linarith
  · intro x _ y _ h
    exact funext fun k => Subtype.ext (Fin.ext (congrFun h k))

end GwExponent.Algebra
