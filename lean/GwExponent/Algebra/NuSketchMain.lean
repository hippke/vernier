-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchCol
import GwExponent.Algebra.NuSketchGap
import GwExponent.Algebra.NuSketchChirpCore
import GwExponent.Algebra.NuSketchChunk

/-!
# TL Cor 2.3 for the Boolean chirp: sketch passes in any orders plus one common nonlinear order (`NuSketchMain`)

Source: TL.md Cor 2.3: any number of linear-sketch passes (any orders, adaptive sketch matrices with integer entries
in `[-M, M]`) and arbitrary passes in one common order `π` or its reverse, `S = log₂|St|` bits of state:
`p_* S + ∑_t r_t log₂(2qM+1) ≥ c ζ⁴ n/h¹⁰`. Gap form (`Δ` = acceptance gap; the notes' `ζ⁴` corresponds to the
`Δ⁸`-type constant `rereadC Δ · Δ²`); no hypothesis on the chirp. `n = m³`.

Statements.
* `nus_sketch_bound` (any blocks of `≤ ℓ` coordinates, any order): `rereadC Δ · n/h⁶ ≤ Mm.cost blk π ℓ`.
* `nus_sketch_chunk` (chunks of `q` positions of `π`): `rereadC Δ · n/h⁶ ≤ (|π|/q + 1) · Mm.ucost q`.
* `nus_sketch_explicit` (TL's final form, explicit constant): if `h⁴ ≤ Δ² n/1600`, then with
  `q = ⌊Δ² n/(1600 h⁴)⌋`: `rereadC Δ · Δ²/9600 · n/h¹⁰ ≤ p_* log₂|St| + ∑_t r_t log₂(2qM_t+1)` (`= Mm.ucost q`).
Numerics (`nu_numerics/out_test_nu.txt`): `(2n)/q + 1 ≤ 9600 h⁴/Δ²` on 2·10⁵ random `(m, h, Δ)` (max ratio 0.667),
chunk sizes and switch counts on 500 random orders.

Proof plan.
* `nus_sketch_bound`: `nus_transcript` (T, H, g); `g' t = if Mm.accept (g t) then 1 else 0`;
  `Mm.acc π = g' ∘ H`; `nus_chirp_rect` with this `H`, then `log₂|T| ≤ cost`.
* `nus_sketch_chunk`: `nus_sketch_bound` with `blk = chunk π q`, `ℓ = q` (`nus_chunk_card`, `hqh`); termwise
  `MPass.cost (chunk π q) π q P ≤ (|π|/q + 1) · MPass.ucost q P`: stream passes by `nus_chunk_switches` and
  `log₂|St| ≥ 0` (`St` inhabited by `Mm.init`, `Real.logb_nonneg`), sketch passes with equality
  (`Fintype.card_fin`); `List.sum_le_sum` over `Mm.passes`, `List.sum_map_mul_left`.
* `nus_sketch_explicit`: `x = Δ² n/(1600 h⁴) ≥ 1`, `q = ⌊x⌋ ≥ max 1 (x/2)` (`Nat.floor_le`, `Nat.lt_floor_add_one`),
  `q ≤ x ≤ n`, `hβ` from `h² ≤ h⁴ ≤ Δ² n/1600 ≤ Δ² n/128`, `q h⁴ ≤ Δ² n/1600`; `|π| = 2n` (`nus_length_eq`,
  `Fintype.card_prod`); `(2n)/q + 1 ≤ 3n/q ≤ 6n/x = 9600 h⁴/Δ²` (`Nat.div_le_self`-type, `Nat.cast_div_le`);
  `ucost ≥ 0`; combine with `nus_sketch_chunk` (`div_le_iff₀`, `field_simp`, `nlinarith`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Every per-pass cost is nonnegative: a sketch pass costs `r log₂(2qM+1) ≥ 0`, a stream pass `log₂|St| ≥ 0`
(the state space contains `Mm.init`). -/
private lemma nsm_ucost_nonneg {ι St : Type} [Fintype St] (Mm : MMachine ι St) (q : ℕ) : 0 ≤ Mm.ucost q := by
  unfold MMachine.ucost
  apply List.sum_nonneg
  intro x hx
  obtain ⟨P, _, rfl⟩ := List.mem_map.1 hx
  cases P with
  | sketch r M W F =>
    simp only [MPass.ucost]
    have hq0 : (0 : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by positivity
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by linarith))
  | stream step rev =>
    simp only [MPass.ucost]
    have : Nonempty St := ⟨Mm.init⟩
    exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)

theorem nus_sketch_bound {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) {κ : Type} [Fintype κ] [DecidableEq κ] (blk : CIdx m → κ)
    (ℓ : ℕ) (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ)
    (hℓh : (ℓ : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) {St : Type} [Fintype St] [DecidableEq St]
    (Mm : MMachine (CIdx m) St) (π : List (CIdx m)) (hgap : Δ ≤ mGap (chirpMean m h) Mm π) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ Mm.cost blk π ℓ := by
  obtain ⟨T, hTf, hTd, H, hH, hlog, g, hg⟩ := nus_transcript Mm π blk ℓ hℓ
  -- acceptance indicator as a function of the transcript
  have hg01 : ∀ t : T, 0 ≤ (if Mm.accept (g t) then (1 : ℝ) else 0) ∧
      (if Mm.accept (g t) then (1 : ℝ) else 0) ≤ 1 := fun t => by
    split_ifs <;> norm_num
  have hacc : Mm.acc π = fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0) := by
    funext x
    unfold MMachine.acc
    rw [hg x]
  have hgap' : Δ ≤ mixExpect (chirpMean m h) (fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0))
      - expect nullLaw (fun x => (if Mm.accept (g (H x)) then (1 : ℝ) else 0)) := by
    unfold mGap at hgap
    rw [hacc] at hgap
    exact hgap
  exact (nus_chirp_rect hΔ hΔ1 m hm h hh hβ blk ℓ hℓ hℓh H hH
    (fun t => if Mm.accept (g t) then (1 : ℝ) else 0) hg01 hgap').trans hlog

theorem nus_sketch_chunk {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128) (π : List (CIdx m)) (hnd : π.Nodup) (hall : ∀ j, j ∈ π)
    {q : ℕ} (hq : 1 ≤ q) (hqh : (q : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3)
    {St : Type} [Fintype St] [DecidableEq St] (Mm : MMachine (CIdx m) St)
    (hgap : Δ ≤ mGap (chirpMean m h) Mm π) :
    rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ ((π.length / q + 1 : ℕ) : ℝ) * Mm.ucost q := by
  have hq' : 1 ≤ q := hq
  -- termwise: a pass costs at most `K` times its per-chunk cost, `K = |π|/q + 1` chunks
  have hpass : ∀ P : MPass (CIdx m) St,
      MPass.cost (chunk π q) π q P ≤ ((π.length / q + 1 : ℕ) : ℝ) * MPass.ucost q P := by
    intro P
    cases P with
    | sketch r M W F =>
      simp only [MPass.cost, MPass.ucost, Fintype.card_fin]
      apply le_of_eq
      push_cast
      ring
    | stream step rev =>
      simp only [MPass.cost, MPass.ucost]
      have hL : 0 ≤ Real.logb 2 (Fintype.card St) := by
        have : Nonempty St := ⟨Mm.init⟩
        exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)
      have hs : switches (chunk π q) π + 1 ≤ π.length / q + 1 := by
        have := nus_chunk_switches π hnd hall hq'
        omega
      have hs' : ((switches (chunk π q) π + 1 : ℕ) : ℝ) ≤ ((π.length / q + 1 : ℕ) : ℝ) := by
        exact_mod_cast hs
      exact mul_le_mul_of_nonneg_right hs' hL
  have hsum : Mm.cost (chunk π q) π q ≤ ((π.length / q + 1 : ℕ) : ℝ) * Mm.ucost q := by
    unfold MMachine.cost MMachine.ucost
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (fun P _ => hpass P)
  exact (nus_sketch_bound hΔ hΔ1 m hm h hh hβ (chunk π q) q (nus_chunk_card π hnd hall hq')
    hqh Mm π hgap).trans hsum

theorem nus_sketch_explicit {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 1 ≤ h)
    (hh4 : h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3) (π : List (CIdx m)) (hnd : π.Nodup) (hall : ∀ j, j ∈ π)
    {St : Type} [Fintype St] [DecidableEq St] (Mm : MMachine (CIdx m) St)
    (hgap : Δ ≤ mGap (chirpMean m h) Mm π) :
    rereadC Δ * Δ ^ 2 / 9600 * (m : ℝ) ^ 3 / h ^ 10 ≤
      Mm.ucost (Nat.floor (Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * h ^ 4))) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hΔ2le : Δ ^ 2 ≤ 1 := by nlinarith
  have hh0 : h ≠ 0 := by linarith
  have h4pos : 0 < h ^ 4 := pow_pos (by linarith) 4
  have h4ne : h ^ 4 ≠ 0 := h4pos.ne'
  have hh4one : (1 : ℝ) ≤ h ^ 4 := one_le_pow₀ hh
  have hh2one : (1 : ℝ) ≤ h ^ 2 := one_le_pow₀ hh
  -- the chunk length `x = Δ² m³ / (1600 h⁴)` and its floor `q`
  set x : ℝ := Δ ^ 2 * (m : ℝ) ^ 3 / (1600 * h ^ 4) with hx_def
  have hxe : x * (1600 * h ^ 4) = Δ ^ 2 * (m : ℝ) ^ 3 := by
    rw [hx_def]
    field_simp
  have hx1 : 1 ≤ x := by
    rw [hx_def, le_div_iff₀ (mul_pos (by norm_num) h4pos)]
    linarith
  have hxN : x ≤ (m : ℝ) ^ 3 := by
    rw [hx_def, div_le_iff₀ (mul_pos (by norm_num) h4pos)]
    nlinarith [mul_nonneg hN.le (sub_nonneg.2 hΔ2le), mul_nonneg hN.le (sub_nonneg.2 hh4one)]
  set q : ℕ := Nat.floor x with hq_def
  have hq1 : 1 ≤ q := Nat.le_floor (by exact_mod_cast hx1)
  have hqx : (q : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxq : x < q + 1 := Nat.lt_floor_add_one x
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hxq2 : x ≤ 2 * q := by linarith
  have hqN : (q : ℝ) ≤ (m : ℝ) ^ 3 := hqx.trans hxN
  -- hypotheses of the chunk theorem
  have hqh : (q : ℝ) * h ^ 4 ≤ Δ ^ 2 / 1600 * (m : ℝ) ^ 3 := by
    have h1 : (q : ℝ) * h ^ 4 ≤ x * h ^ 4 := mul_le_mul_of_nonneg_right hqx h4pos.le
    have h2 : x * h ^ 4 = Δ ^ 2 * (m : ℝ) ^ 3 / 1600 := by linarith [hxe]
    linarith
  have hβ : h ^ 2 / (m : ℝ) ^ 3 ≤ Δ ^ 2 / 128 := by
    rw [div_le_iff₀ hN]
    have hh2 : h ^ 2 ≤ h ^ 4 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg Δ) hN.le]
  have hc := nus_sketch_chunk hΔ hΔ1 m hm h hh hβ π hnd hall hq1 hqh Mm hgap
  -- number of chunks: `|π| = 2 m³` and `q ≥ x/2`
  have hcard : Fintype.card (CIdx m) = m ^ 3 * 2 := by
    simp [CIdx, Fintype.card_prod]
  have hlen : π.length = m ^ 3 * 2 := by
    rw [nus_length_eq π hnd hall, hcard]
  have hlenR : (π.length : ℝ) = 2 * (m : ℝ) ^ 3 := by
    rw [hlen]
    push_cast
    ring
  have hK1 : ((π.length / q : ℕ) : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 3 / q := by
    have hdiv : ((π.length / q : ℕ) : ℝ) ≤ (π.length : ℝ) / q := Nat.cast_div_le
    rw [hlenR] at hdiv
    have h2 : 1 ≤ (m : ℝ) ^ 3 / q := (one_le_div hq0).2 hqN
    have h3 : 3 * (m : ℝ) ^ 3 / q = 2 * (m : ℝ) ^ 3 / q + (m : ℝ) ^ 3 / q := by ring
    linarith
  have hK2 : 3 * (m : ℝ) ^ 3 / q ≤ 9600 * h ^ 4 / Δ ^ 2 := by
    rw [div_le_div_iff₀ hq0 hΔ2]
    have hm2 : Δ ^ 2 * (m : ℝ) ^ 3 ≤ 3200 * h ^ 4 * q := by
      have h1 := mul_le_mul_of_nonneg_right hxq2 h4pos.le
      linarith [hxe]
    nlinarith [hm2]
  have hKle : ((π.length / q + 1 : ℕ) : ℝ) ≤ 9600 * h ^ 4 / Δ ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [hK1, hK2]
  -- combine with the chunk bound
  have hU := nsm_ucost_nonneg Mm q
  have hKU : ((π.length / q + 1 : ℕ) : ℝ) * Mm.ucost q ≤ 9600 * h ^ 4 / Δ ^ 2 * Mm.ucost q :=
    mul_le_mul_of_nonneg_right hKle hU
  have hmain : rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 ≤ 9600 * h ^ 4 / Δ ^ 2 * Mm.ucost q := hc.trans hKU
  have hpos : 0 ≤ Δ ^ 2 / (9600 * h ^ 4) := by positivity
  have hm3 := mul_le_mul_of_nonneg_right hmain hpos
  have e1 : rereadC Δ * Δ ^ 2 / 9600 * (m : ℝ) ^ 3 / h ^ 10
      = rereadC Δ * (m : ℝ) ^ 3 / h ^ 6 * (Δ ^ 2 / (9600 * h ^ 4)) := by
    field_simp
  have e2 : 9600 * h ^ 4 / Δ ^ 2 * Mm.ucost q * (Δ ^ 2 / (9600 * h ^ 4)) = Mm.ucost q := by
    field_simp
  rw [e1]
  rw [e2] at hm3
  exact hm3

end GwExponent.Algebra
