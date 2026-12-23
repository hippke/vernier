-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSketchRect

/-!
# A sketch pass is a rectangle transcript of per-block partial sketches (package `NuSketchBlk`)

Source: TL.md Cor 2.3 proof step 3 ("for an (L) pass, the start state is on the board, and column `c` writes
`W_t(σ_t)_{C_c} x_{C_c}`. These are `r_t` integers in `[-qM, qM]`").

Statement `nus_sketch_transcript`: for an `r × ι` matrix with entries `wval (W i j) ∈ [-M, M]` and blocks of at most
`ℓ` coordinates there is a rectangular `H : (ι → Bool) → (κ → Fin r → Fin (2ℓM+1))` and `g` with
`(fun i => ∑_j wval (W i j) zsgn (x j)) = g (H x)`.

Proof plan. Block partial sums `s b x i = ∑_{j : blk j = b} wval (W i j) zsgn (x j)` satisfy `|s| ≤ ℓ M`
(`Finset.abs_sum_le_sum_abs`, `|wval| ≤ M`: `Fin.is_lt`, `|zsgn| = 1`, block card `≤ ℓ`). Encode
`enc z = ⟨(z + ℓM).toNat, _⟩ : Fin (2ℓM+1)` (in range by the bound; `Int.toNat_lt`), decode `dec a = (a : ℤ) - ℓM`
with `dec (enc z) = z` on the range (`Int.toNat_of_nonneg`). `H x b i = enc (s b x i)` is rectangular by
`nus_rect_local` (each `s b` reads only block `b`; `Finset.sum_congr`). `g t i = ∑_b dec (t b i)`, and
`∑_j = ∑_b ∑_{j ∈ block b}` (`Finset.sum_fiberwise`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Block-`b` partial sum `s b x i = ∑_{j : blk j = b} wval (W i j) zsgn (x j)` of the sketch products. -/
private def nusBlkSum {r M : ℕ} (W : Fin r → ι → Fin (2 * M + 1)) (blk : ι → κ) (x : ι → Bool) (b : κ)
    (i : Fin r) : ℤ :=
  ∑ j ∈ univ.filter (fun j => blk j = b), wval (W i j) * zsgn (x j)

/-- A single sketch product lies in `[-M, M]`: `wval` is in `[-M, M]` and `zsgn` is `±1`. -/
private lemma nusTerm_abs_le {M : ℕ} (a : Fin (2 * M + 1)) (b : Bool) :
    |wval a * zsgn b| ≤ (M : ℤ) := by
  have h1 : -(M : ℤ) ≤ wval a ∧ wval a ≤ (M : ℤ) := by
    unfold wval
    have := a.isLt
    constructor <;> omega
  have hz : zsgn b = 1 ∨ zsgn b = -1 := by
    unfold zsgn
    split <;> simp
  rw [abs_le]
  rcases hz with h | h <;> rw [h] <;> constructor <;> linarith [h1.1, h1.2]

omit [DecidableEq ι] [Fintype κ] in
/-- A block partial sum is bounded by `ℓ M` when the block has at most `ℓ` coordinates. -/
private lemma nusBlkSum_abs_le {r M ℓ : ℕ} (W : Fin r → ι → Fin (2 * M + 1)) (blk : ι → κ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) (x : ι → Bool) (b : κ) (i : Fin r) :
    |nusBlkSum W blk x b i| ≤ (ℓ : ℤ) * M := by
  unfold nusBlkSum
  calc |∑ j ∈ univ.filter (fun j => blk j = b), wval (W i j) * zsgn (x j)|
      ≤ ∑ j ∈ univ.filter (fun j => blk j = b), |wval (W i j) * zsgn (x j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ univ.filter (fun j => blk j = b), (M : ℤ) :=
        Finset.sum_le_sum (fun j _ => nusTerm_abs_le (W i j) (x j))
    _ = ((univ.filter (fun j => blk j = b)).card : ℤ) * M := by
        simp [Finset.sum_const]
    _ ≤ (ℓ : ℤ) * M := by
        have := hℓ b
        have hM : (0 : ℤ) ≤ M := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hM

/-- Encoding of a bounded integer as a level of `Fin (2 ℓ M + 1)`: `z ↦ (z + ℓ M) mod (2 ℓ M + 1)`. -/
private def nusEnc (ℓ M : ℕ) (z : ℤ) : Fin (2 * ℓ * M + 1) :=
  ⟨(z + (ℓ : ℤ) * M).toNat % (2 * ℓ * M + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Decoding of a level of `Fin (2 ℓ M + 1)` back to an integer in `[-ℓ M, ℓ M]`. -/
private def nusDec (ℓ M : ℕ) (a : Fin (2 * ℓ * M + 1)) : ℤ :=
  (a.val : ℤ) - (ℓ : ℤ) * M

/-- Decoding inverts encoding on the bounded range `|z| ≤ ℓ M`. -/
private lemma nusDec_enc {ℓ M : ℕ} (z : ℤ) (hz : |z| ≤ (ℓ : ℤ) * M) :
    nusDec ℓ M (nusEnc ℓ M z) = z := by
  have hb := abs_le.mp hz
  have hnn : 0 ≤ z + (ℓ : ℤ) * M := by linarith [hb.1]
  have hlt : (z + (ℓ : ℤ) * M).toNat < 2 * ℓ * M + 1 := by
    have h : ((z + (ℓ : ℤ) * M).toNat : ℤ) < ((2 * ℓ * M + 1 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      push_cast
      linarith [hb.2]
    exact_mod_cast h
  unfold nusDec nusEnc
  simp only
  rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  ring

omit [DecidableEq ι] in
theorem nus_sketch_transcript (r M ℓ : ℕ) (W : Fin r → ι → Fin (2 * M + 1)) (blk : ι → κ)
    (hℓ : ∀ b, (univ.filter (fun j => blk j = b)).card ≤ ℓ) :
    ∃ H : (ι → Bool) → (κ → Fin r → Fin (2 * ℓ * M + 1)), RectTranscript blk H ∧
      ∃ g : (κ → Fin r → Fin (2 * ℓ * M + 1)) → (Fin r → ℤ),
        ∀ x, (fun i => ∑ j, wval (W i j) * zsgn (x j)) = g (H x) := by
  refine ⟨fun x b i => nusEnc ℓ M (nusBlkSum W blk x b i), ?_,
    fun t i => ∑ b, nusDec ℓ M (t b i), ?_⟩
  · -- rectangularity: each block coordinate `b` only reads the input on block `b`
    refine nus_rect_local blk (fun b x i => nusEnc ℓ M (nusBlkSum W blk x b i)) ?_
    intro b x y hxy
    funext i
    have hsum : nusBlkSum W blk x b i = nusBlkSum W blk y b i := by
      unfold nusBlkSum
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [hxy j hj.2]
    simp only [hsum]
  · intro x
    funext i
    simp only
    calc ∑ j, wval (W i j) * zsgn (x j)
        = ∑ b, nusBlkSum W blk x b i := by
          unfold nusBlkSum
          exact (Finset.sum_fiberwise univ blk (fun j => wval (W i j) * zsgn (x j))).symm
      _ = ∑ b, nusDec ℓ M (nusEnc ℓ M (nusBlkSum W blk x b i)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [nusDec_enc _ (nusBlkSum_abs_le W blk hℓ x b i)]

end GwExponent.Algebra
