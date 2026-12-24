-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxBoxPower

/-!
# Yx: the explicit converse transfer, Boolean LATTICE test -> digital GW BOX test (package)

For every Boolean test circuit `Bc` (data `2n` signs) and parameters `S ≥ 1`, `R`, `T`, `r`, `q` with `S³ R ≤ 2^q`,
copy amplitude `h ≥ 0` with `√2 2^q h ≤ √n/2`, and every format `b`, the digital test `yxTest m b q S R T r Bc`:
* has `(b+1) 2n` data bits and at most `yxCost m q S R T r |Bc|` gates;
* has null acceptance EXACTLY `combAcc thrOr (const α₀)` (`α₀ = boolNull Bc`), at most `S³ R/(4(T - Rα₀)²)` if `Rα₀ < T`;
* has BOX-prior acceptance at Gaussian amplitude `√π 2^q h` at least `(Δ/2)(1 - R/(4(Rτ - T)²)) - yxErr` whenever
  `Δ = boolAlt m h Bc - α₀ > 0`, `τ ≤ α₀ + Δ/2 - yoLabelErr h (1/S)`, `T < R τ` and `R/(4(Rτ-T)²) ≤ 1`.

Proof plan. `yx_test_fields`; `yx_test_null`; `yx_thr_null` (`J = S³`, `α = α₀ ∈ [0,1]`: `boolNull` is an expectation of
`accR ∈ [0,1]` under `nullLaw`: `yw_accR_mem`, `yo_prodLaw_sum`, `Finset.sum_le_sum`); `yx_box_power`. Casts:
`((S ^ 3 : ℕ) : ℝ) = (S : ℝ) ^ 3` (`Nat.cast_pow`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private theorem yxe_null_mem {m : ℕ} (B : RCirc) :
    0 ≤ boolNull (m := m) B ∧ boolNull (m := m) B ≤ 1 := by
  have hn : (nullLaw (ι := CIdx m) : (CIdx m → Bool) → ℝ) = prodLaw (fun _ : CIdx m => (0 : ℝ)) := rfl
  have hb : ∀ j : CIdx m, |(fun _ : CIdx m => (0 : ℝ)) j| < 1 := fun j => by norm_num
  have hpos : ∀ x, 0 ≤ nullLaw (ι := CIdx m) x := fun x => by
    rw [hn]; exact (yo_prodLaw_pos _ hb x).le
  have hsum : ∑ x, nullLaw (ι := CIdx m) x = 1 := by
    rw [hn]; exact yo_prodLaw_sum _
  have hf : ∀ x : CIdx m → Bool, 0 ≤ accR B (bBits (m := m) x) ∧ accR B (bBits (m := m) x) ≤ 1 :=
    fun x => yw_accR_mem B _
  unfold boolNull expect
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hpos x) (hf x).1
  · calc ∑ x : CIdx m → Bool, nullLaw (ι := CIdx m) x * accR B (bBits (m := m) x)
        ≤ ∑ x : CIdx m → Bool, nullLaw (ι := CIdx m) x := Finset.sum_le_sum fun x _ => by
          nlinarith [hpos x, (hf x).2]
      _ = 1 := hsum

theorem yx_bool_to_gw_box (m b q S R T r : ℕ) (hm : 1 ≤ m) (hS : 1 ≤ S) (hK : S ^ 3 * R ≤ 2 ^ q) {h : ℝ}
    (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) :
    (yxTest m b q S R T r Bc).N = (b + 1) * (2 * m ^ 3) ∧
      (yxTest m b q S R T r Bc).C.size ≤ yxCost m q S R T r Bc.C.size ∧
      dNull m b (yxTest m b q S R T r Bc) = combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T) (fun _ => boolNull (m := m) Bc) ∧
      ((R : ℝ) * boolNull (m := m) Bc < T →
        dNull m b (yxTest m b q S R T r Bc) ≤ (S : ℝ) ^ 3 * yxCheb R (T - R * boolNull (m := m) Bc)) ∧
      (∀ τ : ℝ, 0 < boolAlt m h Bc - boolNull (m := m) Bc →
        τ ≤ boolNull (m := m) Bc + (boolAlt m h Bc - boolNull (m := m) Bc) / 2 - yoLabelErr h (1 / (S : ℝ)) →
        (T : ℝ) < R * τ → yxCheb R (R * τ - T) ≤ 1 →
        (boolAlt m h Bc - boolNull (m := m) Bc) / 2 * (1 - yxCheb R (R * τ - T)) - yxErr m q S R r h ≤
          dAltBox m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc)) := by
  obtain ⟨hN, hsz⟩ := yx_test_fields m b q S R T r Bc
  have hnull := yx_test_null m b q S R T r hm hK Bc hB
  have hmem := yxe_null_mem (m := m) Bc
  refine ⟨hN, hsz, hnull, ?_, ?_⟩
  · intro hT
    rw [hnull]
    have := yx_thr_null (S ^ 3) R T hmem.1 hmem.2 hT
    push_cast at this
    exact this
  · intro τ hΔ hτ hT hc
    exact yx_box_power m b q S R T r hm hS hK Bc hB h0 hh hΔ hτ hT hc

end GwPaper.Yw
