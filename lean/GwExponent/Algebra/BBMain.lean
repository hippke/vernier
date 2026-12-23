-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.BBLevel
import GwExponent.Algebra.BBRelNorm
import GwExponent.Algebra.PipeFootInst

/-!
# Bonami-Beckner level inequality: `LevelBound` holds (part BB, headline)

Source: `ROUTING.md`, "Individual test estimate"; target `PipeFootInst.LevelBound`
(`∀ j, 1 ≤ j → j < s → √(degNormSq f j) ≤ A j * (E₀ f + τ)`).

* `levelBound_holds_r`: for `0 < r ≤ 1`, `τ > 0`, `0 ≤ f ≤ 1`, every `s`:
  `LevelBound f s (j ↦ (1/r)^{j/2} τ^{1/(1+r) - 1}) τ`.
* `levelBound_holds` (ROUTING's parametrisation `r = 1/L`): for `L ≥ 1`, `τ > 0`, `0 ≤ f ≤ 1`:
  `LevelBound f s (j ↦ L^{j/2} τ^{-1/(L+1)}) τ`. Since `τ^{-1/(L+1)} = exp(ln(1/τ)/(L+1))`, for
  `τ = n^{-K}` and `L + 1 ≥ ln n` (ROUTING: `L = log n`) the constant is at most `e^K L^{j/2}`, as in the notes.
* `levelBound_indicator`: the same for an indicator `f = 1[T]` (the form used by `lift_isFootprint_rel`).
No hypothesis.

Proof plan.
* `levelBound_holds_r`: fix `j`; `bb_level hr0 hr1 f hf0 j`; then
  `cubeNorm (1+r) f ≤ (E₀ f)^{(1+r)⁻¹}` (`cubeNorm_le_mean_rpow (by linarith)`) `≤ τ^{(1+r)⁻¹-1}(E₀ f + τ)`
  (`rpow_inv_le_rel (by linarith) (expect_null_nonneg hf0) hτ`); multiply by `(r⁻¹)^{j/2} ≥ 0` (`Real.rpow_nonneg`)
  and reassociate (`mul_assoc`).
* `levelBound_holds`: `levelBound_holds_r` with `r = L⁻¹` (`0 < L⁻¹ ≤ 1`: `inv_pos`, `inv_le_one_of_one_le₀`);
  `(L⁻¹)⁻¹ = L` (`inv_inv`) and `(1 + L⁻¹)⁻¹ - 1 = -(L+1)⁻¹` (`field_simp; ring`, `L + 1 ≠ 0`); `LevelBound` is
  unfolded and the constants rewritten with `congr`/`convert ... using 3`.
* `levelBound_indicator`: `levelBound_holds` with `f = 1[T]` (`split_ifs <;> norm_num`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem levelBound_holds_r {r τ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hτ : 0 < τ) (f : (ι → Bool) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (s : ℕ) :
    LevelBound f s (fun j => r⁻¹ ^ ((j : ℝ) / 2) * τ ^ ((1 + r)⁻¹ - 1)) τ := by
  intro j _ _
  dsimp only
  -- level inequality: `√‖f_j‖² ≤ (1/r)^{j/2} ‖f‖_{1+r}`
  have h1 := bb_level hr0 hr1 f hf0 j
  -- the `(1+r)`-norm is bounded by the mean, to the power `(1+r)⁻¹`
  have h2 : cubeNorm (1 + r) f ≤ (expect nullLaw f) ^ (1 + r)⁻¹ :=
    cubeNorm_le_mean_rpow (by linarith) f hf0 hf1
  -- the elementary inequality turns the power of the mean into a relative bound
  have h3 : (expect nullLaw f) ^ (1 + r)⁻¹ ≤ τ ^ ((1 + r)⁻¹ - 1) * (expect nullLaw f + τ) :=
    rpow_inv_le_rel (by linarith) (expect_null_nonneg hf0) hτ
  have hc : 0 ≤ r⁻¹ ^ ((j : ℝ) / 2) := Real.rpow_nonneg (inv_nonneg.2 hr0.le) _
  calc Real.sqrt (degNormSq f j)
      ≤ r⁻¹ ^ ((j : ℝ) / 2) * cubeNorm (1 + r) f := h1
    _ ≤ r⁻¹ ^ ((j : ℝ) / 2) * (τ ^ ((1 + r)⁻¹ - 1) * (expect nullLaw f + τ)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hc
    _ = r⁻¹ ^ ((j : ℝ) / 2) * τ ^ ((1 + r)⁻¹ - 1) * (expect nullLaw f + τ) :=
        (mul_assoc _ _ _).symm

/-- **Bonami-Beckner level inequality** (ROUTING.md): `‖f_j‖ ≤ L^{j/2} τ^{-1/(L+1)} (E₀ f + τ)` for `0 ≤ f ≤ 1`. -/
theorem levelBound_holds {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) (f : (ι → Bool) → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (s : ℕ) :
    LevelBound f s (fun j => L ^ ((j : ℝ) / 2) * τ ^ (-(L + 1)⁻¹)) τ := by
  have hL0 : 0 < L := by linarith
  have hLne : L ≠ 0 := hL0.ne'
  have hL1ne : L + 1 ≠ 0 := by linarith
  -- apply the level bound with the exponent `r = L⁻¹`
  have hr0 : 0 < L⁻¹ := inv_pos.2 hL0
  have hr1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have h := levelBound_holds_r hr0 hr1 hτ f hf0 hf1 s
  -- rewrite `(L⁻¹)⁻¹ = L` and `(1 + L⁻¹)⁻¹ - 1 = -(L+1)⁻¹`
  have e1 : (L⁻¹)⁻¹ = L := inv_inv L
  have e2 : (1 + L⁻¹)⁻¹ - 1 = -(L + 1)⁻¹ := by
    field_simp
    ring
  unfold LevelBound at h ⊢
  intro j hj1 hjs
  have hj := h j hj1 hjs
  simp only [e1, e2] at hj
  exact hj

theorem levelBound_indicator {L τ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) (T : (ι → Bool) → Bool) (s : ℕ) :
    LevelBound (fun x => if T x then (1 : ℝ) else 0) s
      (fun j => L ^ ((j : ℝ) / 2) * τ ^ (-(L + 1)⁻¹)) τ := by
  exact levelBound_holds hL hτ (fun x => if T x then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
    (fun x => by split_ifs <;> norm_num) s

end GwExponent.Algebra
