-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ValDefs

/-!
# Chirp constants for part B (package `ValChirpBasics`)

Statements.
* `card_label`: `card (Label m) = m⁶` (`= n²`).
* `chirpBoxCount8_one_le`: `ChirpBoxCount8 C → 1 ≤ C` (at `m = 1` the box at the phase vector of any tuple
  contains that tuple). So `C > 0` and the divisions by `C` in the corollaries are not vacuous.
* `timeWeight_chirp_le`: `ρ_l(μ_θ) = h²/n + (h⁴/n²) cos² sin² ≤ (h²/n)(1 + h²/(4n)) = r²` (VALIANT.md Lemma 1).
* `chirpR2_nonneg`, `chirpR2_le`: `0 ≤ r²`, and `r² ≤ 5 h² / (4 n)` when `h² ≤ n`.
* `le_qExp_mul`: `8 ≤ ⌈8/j⌉ · j` for `j ≥ 1`.

Source: VALIANT.md 3.2 (definition of `r²`, Lemma 1), 3.3; CONTEXT.md sect. 1 (`n² = m⁶` labels).

Proof plan.
1. `card_label`: `Fintype.card_prod`, `Fintype.card_fin`, `ring`.
2. `chirpBoxCount8_one_le`: specialise `hC 1 le_rfl (fun _ => true) (tupleVec (chirpVec 1) (fun _ => true) l₀)`
   with `l₀ = fun _ => ⟨0, by norm_num⟩`. `l₀` lies in the filter: `sub_self`, `Int.fract_zero`,
   `chirpM 1 d = 1` (`one_pow`), `0 < 1/1`. So `1 ≤ card` (`Finset.card_pos`, `Nat.one_le_cast`), and the bound
   is `C * 1^18 = C` (`one_pow`, `mul_one`, `Nat.cast_one`).
3. `timeWeight_chirp_le`: unfold `timeWeight`, `chirpMean` (the `if` on `(l,0).2 = 0` / `(l,1).2 = 0`:
   `Fin.one_eq_zero_iff`, `decide`); `mul_pow`, `div_pow`, `Real.sq_sqrt` (`n = m³ ≥ 0`);
   `cos² + sin² = 1` (`Real.cos_sq_add_sin_sq`); `cos² sin² ≤ 1/4` from `(cos² - sin²)² ≥ 0` and
   `cos² + sin² = 1` (`nlinarith`). Then `unfold chirpR2; field_simp; nlinarith` or a direct `calc`.
4. `chirpR2_nonneg`: `positivity`. `chirpR2_le`: `h²/(4n) ≤ 1/4` (`div_le_div_iff₀`, `hm`), `mul_le_mul_of_nonneg_left`.
5. `le_qExp_mul`: `qExp j * j = ((j+7)/j) * j`; `Nat.div_add_mod (j+7) j` and `Nat.mod_lt` give
   `(j+7)/j * j > j + 7 - j = 7`; `omega` after `have := Nat.div_add_mod (j + 7) j; have := Nat.mod_lt (j+7) hj`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem card_label (m : ℕ) : Fintype.card (Label m) = m ^ 6 := by
  simp only [Label, Fintype.card_prod, Fintype.card_fin]
  ring

theorem chirpBoxCount8_one_le {C : ℝ} (hC : ChirpBoxCount8 C) : 1 ≤ C := by
  let l₀ : Fin 8 → Fin (1 ^ 3) := fun _ => ⟨0, by norm_num⟩
  let z := tupleVec (chirpVec 1) (fun _ => true) l₀
  have hb := hC 1 le_rfl (fun _ => true) z
  have hpos : 0 < ((Finset.univ : Finset (Fin 8 → Fin (1 ^ 3))).filter
      (fun l => ∀ d, Int.fract (tupleVec (chirpVec 1) (fun _ => true) l d - z d)
        < 1 / ((chirpM 1 d : ℕ) : ℝ))).card := by
    apply Finset.card_pos.mpr
    refine ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => ?_⟩⟩
    have h0 : tupleVec (chirpVec 1) (fun _ => true) l₀ d - z d = 0 := sub_eq_zero.mpr rfl
    rw [h0, Int.fract_zero]
    simp [chirpM]
  have h1 := (Nat.one_le_cast (α := ℝ)).mpr hpos
  have h2 := h1.trans hb
  simpa using h2

theorem timeWeight_chirp_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (l : Fin (m ^ 3)) :
    timeWeight (chirpMean m h θ) l ≤ chirpR2 m h := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hs : Real.sqrt ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 3 := Real.sq_sqrt hn.le
  have e0 : ((l, (0 : Fin 2)) : CIdx m).2 = 0 := rfl
  have e1 : ((l, (1 : Fin 2)) : CIdx m).2 ≠ 0 := (by decide : (1 : Fin 2) ≠ 0)
  have hx : ∀ x : ℝ, (h / Real.sqrt ((m : ℝ) ^ 3) * x) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 * x ^ 2 := by
    intro x
    rw [mul_pow, div_pow, hs]
  have hc := Real.cos_sq_add_sin_sq (cphase m θ l)
  have hcs : Real.cos (cphase m θ l) ^ 2 * Real.sin (cphase m θ l) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.cos (cphase m θ l) ^ 2 - Real.sin (cphase m θ l) ^ 2)]
  have ha : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  unfold timeWeight chirpMean chirpR2
  simp only [e1, ↓reduceIte]
  simp only [hx]
  have hq : h ^ 2 / (4 * (m : ℝ) ^ 3) = h ^ 2 / (m : ℝ) ^ 3 / 4 := by ring
  rw [hq]
  set a := h ^ 2 / (m : ℝ) ^ 3 with ha_def
  have hsum : a * Real.cos (cphase m θ l) ^ 2 + a * Real.sin (cphase m θ l) ^ 2 = a := by
    rw [← mul_add, hc, mul_one]
  have hprod : a * Real.cos (cphase m θ l) ^ 2 * (a * Real.sin (cphase m θ l) ^ 2) ≤ a * a / 4 := by
    have := mul_le_mul_of_nonneg_left hcs (mul_self_nonneg a)
    calc _ = (a * a) * (Real.cos (cphase m θ l) ^ 2 * Real.sin (cphase m θ l) ^ 2) := by ring
      _ ≤ a * a * (1 / 4) := this
      _ = a * a / 4 := by ring
  nlinarith [hsum, hprod]

theorem chirpR2_nonneg (m : ℕ) (h : ℝ) : 0 ≤ chirpR2 m h := by
  unfold chirpR2
  positivity

theorem chirpR2_le (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hhm : h ^ 2 ≤ (m : ℝ) ^ 3) :
    chirpR2 m h ≤ 5 * h ^ 2 / (4 * (m : ℝ) ^ 3) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hr : h ^ 2 / (4 * (m : ℝ) ^ 3) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ha : 0 ≤ h ^ 2 / (m : ℝ) ^ 3 := by positivity
  have h5 : 5 * h ^ 2 / (4 * (m : ℝ) ^ 3) = h ^ 2 / (m : ℝ) ^ 3 * (5 / 4) := by
    ring
  unfold chirpR2
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left hr ha]

theorem le_qExp_mul {j : ℕ} (hj : 1 ≤ j) : 8 ≤ qExp j * j := by
  have h1 := Nat.div_add_mod (j + 7) j
  have h2 := Nat.mod_lt (j + 7) (by omega : 0 < j)
  unfold qExp
  rw [mul_comm]
  generalize (j + 7) / j = q at *
  generalize (j + 7) % j = r at *
  omega

end GwExponent.Algebra
