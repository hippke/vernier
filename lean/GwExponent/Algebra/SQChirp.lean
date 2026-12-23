-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SQUnaryVar
import GwExponent.Algebra.SQKProd
import GwExponent.Algebra.Unconditional
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.ValChirpBasics

/-!
# The chirp instance: analytic inputs without hypotheses (package `SQChirp`)

Source: SQ.md preamble ("|μ_θ(i)| ≤ β := h/√n and ‖μ_θ‖² = h²"; FB(j) with `C₀ = 729 · Cbox8`), proof of Cor 2.1
("|μ_{l,1} μ_{l,2}| ≤ h²/(2n)"), proof of Cor 2.3 ("‖g_θ‖² ≤ 2h²/n").
`n = m³`, `L = Fin (m^3)`, `Θ = Label m`, `μ = chirpMean m h`.

Statements.
* `sqC0_nonneg`; `label_nonempty`, `time_nonempty` (for `m ≥ 1`).
* `chirp_frame_sq`: `FrameBound (chirpMean m h) j (sqC0 h^{2j} / m^6)` for `j ≥ 8` (from `chirp_frame_uncond`).
* `chirp_time_sq`: `μ(l,0)² + μ(l,1)² = (h/√(m³))²`.
* `chirp_cross_le`: `∑_l (μ(l,0) μ(l,1))² ≤ (h²/(2√(m³)))²`.
* `chirp_abs_le_one`: `h² ≤ m³ → |μ i| ≤ 1`.
* `chirp_gsq_le`: `h² ≤ 4m³ → eθ_Z gDen² ≤ 2h²/m³`.

Proof plan.
* `chirp_frame_sq`: `chirp_frame_uncond m hm h j hj`, `sqC0 = 729 * Cbox8` by `rfl`/`unfold sqC0`.
* `label_nonempty`: `⟨(⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩)⟩` with `pow_pos`.
* `chirp_time_sq`: unfold `chirpMean` (the `if` reduces: `(1 : Fin 2) ≠ 0` by `decide`), `mul_pow`,
  `Real.cos_sq_add_sin_sq`.
* `chirp_cross_le`: each term is `β⁴ cos² sin² ≤ β⁴/4` (`cos² sin² = sin²(2x)/4 ≤ 1/4`, or
  `nlinarith [sq_nonneg (cos x ^ 2 - sin x ^ 2), Real.cos_sq_add_sin_sq x]`), `n` terms
  (`Finset.sum_le_card_nsmul`, `Finset.card_fin`), `β⁴ = h⁴/m⁶` (`Real.sq_sqrt`); `(h²/(2√(m³)))² = h⁴/(4m³)`.
* `chirp_abs_le_one`: `chirp_abs_le` (ChirpOneSlot), `|h|/√(m³) ≤ 1` iff `|h| ≤ √(m³)` (`div_le_one`,
  `Real.le_sqrt`, `sq_abs`).
* `chirp_gsq_le`: `eθ_gDen_sq`, `chirp_normSq` (`∑_i μ_i² = h²`), `chirp_cross_le` (value `h⁴/(4m³) ≤ h²`), card `m³`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- `(cos x · sin x)² ≤ 1/4`, from `(cos² - sin²)² ≥ 0` and `cos² + sin² = 1`. -/
private lemma sqc_cos_sin_sq_le (x : ℝ) : (Real.cos x * Real.sin x) ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.cos x ^ 2 - Real.sin x ^ 2), Real.cos_sq_add_sin_sq x]

/-- A product of two chirp coordinates `β cos x`, `β sin x` has squared product at most `β⁴ / 4`. -/
private lemma sqc_pair_sq_le (β x : ℝ) :
    (β * Real.cos x * (β * Real.sin x)) ^ 2 ≤ β ^ 4 / 4 := by
  have hb : 0 ≤ β ^ 4 := by positivity
  have hc := sqc_cos_sin_sq_le x
  calc (β * Real.cos x * (β * Real.sin x)) ^ 2 = β ^ 4 * (Real.cos x * Real.sin x) ^ 2 := by ring
    _ ≤ β ^ 4 * (1 / 4) := mul_le_mul_of_nonneg_left hc hb
    _ = β ^ 4 / 4 := by ring

/-- The sum-of-cross-terms identity `n · (h/√n)⁴/4 = (h²/(2√n))²` for `n > 0`. -/
private lemma sqc_cross_identity (n h : ℝ) (hn : 0 < n) :
    n * ((h / Real.sqrt n) ^ 4 / 4) = (h ^ 2 / (2 * Real.sqrt n)) ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  have hs2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt hn.le
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hn
  rw [← hs, ← hs2]
  field_simp
  ring

theorem sqC0_nonneg : 0 ≤ sqC0 := by
  unfold sqC0
  positivity

theorem label_nonempty (m : ℕ) (hm : 1 ≤ m) : Nonempty (Label m) := by
  have hm0 : 0 < m := by omega
  exact ⟨(⟨0, hm0⟩, ⟨0, pow_pos hm0 2⟩, ⟨0, pow_pos hm0 3⟩)⟩

theorem time_nonempty (m : ℕ) (hm : 1 ≤ m) : Nonempty (Fin (m ^ 3)) := by
  have hm0 : 0 < m := by omega
  exact ⟨⟨0, pow_pos hm0 3⟩⟩

theorem chirp_frame_sq (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j : ℕ) (hj : 8 ≤ j) :
    FrameBound (chirpMean m h) j (sqC0 * h ^ (2 * j) / (m : ℝ) ^ 6) := by
  unfold sqC0
  exact chirp_frame_uncond m hm h j hj

theorem chirp_time_sq (m : ℕ) (h : ℝ) (θ : Label m) (l : Fin (m ^ 3)) :
    chirpMean m h θ (l, 0) ^ 2 + chirpMean m h θ (l, 1) ^ 2 = (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 := by
  have hc := Real.cos_sq_add_sin_sq (cphase m θ l)
  simp [chirpMean]
  linear_combination (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 2 * hc

theorem chirp_cross_le (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) :
    ∑ l, (chirpMean m h θ (l, 0) * chirpMean m h θ (l, 1)) ^ 2 ≤ (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ^ 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hterm : ∀ l : Fin (m ^ 3),
      (chirpMean m h θ (l, 0) * chirpMean m h θ (l, 1)) ^ 2 ≤ (h / Real.sqrt ((m : ℝ) ^ 3)) ^ 4 / 4 := by
    intro l
    have e0 : chirpMean m h θ (l, 0) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.cos (cphase m θ l) := by
      simp [chirpMean]
    have e1 : chirpMean m h θ (l, 1) = h / Real.sqrt ((m : ℝ) ^ 3) * Real.sin (cphase m θ l) := by
      simp [chirpMean]
    rw [e0, e1]
    exact sqc_pair_sq_le _ _
  calc ∑ l, (chirpMean m h θ (l, 0) * chirpMean m h θ (l, 1)) ^ 2
      ≤ Finset.univ.card • ((h / Real.sqrt ((m : ℝ) ^ 3)) ^ 4 / 4) :=
        Finset.sum_le_card_nsmul _ _ _ (fun l _ => hterm l)
    _ = (m : ℝ) ^ 3 * ((h / Real.sqrt ((m : ℝ) ^ 3)) ^ 4 / 4) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    _ = (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ^ 2 := sqc_cross_identity _ h hn

theorem chirp_abs_le_one (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3) (θ : Label m)
    (i : CIdx m) : |chirpMean m h θ i| ≤ 1 := by
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  exact le_trans (chirp_abs_le m hm h θ i) ((div_le_one (Real.sqrt_pos.2 hn)).2 (Real.abs_le_sqrt hh))

theorem chirp_gsq_le (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ 4 * (m : ℝ) ^ 3) (θ : Label m) :
    eθ (fun z : Fin (m ^ 3) × (Fin 2 → Bool) => gDen (chirpMean m h θ) z ^ 2) ≤ 2 * h ^ 2 / (m : ℝ) ^ 3 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  rw [eθ_gDen_sq (chirpMean m h θ), chirp_normSq m hm h θ, Fintype.card_fin, Nat.cast_pow]
  -- the cross sum is at most `(h²/(2√n))² = (h²)²/(4n) ≤ h²`, since `h² ≤ 4n`
  have hcross := chirp_cross_le m hm h θ
  have hsq : (h ^ 2 / (2 * Real.sqrt ((m : ℝ) ^ 3))) ^ 2 = (h ^ 2) ^ 2 / (4 * (m : ℝ) ^ 3) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le]
    norm_num
  have hbound : (h ^ 2) ^ 2 / (4 * (m : ℝ) ^ 3) ≤ h ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg h)]
  have hnum : h ^ 2 + ∑ l : Fin (m ^ 3), (chirpMean m h θ (l, 0) * chirpMean m h θ (l, 1)) ^ 2
      ≤ 2 * h ^ 2 := by
    linarith
  exact div_le_div_of_nonneg_right hnum hn.le

end GwExponent.Algebra
