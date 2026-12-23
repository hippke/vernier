-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.OrderedLift
import GwExponent.Algebra.LowOrder
import GwExponent.Algebra.ChirpOneSlot
import GwExponent.Algebra.ChirpFrame

/-!
# Thm 2.1 for the chirp, explicit finite form (package `OrderedLiftChirp`)

Under `ChirpBoxCount8 C`: if `f` is `(c, K)`-spread for the chirp at `(m, h)`, `h ≥ 1`, `σ > 0`, and `g` is an ordered
lift with `‖g'‖ ≤ G₁ σ`, then for every `s` and `0 < η ≤ 1/2` with
  `∑_{1≤j<s} √(260 h^{2j}/(m j!)) + 16 max(1, k₀h)⁷ η^{⌊s/8⌋} G₁ ≤ c/2`
we have `η² m⁶ ≤ 4 · 729 · C · K · k₀¹⁶ · h¹⁶ · r`  (`m⁶ = n²`).

Source: LOWER.md Thm 2.1.

Proof plan. `ordered_lift_spread` with `H = h²` (`chirp_normSq`, `Real.sqrt_sq`), `K₈ = 729 C h¹⁶/m⁶`
(`chirp_frame`, `j = 8`; `C ≥ 0` needed for `K₈ ≥ 0`), `K_j = 260 h^{2j}/m` from
`frame_of_oneSlot` (`chirp_oneSlot`, `A H^{j-1} = 260 h^{2j}/m`); rearrange (`field_simp`, `div_le_iff₀`).
`scaled_norm_le`: `normSqUpTo_scaleLen_le` with `A = n^B`, `(D + 1) ≤ 2 n^B`, `Real.sqrt_le_sqrt`,
`Real.sqrt_mul_self`, `Real.rpow_natCast`, `Real.rpow_add`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem ordered_lift_chirp {C : ℝ} (hC0 : 0 ≤ C) (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) {h : ℝ}
    (hh : 1 ≤ h) (f : (CIdx m → Bool) → ℝ) (g : List (CIdx m) → ℝ) (D : ℕ) (hsupp : SupportedLen g D)
    (hlift : IsLift f g) {k0 G1 η c K : ℝ} (hk0 : 0 < k0) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hσ : 0 < nullVar f) (hc : 0 < c) (hspread : IsSpread (chirpMean m h) f c K)
    (hG : Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ G1 * Real.sqrt (nullVar f)) (s : ℕ)
    (herr : ∑ j ∈ Ico 1 s, Real.sqrt (260 * h ^ (2 * j) / ((m : ℝ) * (j.factorial : ℝ))) +
        16 * (max 1 (k0 * h)) ^ 7 * η ^ (s / 8) * G1 ≤ c / 2) :
    η ^ 2 * (m : ℝ) ^ 6 ≤ 4 * 729 * C * K * k0 ^ 16 * h ^ 16 * hankelRank g := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh0 : (0 : ℝ) ≤ h := by linarith
  have hsq : Real.sqrt (h ^ 2) = h := Real.sqrt_sq hh0
  -- degree-8 frame constant `K₈ = 729 C h¹⁶ / m⁶`
  have hK8 : 0 ≤ 729 * C * h ^ (2 * 8) / (m : ℝ) ^ 6 := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) hC0) (pow_nonneg hh0 _)
    · exact pow_nonneg hmR.le _
  -- degree-`j` frame constants `K_j = 260 h^{2j} / m` (`frame_of_oneSlot` with `A = 260 h²/m`, `H = h²`)
  have hlow : ∀ j, 1 ≤ j → j < s → FrameBound (chirpMean m h) j (260 * h ^ (2 * j) / (m : ℝ)) := by
    intro j hj _
    have hF := frame_of_oneSlot (chirpMean m h) (chirp_oneSlot m hm h)
      (fun θ => (chirp_normSq m hm h θ).le) (sq_nonneg h) j hj
    have e : 260 * h ^ 2 / (m : ℝ) * (h ^ 2) ^ (j - 1) = 260 * h ^ (2 * j) / (m : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [show k + 1 - 1 = k by omega]
      ring
    rw [e] at hF
    exact hF
  have herr' : ∑ j ∈ Ico 1 s, Real.sqrt ((260 * h ^ (2 * j) / (m : ℝ)) / (j.factorial : ℝ)) +
      16 * (max 1 (k0 * Real.sqrt (h ^ 2))) ^ 7 * η ^ (s / 8) * G1 ≤ c / 2 := by
    rw [hsq]
    simpa only [div_div] using herr
  have key := ordered_lift_spread (chirpMean m h) f g D hsupp hlift hk0 (H := h ^ 2)
    (K8 := 729 * C * h ^ (2 * 8) / (m : ℝ) ^ 6) (fun θ => (chirp_normSq m hm h θ).le)
    (by positivity) hK8 (chirp_frame hC m hm h 8 le_rfl) hη0 hη hσ hc hspread hG s
    (fun j : ℕ => 260 * h ^ (2 * j) / (m : ℝ)) hlow herr'
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  calc η ^ 2 * (m : ℝ) ^ 6 ≤ (4 * K * k0 ^ 16 * (729 * C * h ^ (2 * 8) / (m : ℝ) ^ 6) * hankelRank g) *
        (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_right key hm6
    _ = 4 * 729 * C * K * k0 ^ 16 * h ^ 16 * hankelRank g := by
      field_simp
      ring

/-- Degree-wise norm hypothesis of Thm 2.1 (`‖g^{(j)}‖ ≤ n^B k₀^j σ`, length `≤ n^B`) gives
`‖g'‖ ≤ √2 n^{3B/2} σ`. -/
theorem scaled_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : List ι → ℝ) (D : ℕ) {n B k0 σ2 : ℝ}
    (hn : 1 ≤ n) (hB : 0 ≤ B) (hk0 : 0 < k0) (hσ2 : 0 ≤ σ2) (hD : (D : ℝ) ≤ n ^ B)
    (hg : ∀ j, lenNormSq g j ≤ (n ^ B * k0 ^ j) ^ 2 * σ2) :
    Real.sqrt (normSqUpTo (scaleLen k0 g) D) ≤ Real.sqrt 2 * n ^ (3 * B / 2) * Real.sqrt σ2 := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ n ^ B := Real.one_le_rpow hn hB
  have hnorm := normSqUpTo_scaleLen_le g D hk0 hg
  -- `(n^{3B/2})² = n^{3B} = n^B · (n^B)²`
  have e1 : (n ^ (3 * B / 2)) ^ 2 = n ^ B * (n ^ B) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, show 3 * B / 2 * ((2 : ℕ) : ℝ) = B + (B + B) by
      push_cast; ring, Real.rpow_add hnpos, Real.rpow_add hnpos]
    ring
  have hbound : normSqUpTo (scaleLen k0 g) D ≤ 2 * (n ^ (3 * B / 2)) ^ 2 * σ2 := by
    have hD : (D : ℝ) + 1 ≤ 2 * n ^ B := by linarith
    calc normSqUpTo (scaleLen k0 g) D ≤ ((D : ℝ) + 1) * (n ^ B) ^ 2 * σ2 := hnorm
      _ ≤ (2 * n ^ B) * (n ^ B) ^ 2 * σ2 := by gcongr
      _ = 2 * (n ^ (3 * B / 2)) ^ 2 * σ2 := by rw [e1]; ring
  have hX : 0 ≤ n ^ (3 * B / 2) := Real.rpow_nonneg hn0 _
  calc Real.sqrt (normSqUpTo (scaleLen k0 g) D)
      ≤ Real.sqrt (2 * (n ^ (3 * B / 2)) ^ 2 * σ2) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt 2 * n ^ (3 * B / 2) * Real.sqrt σ2 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hX]

end GwExponent.Algebra
