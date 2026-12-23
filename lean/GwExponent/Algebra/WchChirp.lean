-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchSpread
import GwExponent.Algebra.ProdChi2Chirp

/-!
# Chirp: a spread detector reads many samples (package `WchChirp`)

Source: `TOEPLITZ.md` sect. 7 (first bullet).

Normalisation (from `Streaming.Defs`): `n = m³` sample times, two letters (quadratures) per time
(`CIdx m = Fin (m³) × Fin 2`), `chirpMean m h θ (l, q) = (h/√n)·(cos φ or sin φ)`, so the two letters of one time
carry `μ² = h²/n` together, and one letter at most `h²/n`.

Statements (`m ≥ 1`, `0 < c`, `0 < Var₀ f`, `f` `(c, K)`-spread for `chirpMean m h`, any `K`):
* `wch_chirp_spread_times`: if `f` depends only on letters whose times lie in `S`, then
  `ln(1 + c²) ≤ |S| h² / m³`.
* `wch_chirp_spread_letters`: if `f` depends only on the letter set `W`, then `ln(1 + c²) ≤ |W| h² / m³`.
So a spread detector reads at least `n ln(1 + c²)/h²` sample times. No hypothesis on the chirp is left.

Proof plan.
1. `wch_chirp_spread_times`: `by_contra hlt; push_neg at hlt` (`|S| h²/m³ < ln(1 + c²)`).
   Rewrite as `h² |S| / m³` (`ring_nf` or `mul_comm` under `div`), then `Real.exp (h² |S|/m³) < 1 + c²` by
   `(Real.lt_log_iff_exp_lt (by positivity)).mp`. For every `θ`, `chirp_blockChi2_le m hm h θ W S hWS`
   (`ProdChi2Chirp`) gives `blockChi2 (chirpMean m h θ) W ≤ Real.exp (h² |S|/m³) - 1 < c²`; `blockChi2` unfolds
   to `∏ i ∈ W, (1 + _ ^ 2) - 1` (`unfold blockChi2` or `show`). Conclude with `wch_not_spread _ hW hσ hc _ hsp`.
2. `wch_chirp_spread_letters`: apply step 1 with `S = W.image Prod.fst` (`Finset.mem_image_of_mem`), then
   `(S.card : ℝ) ≤ W.card` (`Finset.card_image_le`, `Nat.cast_le`) and monotonicity:
   `div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg h)) (by positivity)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- A spread chirp detector reads at least `n ln(1 + c²)/h²` sample times. -/
theorem wch_chirp_spread_times (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))} {W : Finset (CIdx m)}
    (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f) (hσ : 0 < nullVar f)
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) f c K) :
    Real.log (1 + c ^ 2) ≤ (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : Real.exp (h ^ 2 * S.card / (m : ℝ) ^ 3) < 1 + c ^ 2 := by
    have hexp : h ^ 2 * S.card / (m : ℝ) ^ 3 = (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by ring
    rw [hexp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hlt
  have hsmall : ∀ θ, ∏ i ∈ W, (1 + chirpMean m h θ i ^ 2) - 1 < c ^ 2 := by
    intro θ
    have hb := chirp_blockChi2_le m hm h θ W S hWS
    unfold blockChi2 at hb
    linarith
  exact absurd hsp (wch_not_spread (chirpMean m h) hW hσ hc hsmall)

/-- A spread chirp detector reads at least `n ln(1 + c²)/h²` letters. -/
theorem wch_chirp_spread_letters (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {W : Finset (CIdx m)}
    {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f) (hσ : 0 < nullVar f)
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) f c K) :
    Real.log (1 + c ^ 2) ≤ (W.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by
  have hS := wch_chirp_spread_times m hm h (S := W.image Prod.fst)
    (fun i hi => Finset.mem_image_of_mem Prod.fst hi) hW hσ hc hsp
  have hcard : ((W.image Prod.fst).card : ℝ) ≤ W.card := by
    exact_mod_cast Finset.card_image_le
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hmono : ((W.image Prod.fst).card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 ≤ (W.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (sq_nonneg h)) hn.le
  exact hS.trans hmono

end GwExponent.Algebra
