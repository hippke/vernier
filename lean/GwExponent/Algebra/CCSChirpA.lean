-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSThmA
import GwExponent.Algebra.CCSFrame16

/-!
# Cor A for the chirp, for any addressing satisfying (G_η) (package `CCSChirpA`)

**Statement.** `m ≥ 1`, `h ≠ 0`, `d ≥ 4`, `0 ≤ η ≤ 1`, any addresses `addr` with
(G_η) `GEta (chirpMean m h) addr d e η (h²)`, `ℓ = ccsLow (2^d) (m⁶) η > 0`, `c ≥ 0`,
`c² m⁶ ≤ (h²/2^d)^(2^d) ℓ`. Then `ccExpr univ.toList 1 (chirpMean m h) addr d e` has positive null variance and is
`(c, ccsUp (2^d) (m⁶) η C_F / ℓ)`-spread. The only hypothesis on the colouring is (G_η); (H) and (F) are proved
(`chirp_normSq`, `chirp_frame16`).

Proof plan. `haveI : Nonempty (Label m)` (`⟨(⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩)⟩`, `pow_pos`); rewrite
`Fintype.card (Label m) = m^6` (`card_label`, `Nat.cast_pow`) in the goal and hypotheses (`have hN : (Fintype.card
(Label m) : ℝ) = (m : ℝ)^6`); apply `ccs_spread_of_overlap` with `H = h^2 > 0` (`pow_pos`/`sq_pos_of_ne_zero`),
`hnorm` from `chirp_normSq` (`ovl`, `sq`), `hF` from `chirp_frame16`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem ccs_chirp_spread_of_GEta (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) (addr : CIdx m → ℕ)
    {d e : ℕ} (hd : 4 ≤ d) {η c : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hG : GEta (chirpMean m h) addr d e η (h ^ 2))
    (hℓ : 0 < ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) (hc : 0 ≤ c)
    (hamp : c ^ 2 * (m : ℝ) ^ 6 ≤ (h ^ 2 / (2 : ℝ) ^ d) ^ (2 ^ d) * ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) :
    0 < nullVar (cubeFn (ccExpr (Finset.univ : Finset (Label m)).toList (fun _ => (1 : ℝ))
        (chirpMean m h) addr d e).toCirc) ∧
      IsSpread (chirpMean m h) (cubeFn (ccExpr (Finset.univ : Finset (Label m)).toList (fun _ => (1 : ℝ))
        (chirpMean m h) addr d e).toCirc) c
        (ccsUp (2 ^ d) ((m : ℝ) ^ 6) η CF / ccsLow (2 ^ d) ((m : ℝ) ^ 6) η) := by
  -- the label type is nonempty since `|Label m| = m^6 > 0`
  have : Nonempty (Label m) :=
    Fintype.card_pos_iff.mp (by rw [card_label]; exact pow_pos (by omega) 6)
  -- `|Label m| = m^6` as a real number
  have hN : (Fintype.card (Label m) : ℝ) = (m : ℝ) ^ 6 := by
    rw [card_label, Nat.cast_pow]
  have hH : (0 : ℝ) < h ^ 2 := by positivity
  have hnorm : ∀ θ, ovl (chirpMean m h θ) (chirpMean m h θ) = h ^ 2 :=
    fun θ => by simpa [ovl, sq] using chirp_normSq m hm h θ
  have key := ccs_spread_of_overlap (chirpMean m h) addr hd hη0 hη1 hH hnorm hG
    (fun θs => chirp_frame16 m hm h θs)
    (by rw [hN]; exact hℓ) hc (by rw [hN]; exact hamp)
  rw [hN] at key
  exact key

end GwExponent.Algebra
