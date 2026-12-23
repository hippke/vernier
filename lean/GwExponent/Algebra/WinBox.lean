-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WinTorus
import GwExponent.Algebra.WinCount

/-!
# Box count for an interval window at any position (package `WinBox`)

Difficulty: easy.

Statement (`m ≥ 1`, `1 ≤ nA`, `a + nA ≤ m³`): every torus box of sides `(1/m, 1/m², 1/m³)` contains at most
`Cbox8 m¹² nA²` 8-tuples of window samples (`= Cbox8 ρ² n⁶`, `ρ = nA/n`), for every sign pattern.
**Uniform in the window position `a`**; same constant as the full grid (at `a = 0`, `nA = m³` this is
`chirpBoxCount8_explicit`). Compare `win_boxCount` (ProdWinBox, centred windows only, `64 Cbox8 m¹² mA⁶`).
Source: FACTORS.md Lemma 1.1 (c) (box-count form; proved here by the part-C route in the original coordinates,
not by the sheared density argument of the notes; see `WinDefs`).

Proof plan.
1. `intro e z` (unfold `BoxCount`); `wtorus_le_real m hm a nA e z`, cast to `ℝ` (`Nat.cast_le`, `Nat.cast_sum`).
2. Each of the `8` corners: `wcnt8_bound m hm hnA hwin e (torusCorner z κ)`; `Finset.sum_le_sum`,
   `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fun`, `Fintype.card_fin` (`2^3 = 8`).
3. Constant: `8 · 40320 · Ksort · ((m³ : ℕ) : ℝ)⁴ · nA² = Cbox8 · m¹² · nA²` (`unfold Cbox8 Ksort`, `push_cast`,
   `ring`), as in `torus_sum_bound` (Box8Main).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Real-box bound for one torus piece of a window: each of the `8` corners contributes at most
`40320 · Ksort · (m³)⁴ · nA²` window tuples (`wcnt8_bound`), so the sum over `κ` is at most
`Cbox8 · m¹² · nA²`. -/
private lemma wtorus_sum_bound (m : ℕ) (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3)
    (e : Fin 8 → Bool) (z : Fin 3 → ℝ) :
    (∑ κ : Fin 3 → Fin 2, (wcnt8 (m ^ 3) a nA e (torusCorner z κ) (wch m) : ℝ))
      ≤ (Cbox8 : ℝ) * (m : ℝ) ^ 12 * (nA : ℝ) ^ 2 := by
  have hS : (∑ κ : Fin 3 → Fin 2, (wcnt8 (m ^ 3) a nA e (torusCorner z κ) (wch m) : ℝ))
      ≤ ∑ _κ : Fin 3 → Fin 2, (40320 * (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 4 * (nA : ℝ) ^ 2) :=
    Finset.sum_le_sum fun κ _ => wcnt8_bound m hm hnA hwin e (torusCorner z κ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at hS
  refine hS.trans (le_of_eq ?_)
  unfold Cbox8 Ksort
  push_cast
  ring

theorem int_boxCount (m : ℕ) (hm : 1 ≤ m) {a nA : ℕ} (hnA : 1 ≤ nA) (hwin : a + nA ≤ m ^ 3) :
    BoxCount (fun l : IntL m a nA => chirpVec m l.1) (chirpM m) 8
      ((Cbox8 : ℝ) * (m : ℝ) ^ 12 * (nA : ℝ) ^ 2) := by
  intro e z
  have hT : ((univ : Finset (Fin 8 → IntL m a nA)).filter
      (fun l => ∀ d, Int.fract (tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d) <
        1 / (chirpM m d : ℝ))).card
      ≤ ∑ κ : Fin 3 → Fin 2, wcnt8 (m ^ 3) a nA e (torusCorner z κ) (wch m) :=
    wtorus_le_real m hm a nA e z
  have hT' : (((univ : Finset (Fin 8 → IntL m a nA)).filter
      (fun l => ∀ d, Int.fract (tupleVec (fun i : IntL m a nA => chirpVec m i.1) e l d - z d) <
        1 / (chirpM m d : ℝ))).card : ℝ)
      ≤ ∑ κ : Fin 3 → Fin 2, (wcnt8 (m ^ 3) a nA e (torusCorner z κ) (wch m) : ℝ) := by
    exact_mod_cast hT
  exact hT'.trans (wtorus_sum_bound m hm hnA hwin e z)

end GwExponent.Algebra
