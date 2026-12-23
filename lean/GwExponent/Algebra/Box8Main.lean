-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Torus
import GwExponent.Algebra.Box8Count

/-!
# Box8 (part C): `ChirpBoxCount8` holds

Difficulty: easy.

Statements.
* `chirpBoxCount8_explicit : ChirpBoxCount8 Cbox8` with `Cbox8 = 8 · 40320 · 67436800
  = 21752414208000` (about `2.2 · 10¹³`; numerically the true optimal constant is about
  `1.3 · 10⁴` at `m = 8` and its limit is `16³ · sup density ≈ 7 · 10⁴`, see
  `).
* `chirpBoxCount8 : ∃ C, 0 ≤ C ∧ ChirpBoxCount8 C`.

Plan: unfold `ChirpBoxCount8`, `BoxCount`; fix `m ≥ 1`, `e`, `z`. `torus_le_real` bounds the torus
count by a sum over the `8 = |Fin 3 → Fin 2|` corners (`Fintype.card_fun`, `Fintype.card_fin`) of
`cnt8 (m³) e (torusCorner z κ) (wch m) ≤ 40320 Ksort n⁶` (`cnt8_bound`); `n⁶ = (m³)⁶ = m¹⁸`
(`Nat.cast_pow`, `← pow_mul`), `8 · 40320 · Ksort = Cbox8` (`norm_num [Ksort, Cbox8]`).
-/

open Finset

namespace GwExponent.Algebra

/-- Real-box bound for one torus piece: each of the `8` corners contributes at most
`40320 · Ksort · n⁶` tuples (`cnt8_bound`), so the sum over `κ` is at most `Cbox8 · m¹⁸`. -/
private lemma torus_sum_bound (m : ℕ) (hm : 1 ≤ m) (e : Fin 8 → Bool) (z : Fin 3 → ℝ) :
    (∑ κ : Fin 3 → Fin 2, (cnt8 (m ^ 3) e (torusCorner z κ) (wch m) : ℝ))
      ≤ (Cbox8 : ℝ) * (m : ℝ) ^ 18 := by
  have hS : (∑ κ : Fin 3 → Fin 2, (cnt8 (m ^ 3) e (torusCorner z κ) (wch m) : ℝ))
      ≤ ∑ _κ : Fin 3 → Fin 2, (40320 * (Ksort : ℝ) * ((m ^ 3 : ℕ) : ℝ) ^ 6) :=
    Finset.sum_le_sum fun κ _ => cnt8_bound m hm e (torusCorner z κ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at hS
  refine hS.trans (le_of_eq ?_)
  unfold Cbox8 Ksort
  push_cast
  ring

theorem chirpBoxCount8_explicit : ChirpBoxCount8 (Cbox8 : ℝ) := by
  intro m hm e z
  have hT : ((univ : Finset (Fin 8 → Fin (m ^ 3))).filter
      (fun l => ∀ d, Int.fract (tupleVec (chirpVec m) e l d - z d) < 1 / (chirpM m d : ℝ))).card
      ≤ ∑ κ : Fin 3 → Fin 2, cnt8 (m ^ 3) e (torusCorner z κ) (wch m) :=
    torus_le_real m hm e z
  have hT' : (((univ : Finset (Fin 8 → Fin (m ^ 3))).filter
      (fun l => ∀ d, Int.fract (tupleVec (chirpVec m) e l d - z d) < 1 / (chirpM m d : ℝ))).card : ℝ)
      ≤ ∑ κ : Fin 3 → Fin 2, (cnt8 (m ^ 3) e (torusCorner z κ) (wch m) : ℝ) := by
    exact_mod_cast hT
  exact hT'.trans (torus_sum_bound m hm e z)

theorem chirpBoxCount8 : ∃ C : ℝ, 0 ≤ C ∧ ChirpBoxCount8 C :=
  ⟨Cbox8, Nat.cast_nonneg _, chirpBoxCount8_explicit⟩

end GwExponent.Algebra
