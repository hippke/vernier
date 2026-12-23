-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YbElimPlus
import GwExponent.Algebra.YbElimMixed

/-!
# Yb: the triple map is injective on an ordered piece (`YbInj`)

Mathematics. On `yePiece 0 1 2 R c δ ⊆ Fin 3 → ℝ` (`R, δ > 0`) one has `t₀ < t₂ < t₁` (the nearer-endpoint distance of
`m = 2` is `≥ δR > 0`), and `ybG3 ε` is injective there for EVERY sign pattern `ε` (no exceptional null set; see
`YbElimMixed` for why the note's/architect's exceptional curve does not meet the piece).

Proof plan.
`yb_piece3_order` (about 15 lines): unfold `yePiece`, `yeNearDist`; from `δ * R ≤ min (t 2 - t 0) (t 1 - t 2)`
(`le_min_iff`) and `0 < δ * R` (`mul_pos`) get both strict inequalities by `linarith`.
`yb_injOn_G3` (about 80 lines): `intro t ht t' ht' h`; get the three coordinate equations
`congrFun h 0`, `congrFun h 1`, `congrFun h 2`, `simp [ybG3, Fin.sum_univ_three]` turns them into
`s₀t₀ + s₁t₁ + s₂t₂ = ...` (with `/2`, `/6`). Orders from `yb_piece3_order`. Then
`rcases h0 : ε 0`, `ε 1`, `ε 2` (8 cases), `simp [yeSgn, h0, h1, h2]` at the equations, multiply by `2`, `6`
(`linarith`/`field_simp`), and apply:
* `(T,T,T)`, `(F,F,F)` (negate): `yb_elim_plus` with `x = (t₀, t₁, t₂)`, `y = (t'₀, t'₁, t'₂)`;
* `(T,T,F)`, `(F,F,T)`: `yb_elim_mixed` with `p = t₀ < p' = t₁`, `q = t₂`;
* `(F,T,T)`, `(T,F,F)`: `yb_elim_mixed` with `p = t₂ < p' = t₁`, `q = t₀`;
* `(T,F,T)`, `(F,T,F)`: `yb_elim_mixed` with `p = t₀ < p' = t₂`, `q = t₁`.
The distinctness `q ≠ p`, `q ≠ p'` follows from the strict orders (`ne_of_gt`, `ne_of_lt`). Conclude with
`funext i; fin_cases i <;> simp_all`.
-/

open MeasureTheory

namespace GwExponent.Algebra

/-- On a `k = 3` piece the three times are strictly ordered: `t₀ < t₂ < t₁`. -/
theorem yb_piece3_order {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) {t : Fin 3 → ℝ}
    (ht : t ∈ yePiece (0 : Fin 3) 1 2 R c δ) : t 0 < t 2 ∧ t 2 < t 1 := by
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := ht
  unfold yeNearDist at hd
  rw [le_min_iff] at hd
  have hpos : 0 < δ * R := mul_pos hδ hR
  constructor <;> linarith [hd.1, hd.2]

/-- Coordinates of a triple are determined by its three values (used for the final `funext`). -/
private lemma yb_eq_of_coords {t t' : Fin 3 → ℝ} (h0 : t 0 = t' 0) (h1 : t 1 = t' 1) (h2 : t 2 = t' 2) :
    t = t' := by
  funext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The triple map is injective on the ordered piece, for every sign pattern. -/
theorem yb_injOn_G3 (ε : Fin 3 → Bool) {R c δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    Set.InjOn (ybG3 ε) (yePiece (0 : Fin 3) 1 2 R c δ) := by
  intro t ht t' ht' h
  obtain ⟨a1, a2⟩ := yb_piece3_order hR hδ ht
  obtain ⟨b1, b2⟩ := yb_piece3_order hR hδ ht'
  have E0 := congrFun h 0
  have E1 := congrFun h 1
  have E2 := congrFun h 2
  simp [ybG3, Fin.sum_univ_three] at E0 E1 E2
  cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;>
    simp [yeSgn, h0, h1, h2] at E0 E1 E2
  · -- (-, -, -): equal signs, negated
    obtain ⟨r1, r2, r3⟩ := yb_elim_plus a1 a2 b1 b2 (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r2 r3
  · -- (-, -, +): negated, plus pair (t₀, t₁), minus variable t₂
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 0) (p' := t 1) (q := t 2) (P := t' 0) (P' := t' 1)
      (Q := t' 2) (by linarith) (by linarith) a1.ne' a2.ne (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r2 r3
  · -- (-, +, -): negated, plus pair (t₀, t₂), minus variable t₁
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 0) (p' := t 2) (q := t 1) (P := t' 0) (P' := t' 2)
      (Q := t' 1) a1 b1 (a1.trans a2).ne' a2.ne' (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r3 r2
  · -- (-, +, +): plus pair (t₂, t₁), minus variable t₀
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 2) (p' := t 1) (q := t 0) (P := t' 2) (P' := t' 1)
      (Q := t' 0) a2 b2 a1.ne (a1.trans a2).ne (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r3 r2 r1
  · -- (+, -, -): negated, plus pair (t₂, t₁), minus variable t₀
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 2) (p' := t 1) (q := t 0) (P := t' 2) (P' := t' 1)
      (Q := t' 0) a2 b2 a1.ne (a1.trans a2).ne (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r3 r2 r1
  · -- (+, -, +): plus pair (t₀, t₂), minus variable t₁
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 0) (p' := t 2) (q := t 1) (P := t' 0) (P' := t' 2)
      (Q := t' 1) a1 b1 (a1.trans a2).ne' a2.ne' (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r3 r2
  · -- (+, +, -): plus pair (t₀, t₁), minus variable t₂
    obtain ⟨r1, r2, r3⟩ := yb_elim_mixed (p := t 0) (p' := t 1) (q := t 2) (P := t' 0) (P' := t' 1)
      (Q := t' 2) (by linarith) (by linarith) a1.ne' a2.ne (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r2 r3
  · -- (+, +, +): equal signs
    obtain ⟨r1, r2, r3⟩ := yb_elim_plus a1 a2 b1 b2 (by linarith) (by linarith) (by linarith)
    exact yb_eq_of_coords r1 r2 r3

end GwExponent.Algebra
