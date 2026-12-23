-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs
import GwExponent.Algebra.CircInterp

/-!
# Index arithmetic of the torus-graded circuit; size bound of Thm 2 (a) (package `TorusIdx`)

Source: DEBORDER.md Construction 2.2 ("Size `≤ (q_max + 1)² s`") and Thm 2 (a). Layout in `TorusDefs`.

Statements.
* `torus_grB_pos`, `torus_grRes_ge`, `torus_grRes_lt`: `0 < (Q+1)²`; component `q ≤ Q` of gate `t` lies in block `t`.
* `torus_length_grGates`, `torus_grCirc_size` (**Thm 2 (a), size**): `size (grCirc C1 ω Q q) = (Q+1)² · size C1`.
* `torus_getElem_grGates`: gate `grB Q · t + pos` (`t < size C1`, `pos < grB Q`) is `grGate C1 ω Q t pos`.
* `torus_sqrt_block`: `Nat.sqrt (q·q + r) = q` for `r ≤ 2q`.
* `torus_grOpd_stable`: a graded operand of gate `t` (`q ≤ Q`) reads the same value from every prefix of length
  `N ≥ grB Q · t` (it refers only to gates `< grB Q · t`).

Proof plan.
* `grB_pos`: `Nat.mul_pos`. `grRes_ge`: `Nat.le_add_right`. `grRes_lt`: `grB Q · (t+1) = grB Q · t + grB Q`
  (`Nat.mul_succ`) and `q² + 2q < (Q+1)²` from `q ≤ Q` (`Nat.mul_le_mul`, `nlinarith`/`omega` after expanding).
* `length`: `List.length_map`, `List.length_range`. `size`: `Circuit.size`, `grB`, `sq`, `Nat.mul_comm`.
* `getElem`: `List.getElem?_map`, `List.getElem?_range` (index `< size · grB` since `t + 1 ≤ size`:
  `Nat.mul_le_mul_right`), `Nat.add_mul_div_left` (`(grB·t + pos)/grB = t + pos/grB = t`, `Nat.div_eq_of_lt`),
  `Nat.add_mul_mod_self_left`, `Nat.mod_eq_of_lt`.
* `sqrt_block`: `Nat.sqrt_add_eq q (h : r ≤ q + q)`.
* `grOpd_stable`: `cases o`; `var`, `const`: `split_ifs <;> rfl`. `gate k`: if `k < t` both sides are
  `Interp.opd_pre_gate` with `grRes Q k q < grB Q · (k+1) ≤ grB Q · t ≤ N` (`torus_grRes_lt`, `Nat.mul_le_mul_left`);
  else both read the constant `0`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*}

theorem torus_grB_pos (Q : ℕ) : 0 < grB Q := by
  unfold grB
  exact Nat.mul_pos (Nat.succ_pos Q) (Nat.succ_pos Q)

theorem torus_grRes_ge (Q t q : ℕ) : grB Q * t ≤ grRes Q t q := by
  unfold grRes
  exact Nat.le_add_right _ _

theorem torus_grRes_lt {Q q : ℕ} (hq : q ≤ Q) (t : ℕ) : grRes Q t q < grB Q * (t + 1) := by
  have hsucc : grB Q * (t + 1) = grB Q * t + grB Q := by
    unfold grB
    ring
  have hsq : q * q + 2 * q < (Q + 1) * (Q + 1) := by
    have h1 : q + 1 ≤ Q + 1 := by omega
    have h2 : (q + 1) * (q + 1) ≤ (Q + 1) * (Q + 1) := Nat.mul_le_mul h1 h1
    nlinarith
  unfold grRes
  rw [hsucc]
  unfold grB at hsq ⊢
  omega

theorem torus_length_grGates (C1 : Circuit ι) (ω : ι → ℕ) (Q : ℕ) :
    (grGates C1 ω Q).length = C1.size * grB Q := by
  unfold grGates
  simp

theorem torus_grCirc_size (C1 : Circuit ι) (ω : ι → ℕ) (Q q : ℕ) :
    (grCirc C1 ω Q q).size = (Q + 1) ^ 2 * C1.size := by
  show (grGates C1 ω Q).length = _
  rw [torus_length_grGates]
  unfold grB
  ring

theorem torus_getElem_grGates (C1 : Circuit ι) (ω : ι → ℕ) (Q : ℕ) {t pos : ℕ} (ht : t < C1.size)
    (hpos : pos < grB Q) : (grGates C1 ω Q)[grB Q * t + pos]? = some (grGate C1 ω Q t pos) := by
  have hB : 0 < grB Q := torus_grB_pos Q
  have hlt : grB Q * t + pos < C1.size * grB Q := by
    have h1 : (t + 1) * grB Q ≤ C1.size * grB Q := Nat.mul_le_mul_right _ ht
    have h2 : (t + 1) * grB Q = grB Q * t + grB Q := by ring
    omega
  have hdiv : (grB Q * t + pos) / grB Q = t := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hpos, zero_add]
  have hmod : (grB Q * t + pos) % grB Q = pos := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpos]
  unfold grGates
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, hdiv, hmod]

theorem torus_sqrt_block {q r : ℕ} (hr : r ≤ 2 * q) : Nat.sqrt (q * q + r) = q := by
  exact Nat.sqrt_add_eq q (by omega)

theorem torus_grOpd_stable {V : Type*} (I : Interp ι V) (gs : List (Gate ι)) (ω : ι → ℕ) {Q t q N : ℕ}
    (hq : q ≤ Q) (hN : grB Q * t ≤ N) (o : Opd ι) :
    I.opd (I.pre gs N) (grOpd ω Q t o q) = I.opd (I.pre gs (grB Q * t)) (grOpd ω Q t o q) := by
  cases o with
  | var i =>
    show I.opd (I.pre gs N) (if ω i = q then .var i else .const 0)
      = I.opd (I.pre gs (grB Q * t)) (if ω i = q then .var i else .const 0)
    split_ifs <;> rfl
  | const c =>
    show I.opd (I.pre gs N) (if q = 0 then .const c else .const 0)
      = I.opd (I.pre gs (grB Q * t)) (if q = 0 then .const c else .const 0)
    split_ifs <;> rfl
  | gate k =>
    show I.opd (I.pre gs N) (if k < t then .gate (grRes Q k q) else .const 0)
      = I.opd (I.pre gs (grB Q * t)) (if k < t then .gate (grRes Q k q) else .const 0)
    by_cases hkt : k < t
    · simp only [hkt, ↓reduceIte]
      have hlt : grRes Q k q < grB Q * (k + 1) := torus_grRes_lt hq k
      have hle : grB Q * (k + 1) ≤ grB Q * t := Nat.mul_le_mul (le_refl _) hkt
      have h2 : grRes Q k q < grB Q * t := lt_of_lt_of_le hlt hle
      have h1 : grRes Q k q < N := lt_of_lt_of_le h2 hN
      simp only [Interp.opd_pre_gate, h1, h2, ↓reduceIte]
    · simp only [hkt, ↓reduceIte]
      rfl

end GwExponent.Algebra
