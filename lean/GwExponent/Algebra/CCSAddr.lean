-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSDefs

/-!
# Addresses of a colouring of the times (package `CCSAddr`)

For a colouring `col : Fin (m³) → Fin (2^d)` and `2 m³ ≤ 2^e`, `addr = colAddr m col e`:
* `eSel_spec`: `2 m³ ≤ 2^(eSel m)`.
* `colAddr_div`: `addr (l, q) / 2^e = col l` (the colour of a letter is the colour of its time).
* `colAddr_inj`, `colAddr_lt`: `addr` is injective and `< 2^(d+e)` (the hypotheses of `cc_structured`).
* `dev_colAddr`: `2^d ⟨a, b⟩_c - ⟨a, b⟩ = devSum ⟨c, _⟩ g col` with `g l = ∑_q a(l,q) b(l,q)` (for `c < 2^d`).

Proof plan.
* `eSel_spec`: `Nat.le_pow_clog (by norm_num) _`.
* Let `r = 2l + q < 2 m³ ≤ 2^e` (`l < m³`, `q < 2`, `omega`). `colAddr_div`: `Nat.add_mul_div_right`-type
  rewriting: `(col · 2^e + r) / 2^e = col + r / 2^e = col` (`Nat.add_comm`, `Nat.add_mul_div_right _ _ (pow_pos ..)`,
  `Nat.div_eq_of_lt`).
* `colAddr_inj`: from `addr j = addr j'`: mod `2^e` gives `2l + q = 2l' + q'` (`Nat.add_mul_mod_self_right`,
  `Nat.mod_eq_of_lt`), hence `l = l'`, `q = q'` (`omega`; `Fin.ext`, `Prod.ext`).
* `colAddr_lt`: `col l ≤ 2^d - 1`, so `addr < (col l + 1) 2^e ≤ 2^d 2^e = 2^(d+e)` (`pow_add`, `Nat.mul_le_mul_right`,
  `nlinarith`/`omega` after `Nat.succ_le_of_lt`).
* `dev_colAddr`: `unfold ccLin ovl devSum`; the filter `{j | addr j / 2^e = c}` equals `{j | (col j.1 : ℕ) = c}`
  (`colAddr_div`, `Finset.filter_congr`); `Finset.sum_filter` turns it into `∑_j [col j.1 = c] a_j b_j`;
  `Fintype.sum_prod_type` splits `j = (l, q)`; `Finset.mul_sum`, `← Finset.sum_sub_distrib`; per `l`:
  `(col l : ℕ) = c ↔ col l = ⟨c, hc⟩` (`Fin.ext_iff`); `split_ifs; ring`. Note `((2^d : ℕ) : ℝ) = (2:ℝ)^d`
  (`Nat.cast_pow`, `Nat.cast_ofNat`) since `devSum` uses `(D : ℝ)` with `D = 2^d`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem eSel_spec (m : ℕ) : 2 * m ^ 3 ≤ 2 ^ eSel m := by
  exact Nat.le_pow_clog (by norm_num) _

/-- The offset `2 l + q` of a letter `(l, q)` is below `2 m³ ≤ 2^e`. -/
private lemma offset_lt (m e : ℕ) (he : 2 * m ^ 3 ≤ 2 ^ e) (j : CIdx m) :
    2 * (j.1 : ℕ) + (j.2 : ℕ) < 2 ^ e := by
  have h1 : (j.1 : ℕ) < m ^ 3 := j.1.isLt
  have h2 : (j.2 : ℕ) < 2 := j.2.isLt
  omega

/-- The address of a letter reduced modulo `2^e` is its offset `2 l + q`. -/
private lemma colAddr_mod (m : ℕ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) (e : ℕ) (he : 2 * m ^ 3 ≤ 2 ^ e)
    (j : CIdx m) : colAddr m col e j % 2 ^ e = 2 * (j.1 : ℕ) + (j.2 : ℕ) := by
  unfold colAddr
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (offset_lt m e he j)]

theorem colAddr_div (m : ℕ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) {e : ℕ} (he : 2 * m ^ 3 ≤ 2 ^ e) (j : CIdx m) :
    colAddr m col e j / 2 ^ e = (col j.1 : ℕ) := by
  unfold colAddr
  rw [Nat.mul_comm, Nat.mul_add_div (pow_pos (by norm_num) e), Nat.div_eq_of_lt (offset_lt m e he j), add_zero]

theorem colAddr_inj (m : ℕ) {D : ℕ} (col : Fin (m ^ 3) → Fin D) {e : ℕ} (he : 2 * m ^ 3 ≤ 2 ^ e) :
    Function.Injective (colAddr m col e) := by
  intro j j' h
  have h1 : colAddr m col e j % 2 ^ e = colAddr m col e j' % 2 ^ e := by rw [h]
  rw [colAddr_mod m col e he, colAddr_mod m col e he] at h1
  have hl : (j.1 : ℕ) = j'.1 := by omega
  have hq : (j.2 : ℕ) = j'.2 := by omega
  exact Prod.ext (Fin.ext hl) (Fin.ext hq)

theorem colAddr_lt (m d : ℕ) (col : Fin (m ^ 3) → Fin (2 ^ d)) {e : ℕ} (he : 2 * m ^ 3 ≤ 2 ^ e) (j : CIdx m) :
    colAddr m col e j < 2 ^ (d + e) := by
  have hc : (col j.1 : ℕ) + 1 ≤ 2 ^ d := (col j.1).isLt
  have hr : 2 * (j.1 : ℕ) + (j.2 : ℕ) < 2 ^ e := offset_lt m e he j
  unfold colAddr
  calc (col j.1 : ℕ) * 2 ^ e + (2 * (j.1 : ℕ) + (j.2 : ℕ))
      < (col j.1 : ℕ) * 2 ^ e + 2 ^ e := Nat.add_lt_add_left hr _
    _ = ((col j.1 : ℕ) + 1) * 2 ^ e := by ring
    _ ≤ 2 ^ d * 2 ^ e := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (d + e) := by rw [pow_add]

theorem dev_colAddr (m d : ℕ) (col : Fin (m ^ 3) → Fin (2 ^ d)) {e : ℕ} (he : 2 * m ^ 3 ≤ 2 ^ e)
    (a b : CIdx m → ℝ) (c : ℕ) (hc : c < 2 ^ d) :
    (2 : ℝ) ^ d * ccLin a (colAddr m col e) e c b - ovl a b =
      devSum (⟨c, hc⟩ : Fin (2 ^ d)) (fun l => ∑ q : Fin 2, a (l, q) * b (l, q)) col := by
  have hL : ccLin a (colAddr m col e) e c b
      = ∑ j : CIdx m, (if (col j.1 : ℕ) = c then (1 : ℝ) else 0) * (a j * b j) := by
    unfold ccLin
    simp only [colAddr_div m col he]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hR : devSum (⟨c, hc⟩ : Fin (2 ^ d)) (fun l => ∑ q : Fin 2, a (l, q) * b (l, q)) col
      = ∑ j : CIdx m, ((2 : ℝ) ^ d * (if (col j.1 : ℕ) = c then (1 : ℝ) else 0) - 1) * (a j * b j) := by
    unfold devSum
    simp only [Nat.cast_pow, Nat.cast_ofNat, Fin.ext_iff, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
  rw [hL, hR]
  unfold ovl
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end GwExponent.Algebra
