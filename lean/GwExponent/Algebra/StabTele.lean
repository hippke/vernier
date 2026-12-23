-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabHomog
import GwExponent.Algebra.StabInterp

/-!
# One gate in the telescoping sum (package `StabTele`, core of STABLE Prop 2.1)

Source: STABLE.md Prop 2.1; this is the algebraic form of the "inclusion-exclusion telescopes" remark of sect. 2.4. For a gate `t` put
`H(t) = ∑_{m ∈ topSet j} hc m (g_t) · hc (j-m) (Q_t)` (the part of `g_t Q_t` in which the gate carries more than `j/2` of the degree).
Then the contribution of gate `t` to the operands' `H` through the chain rule is `H(t)` minus the balanced terms of `t`:
`∑_{k < t} ∑_{m ∈ topSet j} hc m (g_k) · hc (j-m) (loc t k · Q_t) = H(t) - ∑_{(ka,kb) ∈ Bal_j} balTerm t ka kb`.

Proof plan. Cases on `C.gates[t]?` (`none` impossible since `t < size`).
* `add a b`: `loc t k = [a = gate k] + [b = gate k]`; the `k`-sum picks the gate operands (`Finset.sum_ite_eq`); `hc m (g_t) =
  hc m (opdP a) + hc m (opdP b)` (`stab_gpoly_add`, linearity); an operand `var i` or `const c` has `hc m = 0` for `m ∈ topSet j`
  (`m ≥ 2` since `j ≥ 2`; `stab_hc_X`, `stab_hc_C`), invalid references read `0`; `balTerm = 0` (`mulOps = none`).
* `mul a b`: LHS `= ∑_m hc m (A) hc (j-m) (B Q) + ∑_m hc m (B) hc (j-m) (A Q)` (`A, B` the operand polynomials, gate operands only,
  input/constant operands contribute `0` as above); expand with `stab_hc_mul_sum`:
  `∑_{m > j/2} ∑_{kb} hc m A hc kb B hc (j-m-kb) Q` and symmetrically. `H(t) = ∑_{K > j/2} ∑_{ka + kb = K} hc ka A hc kb B hc (j-K) Q`.
  Split the index set `{ka + kb > j/2, ka + kb ≤ j}` into `Bal` (`ka, kb ≤ j/2`), `{ka > j/2}`, `{kb > j/2}` (disjoint because
  `ka + kb ≤ j`): `Finset.sum_filter_add_sum_filter_not` twice, reindex (`Finset.sum_bij`/`sum_nbij'` between antidiagonal pairs and
  `range` pairs; terms with `j - ka - kb` truncated never occur because `ka + kb ≤ j` is in every index set).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in `topSet j` as two linear inequalities. -/
private theorem tele_mem_topSet {j m : ℕ} : m ∈ topSet j ↔ m ≤ j ∧ j < 2 * m := by
  simp only [topSet, mem_filter, mem_range]
  omega

/-- For `m ≥ 2` the degree-`m` part of an input or a constant vanishes, so the earlier gates are picked out only by
the reference indicators: the sum over `k < t` of `hc m (g_k)` against `isRef k o` is `hc m` of the operand `o`. -/
private theorem tele_operand (C : Circuit ι) (t : ℕ) (o : Opd ι) {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (P : MvPolynomial ι ℝ) :
    ∑ k ∈ range t, hc m (gpoly C k) * hc n (((isRef k o : ℕ) : MvPolynomial ι ℝ) * P) =
      hc m (opdP C t o) * hc n P := by
  cases o with
  | var i =>
    have h1 : m ≠ 1 := by omega
    simp [isRef, stab_opdP_var, stab_hc_X, h1]
  | const c =>
    have h0 : m ≠ 0 := by omega
    simp [isRef, stab_opdP_const, stab_hc_C, h0]
  | gate k0 =>
    by_cases hk : k0 < t
    · rw [Finset.sum_eq_single k0]
      · simp [isRef, stab_opdP_gate, hk]
      · intro k _ hne
        simp [isRef, Ne.symm hne]
      · intro h
        exact absurd (mem_range.2 hk) h
    · rw [Finset.sum_eq_zero]
      · simp [stab_opdP_gate, hk]
      · intro k hkt
        have hne : k0 ≠ k := by
          have := mem_range.1 hkt
          omega
        simp [isRef, hne]

/-- Degree-`K` part of a product, written as a sum over the split `K = k + (K - k)`. -/
private theorem tele_hc_mul (P R : MvPolynomial ι ℝ) (K : ℕ) :
    hc K (P * R) = ∑ k ∈ range (K + 1), hc k P * hc (K - k) R := by
  simp only [stab_hc_mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]

/-- First balanced-type expansion: the `A`-part of `S_1` as a double sum over the square. -/
private theorem tele_S1 (A B Q : MvPolynomial ι ℝ) (j : ℕ) :
    ∑ m ∈ topSet j, hc m A * hc (j - m) (B * Q) =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        if j < 2 * a ∧ a + b ≤ j then hc a A * hc b B * hc (j - a - b) Q else 0 := by
  rw [topSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hmr => ?_
  have hmle : m ≤ j := Nat.lt_succ_iff.mp (mem_range.1 hmr)
  by_cases hmj : j < 2 * m
  · have hfilt : (range (j + 1)).filter (fun b => m + b ≤ j) = range (j - m + 1) := by
      ext b
      simp only [mem_filter, mem_range]
      omega
    simp only [hmj, ite_true, true_and]
    rw [← Finset.sum_filter, hfilt, tele_hc_mul B Q (j - m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp [hmj]

/-- Second expansion: the `B`-part, with the roles of the two indices exchanged. -/
private theorem tele_S2 (A B Q : MvPolynomial ι ℝ) (j : ℕ) :
    ∑ m ∈ topSet j, hc m B * hc (j - m) (A * Q) =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        if j < 2 * b ∧ a + b ≤ j then hc a A * hc b B * hc (j - a - b) Q else 0 := by
  rw [Finset.sum_comm, topSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hmr => ?_
  have hmle : m ≤ j := Nat.lt_succ_iff.mp (mem_range.1 hmr)
  by_cases hmj : j < 2 * m
  · have hfilt : (range (j + 1)).filter (fun a => a + m ≤ j) = range (j - m + 1) := by
      ext a
      simp only [mem_filter, mem_range]
      omega
    simp only [hmj, ite_true, true_and]
    rw [← Finset.sum_filter, hfilt, tele_hc_mul A Q (j - m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show j - k - m = j - m - k by omega]
    ring
  · simp [hmj]

/-- The homogeneous product term `H(t)` as a double sum over the square. -/
private theorem tele_H (A B Q : MvPolynomial ι ℝ) (j : ℕ) :
    ∑ m ∈ topSet j, hc m (A * B) * hc (j - m) Q =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        if j < 2 * (a + b) ∧ a + b ≤ j then hc a A * hc b B * hc (j - a - b) Q else 0 := by
  have hfib : ∀ m ∈ topSet j, hc m (A * B) * hc (j - m) Q =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        if a + b = m then hc a A * hc b B * hc (j - a - b) Q else 0 := by
    intro m hm
    have hm' := tele_mem_topSet.1 hm
    rw [stab_hc_mul_sum, Finset.sum_mul, ← Finset.sum_product', ← Finset.sum_filter]
    have hset : (range (j + 1) ×ˢ range (j + 1)).filter (fun p : ℕ × ℕ => p.1 + p.2 = m) =
        antidiagonal m := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [show j - x.1 - x.2 = j - m by omega]
  rw [Finset.sum_congr rfl hfib, Finset.sum_comm (s := topSet j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [tele_mem_topSet]
  split_ifs <;> first | rfl | (exfalso; omega)

omit [Fintype ι] [DecidableEq ι] in
/-- The balanced sum as a double sum over the square. -/
private theorem tele_bal (A B Q : MvPolynomial ι ℝ) (j : ℕ) :
    ∑ q ∈ balSet j, hc q.1 A * hc q.2 B * hc (j - q.1 - q.2) Q =
      ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1),
        if 2 * a ≤ j ∧ 2 * b ≤ j ∧ j < 2 * (a + b) ∧ a + b ≤ j then
          hc a A * hc b B * hc (j - a - b) Q else 0 := by
  rw [balSet, Finset.sum_filter, Finset.sum_product]

/-- Pure algebra of the product gate: the three expansions combine pointwise on the square, because the sets
`{a > j/2}`, `{b > j/2}` and `balSet` partition `{a + b > j/2, a + b ≤ j}`. -/
private theorem tele_mul_core (A B Q : MvPolynomial ι ℝ) (j : ℕ) :
    ∑ m ∈ topSet j, hc m A * hc (j - m) (B * Q) + ∑ m ∈ topSet j, hc m B * hc (j - m) (A * Q) =
      ∑ m ∈ topSet j, hc m (A * B) * hc (j - m) Q -
        ∑ q ∈ balSet j, hc q.1 A * hc q.2 B * hc (j - q.1 - q.2) Q := by
  rw [tele_S1, tele_S2, tele_H, tele_bal]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

theorem stab_tele_gate (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) {t : ℕ} (ht : t < C.size) :
    ∑ k ∈ range t, ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) =
      ∑ m ∈ topSet j, hc m (gpoly C t) * hc (j - m) (ctx C t) - ∑ q ∈ balSet j, balTerm C j t q.1 q.2 := by
  have ht' : t < C.gates.length := ht
  obtain ⟨G, hG⟩ : ∃ G, C.gates[t]? = some G := ⟨_, List.getElem?_eq_getElem ht'⟩
  cases G with
  | add a b =>
    have hloc : ∀ k, loc C t k * ctx C t =
        ((isRef k a : ℕ) : MvPolynomial ι ℝ) * ctx C t + ((isRef k b : ℕ) : MvPolynomial ι ℝ) * ctx C t := by
      intro k
      simp only [loc, hG]
      ring
    have key : ∀ m ∈ topSet j, ∑ k ∈ range t, hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) =
        hc m (opdP C t a) * hc (j - m) (ctx C t) + hc m (opdP C t b) * hc (j - m) (ctx C t) := by
      intro m hm
      have hm2 : 2 ≤ m := by
        have := tele_mem_topSet.1 hm
        omega
      simp only [hloc, map_add, mul_add, Finset.sum_add_distrib]
      rw [tele_operand C t a hm2, tele_operand C t b hm2]
    have hbal0 : ∑ q ∈ balSet j, balTerm C j t q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q _ => by simp [balTerm, mulOps, hG]
    rw [Finset.sum_comm, Finset.sum_congr rfl key, hbal0, stab_gpoly_add C hG, sub_zero]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul a b =>
    have hloc : ∀ k, loc C t k * ctx C t =
        ((isRef k a : ℕ) : MvPolynomial ι ℝ) * (opdP C t b * ctx C t) +
          ((isRef k b : ℕ) : MvPolynomial ι ℝ) * (opdP C t a * ctx C t) := by
      intro k
      simp only [loc, hG]
      ring
    have key : ∀ m ∈ topSet j, ∑ k ∈ range t, hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) =
        hc m (opdP C t a) * hc (j - m) (opdP C t b * ctx C t) +
          hc m (opdP C t b) * hc (j - m) (opdP C t a * ctx C t) := by
      intro m hm
      have hm2 : 2 ≤ m := by
        have := tele_mem_topSet.1 hm
        omega
      simp only [hloc, map_add, mul_add, Finset.sum_add_distrib]
      rw [tele_operand C t a hm2, tele_operand C t b hm2]
    have hbal : ∑ q ∈ balSet j, balTerm C j t q.1 q.2 =
        ∑ q ∈ balSet j, hc q.1 (opdP C t a) * hc q.2 (opdP C t b) * hc (j - q.1 - q.2) (ctx C t) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [balTerm, mulOps, hG]
    rw [Finset.sum_comm, Finset.sum_congr rfl key, hbal, stab_gpoly_mul C hG, Finset.sum_add_distrib]
    exact tele_mul_core _ _ _ j

end GwExponent.Algebra
