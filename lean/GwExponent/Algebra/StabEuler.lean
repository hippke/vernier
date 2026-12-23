-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabTele

/-!
# Balanced-product identity, polynomial form (package `StabEuler`, STABLE Prop 2.1)

Statement: for `j ≥ 2` and every circuit, `p_j = ∑_{product gates π} ∑_{(ka, kb) ∈ Bal_j} a_{ka} b_{kb} (Q_π)_{j-ka-kb}`
(non-product gates have `balTerm = 0`). STABLE proves the polarised form by parse trees; this is the equivalent identity of degree-`j`
parts, proved by telescoping.

Proof plan. `S := ∑_{k < size} H(k)` with `H` as in StabTele. Expand `Q_k` once (`stab_ctx_eq`):
`S = Out + ∑_{k < size} ∑_{t ∈ Ioo k size} ∑_m hc m (g_k) hc (j-m) (loc t k Q_t)` where
`Out = ∑_{k < size} [out = gate k] ∑_m hc m (g_k) hc (j-m) 1 = hc j (p)` (`hc (j-m) 1 = 0` unless `m = j`, `j ∈ topSet j`; `stab_toPoly_eq`;
if the output is an input, a constant or an invalid reference, `hc j p = 0` for `j ≥ 2` by `stab_hc_X`, `stab_hc_C`).
Swap the double sum (`Finset.sum_sigma'` / `Finset.sum_comm'`: pairs `k < t < size`) and use `stab_tele_gate` for each `t`:
`S = hc j p + ∑_{t < size} (H(t) - Bal(t)) = hc j p + S - ∑_t Bal(t)`; cancel `S` (`linarith`/`sub_eq_zero` in the ring).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
open scoped Classical in
/-- The indicator `isRef k o` of a use of gate `k` as an operand `o`, as a polynomial. -/
private lemma isRef_cast_eq_ite (k : ℕ) (o : Opd ι) :
    ((isRef k o : ℕ) : MvPolynomial ι ℝ) = if o = .gate k then 1 else 0 := by
  cases o with
  | var i => simp [isRef]
  | const c => simp [isRef]
  | gate k' =>
    by_cases h : k' = k
    · subst h; simp [isRef]
    · simp [isRef, h]

/-- The degree-`d` component of the constant polynomial `1`. -/
private lemma hc_one (d : ℕ) : hc d (1 : MvPolynomial ι ℝ) = if d = 0 then 1 else 0 := by
  have h := stab_hc_C (ι := ι) 1 d
  simpa using h

open scoped Classical in
/-- One gate's share of the output term: only `m = j` contributes, and it is present iff the output is that gate. -/
private lemma out_term (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) =
      if C.out = .gate k then hc j (gpoly C k) else 0 := by
  rw [isRef_cast_eq_ite]
  split_ifs with h
  · have h1 : ∀ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) (1 : MvPolynomial ι ℝ) =
        if m = j then hc j (gpoly C k) else 0 := by
      intro m hm
      have hmj : m ≤ j := by
        have := (Finset.mem_filter.1 hm).1
        have := Finset.mem_range.1 this
        omega
      rw [hc_one]
      by_cases hmj' : m = j
      · subst hmj'; simp
      · have : j - m ≠ 0 := by omega
        simp [this, hmj']
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    have hjmem : j ∈ topSet j := by
      unfold topSet
      rw [Finset.mem_filter, Finset.mem_range]
      constructor <;> omega
    rw [if_pos hjmem]
  · simp

open scoped Classical in
/-- The output contribution: summing the one-gate shares over the gates gives `hc j` of the output operand. -/
private lemma out_sum (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) :
    ∑ k ∈ range C.size, ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) =
      hc j (opdP C C.size C.out) := by
  rw [Finset.sum_congr rfl (fun k _ => out_term C hj k)]
  cases hout : C.out with
  | var i =>
    rw [stab_opdP_var, stab_hc_X, if_neg (by omega)]
    simp
  | const c =>
    rw [stab_opdP_const, stab_hc_C, if_neg (by omega)]
    simp
  | gate k' =>
    simp only [Opd.gate.injEq]
    rw [Finset.sum_ite_eq, stab_opdP_gate]
    simp [Finset.mem_range]
    split_ifs <;> simp_all

/-- Expansion of one context: `H(k)` splits into its output part and the telescoping part over `t ∈ (k, size)`. -/
private lemma H_split (C : Circuit ι) {j : ℕ} {k : ℕ} (hk : k ∈ range C.size) :
    ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) (ctx C k) =
      (∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) ((isRef k C.out : ℕ) : MvPolynomial ι ℝ)) +
        ∑ t ∈ Ioo k C.size, ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) := by
  rw [stab_ctx_eq, if_pos (mem_range.1 hk)]
  simp only [map_add, map_sum, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem stab_euler_poly (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) :
    hc j (toPoly C) = ∑ t ∈ range C.size, ∑ q ∈ balSet j, balTerm C j t q.1 q.2 := by
  -- the total `S` splits into the output term and the swapped telescoping double sum
  have hS : ∑ k ∈ range C.size, ∑ m ∈ topSet j, hc m (gpoly C k) * hc (j - m) (ctx C k) =
      hc j (toPoly C) + ∑ t ∈ range C.size, ∑ k ∈ range t, ∑ m ∈ topSet j,
        hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) := by
    rw [Finset.sum_congr rfl (fun k hk => H_split C hk), Finset.sum_add_distrib, out_sum C hj,
      stab_toPoly_eq]
    congr 1
    exact Finset.sum_comm' (fun k t => by simp only [mem_range, mem_Ioo]; omega)
  -- each gate contributes `H(t)` minus its balanced terms (`stab_tele_gate`)
  have hT : ∑ t ∈ range C.size, ∑ k ∈ range t, ∑ m ∈ topSet j,
      hc m (gpoly C k) * hc (j - m) (loc C t k * ctx C t) =
      ∑ t ∈ range C.size, (∑ m ∈ topSet j, hc m (gpoly C t) * hc (j - m) (ctx C t) -
        ∑ q ∈ balSet j, balTerm C j t q.1 q.2) :=
    Finset.sum_congr rfl (fun t ht => stab_tele_gate C hj (mem_range.1 ht))
  rw [Finset.sum_sub_distrib] at hT
  linear_combination -hS - hT

end GwExponent.Algebra
