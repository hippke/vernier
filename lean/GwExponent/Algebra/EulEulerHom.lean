-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs
import GwExponent.Algebra.StabEulerPol

/-!
# Balanced-product identity for homogeneous operands (package `EulEulerHom`, CONJS Thm 1' (i))

Source: CONJS.md Thm 1' (i) / Lean item 1 `hom_bal_identity`: for homogeneous circuits `P_j = ∑_{π ∈ Bal} E(π)`, one term per
Euler gate (`E(π) = E(π; deg a, deg b)`).

Statements.
* `eul_balSum_hom`: for a product gate `t` with homogeneous operands, `∑_{q ∈ balSet j} Epi C j t q.1 q.2` is
  `Epi C j t (da t) (db t)` if `t ∈ eulSet`, else `0`; for a non-product gate it is `0`.
* `eul_euler_hom`: `P_j = ∑_{t ∈ eulSet} Epi C j t (da t) (db t)` (`j ≥ 2`).

Proof plan.
* `eul_balSum_hom`: unfold `Epi balTerm mulOps`; case on `C.gates[t]?` (`none`/`add`: `balTerm = 0`, `polMap` of `0` is `0`:
  `polMap_zero`-style `simp [polMap]`); for `mul a b`: `hc q.1 (opdP a) = if q.1 = da t then opdP a else 0`
  (`MvPolynomial.homogeneousComponent_of_mem` with `hH`), same for `b`; `Finset.sum_ite_eq`-type collapse over the pair
  (`Finset.sum_eq_single (da t, db t)`); membership in `balSet` decides the `if`. `t ≥ size` gives `C.gates[t]? = none`.
* `eul_euler_hom`: `stab_euler_pol` (StabEulerPol), then `eul_balSum_hom` termwise and `Finset.sum_filter` (`eulSet`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A polynomial homogeneous of degree `d` has vanishing homogeneous components of every other degree `k ≠ d`. -/
private theorem hc_eq_zero_of_ne {p : MvPolynomial ι ℝ} {d k : ℕ} (hp : p.IsHomogeneous d) (hk : k ≠ d) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  rw [MvPolynomial.homogeneousComponent_of_mem (R := ℝ) hp, if_neg hk]

/-- The balanced term of a product gate vanishes at every pair of degrees other than `(da t, db t)`, when both
operands are homogeneous of those degrees. -/
private theorem balTerm_eq_zero_of_ne {C : Circuit ι} {j t : ℕ} {a b : Opd ι} {da db ka kb : ℕ}
    (hm : mulOps C t = some (a, b)) (hA : (opdP C t a).IsHomogeneous da)
    (hB : (opdP C t b).IsHomogeneous db) (hk : (ka, kb) ≠ (da, db)) :
    balTerm C j t ka kb = 0 := by
  have hor : ka ≠ da ∨ kb ≠ db := by
    by_contra h
    push_neg at h
    exact hk (Prod.ext h.1 h.2)
  simp only [balTerm, hm]
  rcases hor with h | h
  · simp [hc_eq_zero_of_ne hA h]
  · simp [hc_eq_zero_of_ne hB h]

/-- The Euler term `Epi` vanishes at every pair of degrees other than `(da t, db t)` (same hypotheses). -/
private theorem epi_eq_zero_of_ne {C : Circuit ι} {j t : ℕ} {a b : Opd ι} {da db ka kb : ℕ}
    (hm : mulOps C t = some (a, b)) (hA : (opdP C t a).IsHomogeneous da)
    (hB : (opdP C t b).IsHomogeneous db) (hk : (ka, kb) ≠ (da, db)) :
    Epi C j t ka kb = 0 := by
  have h0 := balTerm_eq_zero_of_ne (j := j) hm hA hB hk
  funext w
  simp [Epi, h0, polMap]

theorem eul_balSum_hom (C : Circuit ι) {j : ℕ} (da db : ℕ → ℕ) (hH : EulHom C da db) {t : ℕ} (ht : t < C.size) :
    (fun w => ∑ q ∈ balSet j, Epi C j t q.1 q.2 w) =
      fun w => if t ∈ eulSet C j da db then Epi C j t (da t) (db t) w else 0 := by
  funext w
  rcases hg : C.gates[t]? with _ | G
  · -- no gate at `t`: not a product gate
    have hm : mulOps C t = none := by simp [mulOps, hg]
    have hn : t ∉ eulSet C j da db := by simp [eulSet, hm]
    rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro q _
    simp [Epi, balTerm, hm, polMap]
  · cases G with
    | add x y =>
      -- addition gate: not a product gate
      have hm : mulOps C t = none := by simp [mulOps, hg]
      have hn : t ∉ eulSet C j da db := by simp [eulSet, hm]
      rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro q _
      simp [Epi, balTerm, hm, polMap]
    | mul a b =>
      have hm : mulOps C t = some (a, b) := by simp [mulOps, hg]
      have hA : (opdP C t a).IsHomogeneous (da t) := ((hH t ht a b hg).1)
      have hB : (opdP C t b).IsHomogeneous (db t) := ((hH t ht a b hg).2)
      have hmemE : t ∈ eulSet C j da db ↔ (da t, db t) ∈ balSet j := by
        simp [eulSet, hm, ht]
      by_cases hb : (da t, db t) ∈ balSet j
      · rw [if_pos (hmemE.2 hb)]
        rw [Finset.sum_eq_single (da t, db t)
          (fun q _ hq => by simp [epi_eq_zero_of_ne hm hA hB hq])
          (fun h => absurd hb h)]
      · rw [if_neg (fun h => hb (hmemE.1 h))]
        apply Finset.sum_eq_zero
        intro q hq
        have hq' : q ≠ (da t, db t) := by
          intro h
          rw [← h] at hb
          exact hb hq
        simp [epi_eq_zero_of_ne hm hA hB hq']

theorem eul_euler_hom (C : Circuit ι) {j : ℕ} (hj : 2 ≤ j) (da db : ℕ → ℕ) (hH : EulHom C da db) :
    polTensor C j = fun w => ∑ t ∈ eulSet C j da db, Epi C j t (da t) (db t) w := by
  rw [stab_euler_pol C hj]
  funext w
  have hs : ∀ t ∈ range C.size, (∑ q ∈ balSet j, Epi C j t q.1 q.2 w) =
      if t ∈ eulSet C j da db then Epi C j t (da t) (db t) w else 0 :=
    fun t ht => congrFun (eul_balSum_hom C da db hH (j := j) (Finset.mem_range.1 ht)) w
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_mem]
  congr 1
  apply Finset.inter_eq_right.2
  unfold eulSet
  exact Finset.filter_subset _ _

end GwExponent.Algebra
