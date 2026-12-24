-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShOrdDesign

/-!
# ShOrdAdapted: adaptedness of the order-driven lazy stopping rule and decision; power identity



Statements: `ofill_opos`, `ord_adapted_core`, `ordStop_adapted`, `ordDec_adapted`,
`measurable_ordStop`, `ordStop_le`, `isStatTest_ordDec`, `mixPower_ord`.

## Proof plan
* `ofill_opos` [`xfill_lpos`]: `Nat.le_induction` on `k`; base: `if_pos (opos_spec …)`, `zAt`
  with `dif_pos j.isLt`; step: `if_neg`, the contradiction uses `opos_eq_of_order … ⟨k, _⟩ k le_rfl`
  and `opos_injective`.
* `ord_adapted_core` [`adapted_core`]: `out_congr_used`; for `t ∈ used p y` (`y = ofill p O C z`)
  `O.cover _ t ht : t ∈ (O.ord (used p y)).take (O.len (used p y))`, and `O.len … = ordStop p O z ≤ m`
  gives `t ∈ (O.ord (used p y)).take m` (`List.take_subset_take_left`… or `List.IsPrefix` of takes:
  `(List.take_prefix_take_left …).subset`). Then exactly as Q13: index `j < m`, `j < C`
  (`O.length`), `opos_eq_of_order … C`, `opos_predictable`, `ofill_opos` for `z` and `z'`.
* `ordStop_adapted`, `ordDec_adapted`: from `ord_adapted_core` (`.1` rewrites `ordStop`, `.2`).
* `measurable_ordStop`: `measurable_to_countable'`; each fibre is
  `(ofill p O C) ⁻¹' {y | O.len (used p y) = n}`, measurable by `measurable_ofill` and
  `measSet_used hp (fun l => O.len l = n)`.
* `ordStop_le`: `O.len_le _`.
* `isStatTest_ordDec`: `⟨hout.1.comp (measurable_ofill hp O C), fun z => hout.2 _⟩`.
* `mixPower_ord`: `simp only [GWCeiling.Q11.mixPower, opPower, ordDec_tr]`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {T : Type} [DecidableEq T] [Fintype T] {C : ℕ}

theorem ofill_opos (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (z : Fin C → ℝ)
    (j : Fin C) : ∀ k, (j : ℕ) + 1 ≤ k → k ≤ C → ofill p O k z (opos p O j z) = z j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    show (if (O.ord (used p (ofill p O j z)))[(j : ℕ)]? = some (opos p O j z) then zAt z j
      else ofill p O j z (opos p O j z)) = z j
    rw [if_pos (opos_spec p O j z)]
    unfold zAt
    rw [dif_pos j.isLt]
  | succ k hjk ih =>
    intro hk
    show (if (O.ord (used p (ofill p O k z)))[k]? = some (opos p O j z) then zAt z k
      else ofill p O k z (opos p O j z)) = z j
    rw [if_neg]
    · exact ih (by omega)
    · intro heq
      have hk' : k < C := by omega
      have h1 : (O.ord (used p (ofill p O k z)))[k]? = some (opos p O ⟨k, hk'⟩ z) :=
        opos_eq_of_order p O hpre z ⟨k, hk'⟩ k le_rfl
      rw [h1] at heq
      have hkj : (⟨k, hk'⟩ : Fin C) = j := opos_injective p O hpre z (Option.some.inj heq)
      have hkj' : k = (j : ℕ) := by rw [← hkj]
      omega

theorem ord_adapted_core (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) (m : ℕ)
    (z z' : Fin C → ℝ) (hzz : ∀ j : Fin C, (j : ℕ) < m → z j = z' j) (hτ : ordStop p O z ≤ m) :
    used p (ofill p O C z') = used p (ofill p O C z) ∧
      out p (ofill p O C z') [] [] = out p (ofill p O C z) [] [] := by
  apply out_congr_used
  intro t ht
  have hτ' : O.len (used p (ofill p O C z)) ≤ m := hτ
  have ht1 := O.cover _ t ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht1
  have hj1 : j < O.len (used p (ofill p O C z)) ∧
      (O.ord (used p (ofill p O C z)))[j]? = some t := by
    rw [List.getElem?_take] at hj
    split_ifs at hj with h
    · exact ⟨h, hj⟩
  have hjm : j < m := lt_of_lt_of_le hj1.1 hτ'
  have hjN : j < C := by
    by_contra hc
    push_neg at hc
    have := hj1.2
    rw [List.getElem?_eq_none_iff.mpr (by rw [O.length]; exact hc)] at this
    cases this
  have hJ : (O.ord (used p (ofill p O C z)))[j]? = some (opos p O ⟨j, hjN⟩ z) :=
    opos_eq_of_order p O hpre z ⟨j, hjN⟩ C hjN.le
  have hpos : opos p O ⟨j, hjN⟩ z = t := by
    rw [hJ] at hj1
    exact Option.some.inj hj1.2
  have hpred : opos p O ⟨j, hjN⟩ z = opos p O ⟨j, hjN⟩ z' :=
    opos_predictable p O _ z z' (fun i hi => hzz i (by
      have : (i : ℕ) < j := hi
      omega))
  rw [← hpos]
  conv_lhs => rw [hpred]
  rw [ofill_opos p O hpre z' ⟨j, hjN⟩ C hjN le_rfl, ofill_opos p O hpre z ⟨j, hjN⟩ C hjN le_rfl]
  exact (hzz ⟨j, hjN⟩ hjm).symm

theorem ordStop_adapted (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) :
    GWCeiling.Q11.StopAdapted (ordStop p O) := by
  intro m z z' hzz hτ
  have := (ord_adapted_core p O hpre m z z' hzz hτ).1
  unfold ordStop at hτ ⊢
  rw [this]; exact hτ

theorem ordDec_adapted (p : Prog T) (O : LazyOrd T C) (hpre : OrdPrefix p O) :
    GWCeiling.Q11.DecAdapted (ordStop p O) (ordDec p O) := by
  intro m z z' hzz hτ
  exact (ord_adapted_core p O hpre m z z' hzz hτ).2.symm

theorem measurable_ordStop {p : Prog T} (hp : MeasProg p) (O : LazyOrd T C) :
    Measurable (ordStop p O) := by
  apply measurable_to_countable'
  intro n
  exact (measurable_ofill hp O C) (measSet_used hp (fun l => O.len l = n))

theorem ordStop_le (p : Prog T) (O : LazyOrd T C) (z : Fin C → ℝ) : ordStop p O z ≤ C := by
  exact O.len_le _

theorem isStatTest_ordDec {p : Prog T} (hp : MeasProg p) (O : LazyOrd T C)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] [])) :
    TauCeti.IsStatisticalTest (ordDec p O) := by
  exact ⟨hout.1.comp (measurable_ofill hp O C), fun z => hout.2 _⟩

/-- The population power of the order-driven lazy algorithm is that of the program. -/
theorem mixPower_ord {Θ : Type*} [Fintype Θ] {d : ℕ} (p : Prog T) (hp : MeasProg p)
    (O : LazyOrd T C) (hpre : OrdPrefix p O) (wt : Θ → ℝ) (u : Θ → T → Fin d → ℝ)
    (π : Measure (Fin d → ℝ)) :
    GWCeiling.Q11.mixPower (ordDesign p hp O hpre) wt u π (ordDec p O) = opPower p wt u π := by
  simp only [GWCeiling.Q11.mixPower, opPower, ordDec_tr]

end GwPaper.Sg
