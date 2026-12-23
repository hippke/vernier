-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusBlock
import GwExponent.Algebra.TorusWHC

/-!
# Construction 2.2 is correct: the graded gates compute the weight components (package `TorusGradeP`)

Source: DEBORDER.md Construction 2.2 ("Since weights are `≥ 0`, `p_{g^{(q)}} = (p_g)^{(q)}` for `q ≤ q_max` (induction)")
and Thm 2 (b) (`P^{(q)} = P_j(out^{(q)})`). Weight component = `MvPolynomial.weightedHomogeneousComponent ω q`.

Statements (`gr := grGates C1 ω Q`, `q ≤ Q`).
* `torus_grade_val`: `polyI.val gr (grRes Q t q) = (polyI.val C1.gates t)^{(q)}` for `t < size C1`.
* `torus_grade_opd`: for `t ≤ size C1` and any operand `o`:
  `polyI.opd (polyI.pre gr (grB Q · t)) (grOpd ω Q t o q) = (polyI.opd (polyI.pre C1.gates t) o)^{(q)}`.
* `torus_toPoly_grCirc`: `toPoly (grCirc C1 ω Q q) = (toPoly C1)^{(q)}`.
* `torus_isML_grCirc`: `C1` multilinear ⇒ `grCirc C1 ω Q q` multilinear.

Proof plan.
* Joint strong induction on `t` (`Nat.strong_induction_on`) of `S(t) := ∀ k < t, ∀ q ≤ Q, val gr (grRes Q k q) = …`.
  Operand step (gives `torus_grade_opd` from `S(t)`): `cases o`.
  `var i`: `grOpd` gives `var i` or `const 0`; `torus_whc_X`; `polyI.const 0 = C 0 = 0` (`map_zero`).
  `const c`: `torus_whc_C`. `gate k`: if `k < t`: LHS `Interp.opd_pre_gate` (`grRes Q k q < grB Q · t`,
  `torus_grRes_lt`, `Nat.mul_le_mul_left`) and RHS `Interp.opd_pre_gate` (`k < t`), then `S(t)`;
  if `k ≥ t`: LHS `polyI.const 0 = 0`, RHS `Interp.opd_pre_gate` gives `polyI.zero = 0`, `map_zero`.
  Gate step at `t < size`: `hg : C1.gates[t]? = some g` (`List.getElem?_eq_getElem`), `Interp.val_eq_step` for `C1`,
  `cases g`: `add a b`: `torus_block_add polyI (fun _ _ => rfl)`, operand step for `a`, `b`, `map_add`;
  `mul a b`: `torus_block_mul polyI (fun _ _ => rfl)`, operand step for `a` (`l ≤ q ≤ Q`) and `b` (`q - l ≤ Q`),
  `torus_whc_mul`.
* `toPoly_grCirc`: `toPoly`, `Interp.run_eq_opd`, `grCirc`, `grOut`; `torus_length_grGates` is not needed:
  `(grCirc …).size = C1.size · grB Q` and `I.pre gr (C1.size · grB Q) = I.pre gr (grB Q · C1.size)` (`mul_comm`);
  then `torus_grade_opd` with `t = size C1`.
* `isML_grCirc`: `torus_toPoly_grCirc`, `torus_whc_isML`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operand step: the weight-`q` component of an operand of gate `t`, read from the graded prefix, is the
weight-`q` component of the operand read from the original prefix, given that all earlier blocks are correct. -/
private theorem grade_opd_aux (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q)
    (hyp : ∀ k < t, ∀ q' ≤ Q, polyI.val (grGates C1 ω Q) (grRes Q k q') =
      MvPolynomial.weightedHomogeneousComponent ω q' (polyI.val C1.gates k)) (o : Opd ι) :
    polyI.opd (polyI.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t o q) =
      MvPolynomial.weightedHomogeneousComponent ω q (polyI.opd (polyI.pre C1.gates t) o) := by
  cases o with
  | var i =>
    have hL : polyI.opd (polyI.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t (.var i) q) =
        if ω i = q then MvPolynomial.X i else 0 := by
      show polyI.opd _ (if ω i = q then .var i else .const 0) = _
      split_ifs
      · rfl
      · simp [Interp.opd, polyI]
    have hR : MvPolynomial.weightedHomogeneousComponent ω q (polyI.opd (polyI.pre C1.gates t) (.var i)) =
        if ω i = q then MvPolynomial.X i else 0 :=
      torus_whc_X ω q i
    rw [hL, hR]
  | const c =>
    have hL : polyI.opd (polyI.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t (.const c) q) =
        if q = 0 then MvPolynomial.C c else 0 := by
      show polyI.opd _ (if q = 0 then .const c else .const 0) = _
      split_ifs
      · rfl
      · simp [Interp.opd, polyI]
    have hR : MvPolynomial.weightedHomogeneousComponent ω q (polyI.opd (polyI.pre C1.gates t) (.const c)) =
        if q = 0 then MvPolynomial.C c else 0 :=
      torus_whc_C ω q c
    rw [hL, hR]
  | gate k =>
    show polyI.opd _ (if k < t then .gate (grRes Q k q) else .const 0) = _
    rw [Interp.opd_pre_gate polyI C1.gates t k]
    split_ifs with hkt
    · have hlt : grRes Q k q < grB Q * t :=
        lt_of_lt_of_le (torus_grRes_lt hq k) (Nat.mul_le_mul_left (grB Q) (Nat.succ_le_of_lt hkt))
      rw [Interp.opd_pre_gate]
      simp only [hlt, ↓reduceIte]
      exact hyp k hkt q hq
    · simp [Interp.opd, polyI]

/-- Joint strong induction on the gate index `t`: the weight-`q` components of all gates `< t` are correct. -/
private theorem grade_val_strong (C1 : Circuit ι) (ω : ι → ℕ) (Q : ℕ) (t : ℕ) :
    t < C1.size → ∀ q ≤ Q, polyI.val (grGates C1 ω Q) (grRes Q t q) =
      MvPolynomial.weightedHomogeneousComponent ω q (polyI.val C1.gates t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht q hq
  have ht' : t < C1.gates.length := ht
  have hyp : ∀ k < t, ∀ q' ≤ Q, polyI.val (grGates C1 ω Q) (grRes Q k q') =
      MvPolynomial.weightedHomogeneousComponent ω q' (polyI.val C1.gates k) :=
    fun k hk q' hq' => ih k hk (lt_trans hk ht) q' hq'
  have hO : ∀ q' ≤ Q, ∀ o : Opd ι,
      polyI.opd (polyI.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t o q') =
        MvPolynomial.weightedHomogeneousComponent ω q' (polyI.opd (polyI.pre C1.gates t) o) :=
    fun q' hq' o => grade_opd_aux C1 ω hq' hyp o
  obtain ⟨g, hg⟩ : ∃ g, C1.gates[t]? = some g := ⟨C1.gates[t], List.getElem?_eq_getElem ht'⟩
  have hgt : C1.gates[t] = g := Option.some.inj ((List.getElem?_eq_getElem ht').symm.trans hg)
  cases g with
  | add a b =>
    rw [torus_block_add polyI (fun _ _ => rfl) C1 ω hq ht hg, hO q hq a, hO q hq b]
    have hval : polyI.val C1.gates t =
        polyI.opd (polyI.pre C1.gates t) a + polyI.opd (polyI.pre C1.gates t) b := by
      rw [Interp.val_eq_step polyI C1.gates ht', hgt]
      rfl
    rw [hval, map_add]
  | mul a b =>
    rw [torus_block_mul polyI (fun _ _ => rfl) C1 ω hq ht hg]
    have hval : polyI.val C1.gates t =
        polyI.opd (polyI.pre C1.gates t) a * polyI.opd (polyI.pre C1.gates t) b := by
      rw [Interp.val_eq_step polyI C1.gates ht', hgt]
      rfl
    rw [hval, torus_whc_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [hO l (le_trans hl' hq) a, hO (q - l) (le_trans (Nat.sub_le q l) hq) b]
    rfl

theorem torus_grade_val (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q) (ht : t < C1.size) :
    polyI.val (grGates C1 ω Q) (grRes Q t q) =
      MvPolynomial.weightedHomogeneousComponent ω q (polyI.val C1.gates t) := by
  exact grade_val_strong C1 ω Q t ht q hq

theorem torus_grade_opd (C1 : Circuit ι) (ω : ι → ℕ) {Q t q : ℕ} (hq : q ≤ Q) (ht : t ≤ C1.size)
    (o : Opd ι) :
    polyI.opd (polyI.pre (grGates C1 ω Q) (grB Q * t)) (grOpd ω Q t o q) =
      MvPolynomial.weightedHomogeneousComponent ω q (polyI.opd (polyI.pre C1.gates t) o) := by
  exact grade_opd_aux C1 ω hq (fun _ hk _ hq' => torus_grade_val C1 ω hq' (lt_of_lt_of_le hk ht)) o

theorem torus_toPoly_grCirc (C1 : Circuit ι) (ω : ι → ℕ) {Q q : ℕ} (hq : q ≤ Q) :
    toPoly (grCirc C1 ω Q q) = MvPolynomial.weightedHomogeneousComponent ω q (toPoly C1) := by
  have hlen : (grGates C1 ω Q).length = C1.size * grB Q := torus_length_grGates C1 ω Q
  unfold toPoly
  rw [Interp.run_eq_opd]
  show polyI.opd (polyI.pre (grGates C1 ω Q) (grGates C1 ω Q).length) (grOpd ω Q C1.size C1.out q) = _
  rw [hlen, mul_comm C1.size (grB Q), torus_grade_opd C1 ω hq (le_refl C1.size) C1.out]
  rfl

theorem torus_isML_grCirc (C1 : Circuit ι) (hC1 : IsML (toPoly C1)) (ω : ι → ℕ) {Q q : ℕ} (hq : q ≤ Q) :
    IsML (toPoly (grCirc C1 ω Q q)) := by
  rw [torus_toPoly_grCirc C1 ω hq]
  exact torus_whc_isML ω q hC1

end GwExponent.Algebra
