-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabInterp

/-!
# The substituted circuit F_g (package `StabSubst`)

Source: STABLE.md sect. 1: "F_g(y, x) = output with every use of g replaced by y; p(x) = F_g(g(x), x)".
Statements: `stab_subst_val_lo` (gates `u ≤ g` of `substC C g` are the lifted original gates), `stab_subst_val`
(back-substitution of every gate value gives the original gate value), `stab_subst_reconstruct` (`F_g(g(x), x) = p(x)`).

Proof plan. `substC` maps gate `t` to `gmapO (if g < t then substO g else liftO)`; `(substC C g).gates[t]? = (C.gates[t]?).map …`
(`List.getElem?_mapIdx`), same length (`List.length_mapIdx`). Strong induction on `u` with `Interp.val_eq_step`/`val_of_le`:
`aeval (backSub C g)` is a ring hom, maps `X (some i) ↦ X i`, `C c ↦ C c`; an operand `gate k` (`k < u`) reads `polyI.val … k`
(`opd_pre_gate`), mapped to `gpoly C k` by induction; a substituted operand `var none` (only when `k = g < u`) maps to
`backSub C g none = gpoly C g`, the same value. Output: same case split with `g < C.size`; `stab_toPoly_eq`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operand lift: for an operand `o` of the original circuit, the operand `liftO o` read in the substituted circuit has
the value `o` read in the original one after back-substitution. Needs the prefix identity `hpre` (`pre_subst`, below
step `t`). -/
private theorem subst_opd_lift (C : Circuit ι) (g t : ℕ)
    (hpre : (polyI.pre (substC C g).gates t).map (MvPolynomial.aeval (backSub C g)) = polyI.pre C.gates t)
    (o : Opd ι) :
    MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (liftO o)) =
      polyI.opd (polyI.pre C.gates t) o := by
  cases o with
  | var i => simp [liftO, polyI, backSub, Interp.opd]
  | const c => simp [liftO, polyI, Interp.opd]
  | gate k =>
    have hz : MvPolynomial.aeval (backSub C g) (0 : MvPolynomial (Option ι) ℝ) = 0 := map_zero _
    show MvPolynomial.aeval (backSub C g) ((polyI.pre (substC C g).gates t).getD k 0) =
      (polyI.pre C.gates t).getD k 0
    rw [← hpre, ← hz, List.getD_map]

/-- Operand substitution: for an operand `o` of the original circuit read in gate `t > g`, the operand `substO g o`
(every reference to gate `g` replaced by the new input `y`) has the same value after back-substitution `y ↦ g(x)`.
Needs the prefix identity `hpre` at step `t`. -/
private theorem subst_opd_sub (C : Circuit ι) (g t : ℕ)
    (hpre : (polyI.pre (substC C g).gates t).map (MvPolynomial.aeval (backSub C g)) = polyI.pre C.gates t)
    (hgt : g < t) (o : Opd ι) :
    MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (substO g o)) =
      polyI.opd (polyI.pre C.gates t) o := by
  cases o with
  | var i => simp [substO, polyI, backSub, Interp.opd]
  | const c => simp [substO, polyI, Interp.opd]
  | gate k =>
    by_cases hk : k = g
    · rw [show substO g (Opd.gate k) = Opd.var none by simp [substO, hk]]
      have hkt : k < t := by omega
      show MvPolynomial.aeval (backSub C g) (MvPolynomial.X none) = polyI.opd (polyI.pre C.gates t) (Opd.gate k)
      rw [Interp.opd_pre_gate]
      simp only [hkt, ↓reduceIte, MvPolynomial.aeval_X]
      rw [hk]
      rfl
    · rw [show substO g (Opd.gate k) = Opd.gate k by simp [substO, hk]]
      exact subst_opd_lift C g t hpre (Opd.gate k)

/-- Gate step of the substituted circuit: if the operands are read as in `hf`, the value of the gate `G` (mapped by
`gmapO f`) is the value of `G` in the original circuit after back-substitution. -/
private theorem subst_step (C : Circuit ι) (g t : ℕ) (f : Opd ι → Opd (Option ι)) (G : Gate ι)
    (hf : ∀ o, MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (f o)) =
      polyI.opd (polyI.pre C.gates t) o) :
    MvPolynomial.aeval (backSub C g) (polyI.step (polyI.pre (substC C g).gates t) (gmapO f G)) =
      polyI.step (polyI.pre C.gates t) G := by
  cases G with
  | add a b =>
    show MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (f a) +
        polyI.opd (polyI.pre (substC C g).gates t) (f b)) =
      polyI.opd (polyI.pre C.gates t) a + polyI.opd (polyI.pre C.gates t) b
    rw [map_add, hf, hf]
  | mul a b =>
    show MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (f a) *
        polyI.opd (polyI.pre (substC C g).gates t) (f b)) =
      polyI.opd (polyI.pre C.gates t) a * polyI.opd (polyI.pre C.gates t) b
    rw [map_mul, hf, hf]

/-- Prefix identity: back-substituting the first `t` gate values of the substituted circuit gives the first `t` gate
values of the original circuit (by induction on `t`). -/
private theorem pre_subst (C : Circuit ι) (g t : ℕ) :
    (polyI.pre (substC C g).gates t).map (MvPolynomial.aeval (backSub C g)) = polyI.pre C.gates t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hS : (substC C g).gates[t]? = (C.gates[t]?).map
        (fun G => if g < t then gmapO (substO g) G else gmapO liftO G) := by
      show (C.gates.mapIdx _)[t]? = _
      rw [List.getElem?_mapIdx]
    simp only [Interp.pre, List.map_append]
    rw [ih]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [hS]
    cases hG : C.gates[t]? with
    | none => simp [polyI]
    | some G =>
      simp only [Option.map_some]
      split_ifs with hgt
      · exact subst_step C g t (substO g) G (fun o => subst_opd_sub C g t ih hgt o)
      · exact subst_step C g t liftO G (fun o => subst_opd_lift C g t ih o)

/-- Back-substitution of every gate value of the substituted circuit gives the value of the original gate
(`pre_subst` read at position `u + 1`). -/
theorem stab_subst_val (C : Circuit ι) (g u : ℕ) :
    MvPolynomial.aeval (backSub C g) (polyI.val (substC C g).gates u) = gpoly C u := by
  show MvPolynomial.aeval (backSub C g) ((polyI.pre (substC C g).gates (u + 1)).getD u 0) =
    (polyI.pre C.gates (u + 1)).getD u 0
  have h := List.getD_map (polyI.pre (substC C g).gates (u + 1)) (0 : MvPolynomial (Option ι) ℝ) (n := u)
    (MvPolynomial.aeval (backSub C g))
  rw [pre_subst, map_zero] at h
  exact h.symm

/-- Back-substitution of the substituted output gives the original polynomial: `F_g(g(x), x) = p(x)`. -/
theorem stab_subst_reconstruct (C : Circuit ι) (g : ℕ) :
    MvPolynomial.aeval (backSub C g) (toPoly (substC C g)) = toPoly C := by
  have hsz : (substC C g).size = C.size := List.length_mapIdx
  have hout : (substC C g).out = if g < C.size then substO g C.out else liftO C.out := rfl
  unfold toPoly
  rw [Interp.run_eq_opd, Interp.run_eq_opd, hsz, hout]
  by_cases hg : g < C.size
  · simp only [hg, ↓reduceIte]
    exact subst_opd_sub C g C.size (pre_subst C g C.size) hg C.out
  · simp only [hg, ↓reduceIte]
    exact subst_opd_lift C g C.size (pre_subst C g C.size) C.out

end GwExponent.Algebra
