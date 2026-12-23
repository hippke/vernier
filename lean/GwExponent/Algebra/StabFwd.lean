-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabSubst

/-!
# Forward-mode derivative of the substituted circuit (package `StabFwd`)

Source: STABLE.md Lemma 1.1 (chain rule). The `y`-derivative of every gate of `F_g`, back-substituted, is the forward-mode derivative
`fwdD C g u`; for the output it is `outD C g`. Hence `ctxDeriv C g = outD C g`.

Proof plan. Lemma `fwdPre_getD`: `(fwdPre C g t).getD k 0 = fwdD C g k` for `k < t`, `= 0` for `k ≥ t` (as `pre_getD_of_lt`/`_of_le`,
`fwdPre` has length `t`). `stab_fwd_val`: strong induction on `u`; for `u ≥ size` both sides are `0` (`val_of_le`, `C.gates[u]? = none`);
for `u ≤ g` the gate is lifted, contains no `X none` (its value lies in the image of `rename some`; `pderiv_rename`-type lemma or direct
induction: `pderiv none (rename some p) = 0`), and `fwdD = 0` (`¬ g < u`); for `u > g`: `Derivation.leibniz` (`pderiv` of a product),
`map_add`, the operand cases: `X none` ↦ `1` = `dOp` of `gate g`; `gate k`, `k < u`, `k ≠ g` ↦ induction; invalid references ↦ `0`;
`aeval (backSub C g)` of operand values = `opdP C u ·` by `stab_subst_val`. `stab_ctxDeriv_eq_outD`: same at the output
(`substC`'s output is `substO g C.out` iff `g < size`), `toPoly = run` and `run_eq_opd`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A gate lookup `gs[k]? = some G` unfolds the value of gate `k` by one step. -/
private theorem val_eq_of_get {V : Type*} (I : Interp ι V) (gs : List (Gate ι)) {k : ℕ} {G : Gate ι}
    (h : gs[k]? = some G) : I.val gs k = I.step (I.pre gs k) G := by
  unfold Interp.val
  rw [Interp.pre, List.getD_append_right _ _ _ _ (by simp [Interp.pre_length]), Interp.pre_length,
    Nat.sub_self, List.getD_cons_zero, h]

/-- The list of forward derivatives has length `t`. -/
private theorem fwdPre_length (C : Circuit ι) (g t : ℕ) : (fwdPre C g t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [fwdPre, ih]

/-- Entries below the length of the forward list are the forward derivatives `fwdD`. -/
private theorem fwdPre_getD_of_lt (C : Circuit ι) (g : ℕ) {k t : ℕ} (hk : k < t) :
    (fwdPre C g t).getD k 0 = fwdD C g k := by
  have key : ∀ t', k + 1 ≤ t' → (fwdPre C g t').getD k 0 = (fwdPre C g (k + 1)).getD k 0 := by
    intro t' ht'
    induction t', ht' using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [fwdPre, List.getD_append _ _ _ _ (by rw [fwdPre_length]; omega), ih]
  exact key t hk

/-- Entries at or above the length of the forward list are `0`. -/
private theorem fwdPre_getD_of_le (C : Circuit ι) (g : ℕ) {k t : ℕ} (hk : t ≤ k) :
    (fwdPre C g t).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by rw [fwdPre_length]; exact hk)

/-- One-step unfolding of `fwdD`: gate `u` contributes only when `g < u`. -/
private theorem fwdD_eq (C : Circuit ι) (g u : ℕ) :
    fwdD C g u = if g < u then (match C.gates[u]? with
      | some (.add a b) => dOp g (fwdPre C g u) a + dOp g (fwdPre C g u) b
      | some (.mul a b) => dOp g (fwdPre C g u) a * opdP C u b + opdP C u a * dOp g (fwdPre C g u) b
      | none => 0) else 0 := by
  unfold fwdD
  rw [fwdPre, List.getD_append_right _ _ _ _ (by rw [fwdPre_length]), fwdPre_length, Nat.sub_self,
    List.getD_cons_zero]
  rfl

/-- The gates of the substituted circuit are the gates of `C`, mapped by `substO` or `liftO`. -/
private theorem substC_getElem? (C : Circuit ι) (g t : ℕ) :
    (substC C g).gates[t]? = (C.gates[t]?).map
      (fun G => if g < t then gmapO (substO g) G else gmapO liftO G) := by
  simp only [substC, List.getElem?_mapIdx]

/-- The substituted circuit has the same number of gates. -/
private theorem substC_length (C : Circuit ι) (g : ℕ) : (substC C g).gates.length = C.size := by
  simp [substC, Circuit.size]

/-- Operands of a lifted gate have zero `y`-derivative when all earlier gates do. -/
private theorem subst_opd_lift_pderiv (C : Circuit ι) (g t : ℕ)
    (hD : ∀ k < t, MvPolynomial.pderiv none (polyI.val (substC C g).gates k) = 0) (o : Opd ι) :
    MvPolynomial.pderiv none (polyI.opd (polyI.pre (substC C g).gates t) (liftO o)) = 0 := by
  cases o with
  | var i =>
    show MvPolynomial.pderiv none (MvPolynomial.X (some i)) = 0
    exact MvPolynomial.pderiv_X_of_ne (by simp)
  | const c => exact MvPolynomial.pderiv_C
  | gate k =>
    show MvPolynomial.pderiv none (polyI.opd (polyI.pre (substC C g).gates t) (Opd.gate k)) = 0
    rw [Interp.opd_pre_gate]
    split_ifs with hk
    · exact hD k hk
    · exact map_zero _

/-- Operands of a substituted gate `u > g`: the `y`-derivative and the value of the operand, read in the
substituted circuit, are the forward derivative `dOp` and the original operand value `opdP`. -/
private theorem subst_opd_fwd (C : Circuit ι) (g t : ℕ) (hgt : g < t)
    (hD : ∀ k < t, MvPolynomial.aeval (backSub C g)
      (MvPolynomial.pderiv none (polyI.val (substC C g).gates k)) = fwdD C g k) (o : Opd ι) :
    MvPolynomial.aeval (backSub C g)
        (MvPolynomial.pderiv none (polyI.opd (polyI.pre (substC C g).gates t) (substO g o))) =
      dOp g (fwdPre C g t) o ∧
    MvPolynomial.aeval (backSub C g) (polyI.opd (polyI.pre (substC C g).gates t) (substO g o)) =
      opdP C t o := by
  cases o with
  | var i =>
    constructor
    · show MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (MvPolynomial.X (some i))) =
        dOp g (fwdPre C g t) (Opd.var i)
      rw [MvPolynomial.pderiv_X_of_ne (by simp), map_zero]
      rfl
    · show MvPolynomial.aeval (backSub C g) (MvPolynomial.X (some i)) = opdP C t (Opd.var i)
      rw [MvPolynomial.aeval_X]
      rfl
  | const c =>
    constructor
    · show MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (MvPolynomial.C c)) =
        dOp g (fwdPre C g t) (Opd.const c)
      rw [MvPolynomial.pderiv_C, map_zero]
      rfl
    · show MvPolynomial.aeval (backSub C g) (MvPolynomial.C c) = opdP C t (Opd.const c)
      rw [MvPolynomial.aeval_C]
      rfl
  | gate k =>
    by_cases hkg : k = g
    · have hsub : substO g (Opd.gate k) = (Opd.var none : Opd (Option ι)) := by simp [substO, hkg]
      rw [hsub]
      constructor
      · show MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (MvPolynomial.X none)) =
          dOp g (fwdPre C g t) (Opd.gate k)
        rw [MvPolynomial.pderiv_X_self, map_one]
        simp [dOp, hkg]
      · show MvPolynomial.aeval (backSub C g) (MvPolynomial.X none) = opdP C t (Opd.gate k)
        rw [MvPolynomial.aeval_X]
        unfold opdP
        rw [Interp.opd_pre_gate, if_pos (hkg ▸ hgt), hkg]
        rfl
    · have hsub : substO g (Opd.gate k) = (Opd.gate k : Opd (Option ι)) := by simp [substO, hkg]
      rw [hsub]
      rw [Interp.opd_pre_gate]
      by_cases hkt : k < t
      · rw [if_pos hkt]
        constructor
        · show MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (polyI.val (substC C g).gates k)) =
            (if k = g then 1 else (fwdPre C g t).getD k 0)
          rw [if_neg hkg, fwdPre_getD_of_lt C g hkt]
          exact hD k hkt
        · have hv := stab_subst_val C g k
          rw [hv]
          unfold opdP
          rw [Interp.opd_pre_gate, if_pos hkt]
          rfl
      · rw [if_neg hkt]
        constructor
        · show MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (0 : MvPolynomial (Option ι) ℝ)) =
            (if k = g then 1 else (fwdPre C g t).getD k 0)
          rw [map_zero, map_zero, if_neg hkg, fwdPre_getD_of_le C g (by omega)]
        · show MvPolynomial.aeval (backSub C g) (0 : MvPolynomial (Option ι) ℝ) = opdP C t (Opd.gate k)
          rw [map_zero]
          unfold opdP
          rw [Interp.opd_pre_gate, if_neg hkt]
          rfl

/-- Main induction: for every gate `u`, its substituted value vanishes in `y` when `u ≤ g`, and its
back-substituted `y`-derivative is the forward derivative `fwdD`. -/
private theorem stab_fwd_main (C : Circuit ι) (g u : ℕ) :
    (u ≤ g → MvPolynomial.pderiv none (polyI.val (substC C g).gates u) = 0) ∧
    MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (polyI.val (substC C g).gates u)) =
      fwdD C g u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  by_cases hsz : C.size ≤ u
  · have hv : polyI.val (substC C g).gates u = 0 :=
      Interp.val_of_le polyI _ (by rw [substC_length]; exact hsz)
    have hn : C.gates[u]? = none := List.getElem?_eq_none hsz
    refine ⟨fun _ => by rw [hv, map_zero], ?_⟩
    rw [hv, map_zero, fwdD_eq, hn]
    split_ifs <;> rfl
  · push_neg at hsz
    obtain ⟨G, hG⟩ : ∃ G, C.gates[u]? = some G := ⟨_, List.getElem?_eq_getElem hsz⟩
    have hG' : (substC C g).gates[u]? =
        some (if g < u then gmapO (substO g) G else gmapO liftO G) := by
      rw [substC_getElem?, hG]
      rfl
    by_cases hgu : g < u
    · have hS : (substC C g).gates[u]? = some (gmapO (substO g) G) := by
        rw [hG', if_pos hgu]
      have hkey : ∀ k < u, MvPolynomial.aeval (backSub C g)
          (MvPolynomial.pderiv none (polyI.val (substC C g).gates k)) = fwdD C g k :=
        fun k hk => (ih k hk).2
      refine ⟨fun h => absurd h (by omega), ?_⟩
      rw [fwdD_eq, if_pos hgu, hG]
      cases G with
      | add a b =>
        have hval : polyI.val (substC C g).gates u =
            polyI.opd (polyI.pre (substC C g).gates u) (substO g a) +
              polyI.opd (polyI.pre (substC C g).gates u) (substO g b) := by
          rw [val_eq_of_get polyI _ hS]
          rfl
        have hA := subst_opd_fwd C g u hgu hkey a
        have hB := subst_opd_fwd C g u hgu hkey b
        rw [hval]
        simp only [map_add, hA.1, hB.1]
      | mul a b =>
        have hval : polyI.val (substC C g).gates u =
            polyI.opd (polyI.pre (substC C g).gates u) (substO g a) *
              polyI.opd (polyI.pre (substC C g).gates u) (substO g b) := by
          rw [val_eq_of_get polyI _ hS]
          rfl
        have hA := subst_opd_fwd C g u hgu hkey a
        have hB := subst_opd_fwd C g u hgu hkey b
        rw [hval, Derivation.leibniz]
        simp only [map_add, map_mul, smul_eq_mul, hA.1, hB.1, hA.2, hB.2]
        ring
    · have hS : (substC C g).gates[u]? = some (gmapO liftO G) := by
        rw [hG', if_neg hgu]
      have hD : ∀ k < u, MvPolynomial.pderiv none (polyI.val (substC C g).gates k) = 0 :=
        fun k hk => (ih k hk).1 (by omega)
      have hz : MvPolynomial.pderiv none (polyI.val (substC C g).gates u) = 0 := by
        rw [val_eq_of_get polyI _ hS]
        cases G with
        | add a b =>
          show MvPolynomial.pderiv none (polyI.opd (polyI.pre (substC C g).gates u) (liftO a) +
            polyI.opd (polyI.pre (substC C g).gates u) (liftO b)) = 0
          rw [map_add, subst_opd_lift_pderiv C g u hD a, subst_opd_lift_pderiv C g u hD b, add_zero]
        | mul a b =>
          show MvPolynomial.pderiv none (polyI.opd (polyI.pre (substC C g).gates u) (liftO a) *
            polyI.opd (polyI.pre (substC C g).gates u) (liftO b)) = 0
          rw [Derivation.leibniz, subst_opd_lift_pderiv C g u hD a, subst_opd_lift_pderiv C g u hD b,
            smul_zero, smul_zero, add_zero]
      refine ⟨fun _ => hz, ?_⟩
      rw [hz, map_zero, fwdD_eq, if_neg hgu]

theorem stab_fwd_val (C : Circuit ι) (g u : ℕ) :
    MvPolynomial.aeval (backSub C g) (MvPolynomial.pderiv none (polyI.val (substC C g).gates u)) = fwdD C g u := by
  exact (stab_fwd_main C g u).2

theorem stab_ctxDeriv_eq_outD (C : Circuit ι) (g : ℕ) : ctxDeriv C g = outD C g := by
  have hsz : (substC C g).size = C.size := substC_length C g
  have hout : (substC C g).out = if g < C.size then substO g C.out else liftO C.out := rfl
  unfold ctxDeriv toPoly
  rw [Interp.run_eq_opd, hsz, hout]
  unfold outD
  by_cases hgs : g < C.size
  · rw [if_pos hgs, if_pos hgs]
    exact (subst_opd_fwd C g C.size hgs (fun k _ => stab_fwd_val C g k) C.out).1
  · rw [if_neg hgs, if_neg hgs,
      subst_opd_lift_pderiv C g C.size (fun k hk => (stab_fwd_main C g k).1 (by omega)) C.out, map_zero]

end GwExponent.Algebra
