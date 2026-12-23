-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabDefs
import GwExponent.Algebra.CircInterp
import GwExponent.Algebra.SpinePolHom
import GwExponent.Algebra.SpineChainSupp

/-!
# Gate polynomials, operands and the context recursion (package `StabInterp`)

Source: STABLE.md sect. 1 (circuit model as in MLS sect. 1; contexts by the chain rule). Bookkeeping lemmas.

Statements: operand readings (`stab_opdP_gate`, `_var`, `_const`), gate rules (`stab_gpoly_add`, `stab_gpoly_mul`, `stab_gpoly_of_le`),
`stab_toPoly_eq` (output = output operand read after all gates), the unfolding equation `stab_ctx_eq` of the well-founded
definition `ctx`, `stab_ctx_of_le` (`Q_k = 0` for `k ≥ size`), and `stab_spI_opd_fst` (component part of the spine semantics of an
operand = `compO`).

Proof plan. `opdP` and `gpoly` unfold to `polyI.opd`/`polyI.val`: `Interp.opd_pre_gate` (CircInterp), `Interp.val_eq_step`,
`Interp.val_of_le`, `Interp.run_eq_opd`. `stab_ctx_eq`: `rw [ctx]` (equation lemma of the WF definition), then
`Finset.sum_attach` (`∑ t ∈ s.attach, f t.1 = ∑ t ∈ s, f t`). `stab_ctx_of_le`: `Ioo k size = ∅` (`Finset.Ioo_eq_empty`) and the
`if` is false. `stab_spI_opd_fst`: cases on `o`; `spI_val_fst` (SpineChainSupp), `polI_val_eq` (SpinePolHom), `polMap_X`, `polMap_C`,
`opd_pre_gate`; invalid references read `zero` on both sides (`polMap_zero`-type: `polMap j 0 = 0` by `map_zero`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem stab_opdP_gate (C : Circuit ι) (t k : ℕ) :
    opdP C t (.gate k) = if k < t then gpoly C k else 0 := by
  unfold opdP gpoly
  exact Interp.opd_pre_gate polyI C.gates t k

theorem stab_opdP_var (C : Circuit ι) (t : ℕ) (i : ι) : opdP C t (.var i) = MvPolynomial.X i := by
  rfl

theorem stab_opdP_const (C : Circuit ι) (t : ℕ) (c : ℝ) : opdP C t (.const c) = MvPolynomial.C c := by
  rfl

theorem stab_gpoly_add (C : Circuit ι) {t : ℕ} {a b : Opd ι} (h : C.gates[t]? = some (.add a b)) :
    gpoly C t = opdP C t a + opdP C t b := by
  have hlt : t < C.gates.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)
  have hg : C.gates[t] = .add a b := by
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  unfold gpoly opdP
  rw [Interp.val_eq_step polyI C.gates hlt, hg]
  rfl

theorem stab_gpoly_mul (C : Circuit ι) {t : ℕ} {a b : Opd ι} (h : C.gates[t]? = some (.mul a b)) :
    gpoly C t = opdP C t a * opdP C t b := by
  have hlt : t < C.gates.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    exact absurd h (by simp)
  have hg : C.gates[t] = .mul a b := by
    rw [List.getElem?_eq_getElem hlt] at h
    exact Option.some.inj h
  unfold gpoly opdP
  rw [Interp.val_eq_step polyI C.gates hlt, hg]
  rfl

theorem stab_gpoly_of_le (C : Circuit ι) {t : ℕ} (ht : C.size ≤ t) : gpoly C t = 0 := by
  unfold gpoly
  exact Interp.val_of_le polyI C.gates ht

theorem stab_toPoly_eq (C : Circuit ι) : toPoly C = opdP C C.size C.out := by
  unfold toPoly opdP
  exact Interp.run_eq_opd polyI C

theorem stab_ctx_eq (C : Circuit ι) (k : ℕ) :
    ctx C k = (if k < C.size then ((isRef k C.out : ℕ) : MvPolynomial ι ℝ) else 0) +
      ∑ t ∈ Ioo k C.size, loc C t k * ctx C t := by
  rw [ctx, Finset.sum_attach (Ioo k C.size) (fun t => loc C t k * ctx C t)]

theorem stab_ctx_of_le (C : Circuit ι) {k : ℕ} (hk : C.size ≤ k) : ctx C k = 0 := by
  have h : Ioo k C.size = ∅ := Finset.Ioo_eq_empty (by omega)
  rw [ctx, if_neg (by omega), h]
  simp

theorem stab_spI_opd_fst (C : Circuit ι) {j : ℕ} (t : ℕ) (o : Opd ι) (I : Finset (Fin j)) :
    ((spI j).opd ((spI j).pre C.gates t) o).1 I = compO C j t o I := by
  cases o with
  | var i =>
    show polVar i I = polMap j (opdP C t (.var i)) I
    rw [stab_opdP_var, polMap_X]
  | const c =>
    show polConst c I = polMap j (opdP C t (.const c)) I
    rw [stab_opdP_const, polMap_C]
  | gate k =>
    rw [compO, Interp.opd_pre_gate]
    split_ifs with h
    · rw [stab_opdP_gate, if_pos h]
      rw [spI_val_fst, polI_val_eq]
      rfl
    · rw [stab_opdP_gate, if_neg h]
      funext w
      show (0 : ℝ) = polMap j 0 I w
      simp [polMap]

end GwExponent.Algebra
