-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TorusDefs
import GwExponent.Algebra.CircBAppend

/-!
# The rescaled circuit `C1(λ(δ) x)` (package `TorusScaleRun`)

Source: DEBORDER.md Lemma 1.2 ("`C(δ) := C1` with input `x_i` replaced by `δ^{ω_i} x_i` (one scaling gate per letter)").
Construction `scaleCirc` in `TorusDefs`: `|ι|` prefix gates `mul (const δ^{ω_i}) (var i)`, then `C1` with
`var i ↦ gate (equivFin i)` and `gate k ↦ gate (|ι| + k)`.

Statements.
* `torus_val_scPre`: prefix gate `k < |ι|` has value `I.mul (I.const δ^{ω_i}) (I.var i)`, `i = equivFin.symm k`.
* `torus_run_scale`: `I.run (scaleCirc C1 ω δ) = (scVarI I ω δ).run C1` for every interpretation `I`.
* `torus_size_scale`: `size (scaleCirc C1 ω δ) = |ι| + size C1`.

Proof plan. Copy of `CircBAppend` with `prefixG`/`sumIdx` replaced by `scPre`/`equivFin`:
1. `torus_val_scPre`: `Interp.val_eq_step` (index `< (scPre ω δ).length = |ι|`: `List.length_map`,
   `List.length_finRange`), `List.getElem_map`, `List.getElem_finRange`, `Interp.step`, `Interp.opd`.
2. helper `opd_scO`: `I.opd (I.pre (scPre ω δ) |ι| ++ ws) (scO o) = (scVarI I ω δ).opd ws o`; `cases o`;
   `var i`: `List.getD_append` (index `equivFin i < |ι|`), `Interp.pre_getD_of_lt`, step 1, `Equiv.symm_apply_apply`;
   `const`: `rfl`; `gate k`: `List.getD_append_right`, `Interp.pre_length`, `Nat.add_sub_cancel_left`.
3. `pre_scale` (helper): `I.pre (scPre ω δ ++ gs.map scG) (|ι| + t) = I.pre (scPre ω δ) |ι| ++ (scVarI I ω δ).pre gs t`,
   induction on `t` exactly as `pre_polar` (`pre_append_left` for the base).
4. `run_scale`: as `run_polar`. `size`: `List.length_append`, `List.length_map`, `List.length_finRange`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The prefix list `scPre ω δ` has length `|ι|`. -/
theorem torus_scPre_length (ω : ι → ℕ) (δ : ℝ) : (scPre ω δ).length = Fintype.card ι := by
  simp [scPre]

theorem torus_val_scPre {V : Type*} (I : Interp ι V) (ω : ι → ℕ) (δ : ℝ) {k : ℕ}
    (hk : k < Fintype.card ι) :
    I.val (scPre ω δ) k = I.mul (I.const (δ ^ ω ((Fintype.equivFin ι).symm ⟨k, hk⟩)))
      (I.var ((Fintype.equivFin ι).symm ⟨k, hk⟩)) := by
  have hlen : k < (scPre ω δ).length := by
    rw [torus_scPre_length]
    exact hk
  have hget : (scPre ω δ)[k] = .mul (.const (δ ^ ω ((Fintype.equivFin ι).symm ⟨k, hk⟩)))
      (.var ((Fintype.equivFin ι).symm ⟨k, hk⟩)) := by
    simp [scPre]
  rw [Interp.val_eq_step I _ hlen]
  rw [hget]
  rfl

/-- The operand of `scaleCirc` for an input is the prefix scaling gate read after the prefix:
`scO` reads the prefix values and `scVarI` supplies the scaled inputs. -/
theorem torus_opd_scO {V : Type*} (I : Interp ι V) (ω : ι → ℕ) (δ : ℝ) (ws : List V) (o : Opd ι) :
    I.opd (I.pre (scPre ω δ) (Fintype.card ι) ++ ws) (scO o) = (scVarI I ω δ).opd ws o := by
  cases o with
  | var i =>
    have hlt : (Fintype.equivFin ι i : ℕ) < (I.pre (scPre ω δ) (Fintype.card ι)).length := by
      rw [Interp.pre_length]
      exact (Fintype.equivFin ι i).isLt
    have hlt' : (Fintype.equivFin ι i : ℕ) < Fintype.card ι := (Fintype.equivFin ι i).isLt
    have hsymm : (Fintype.equivFin ι).symm ⟨(Fintype.equivFin ι i : ℕ), hlt'⟩ = i := by
      simp
    show (I.pre (scPre ω δ) (Fintype.card ι) ++ ws).getD (Fintype.equivFin ι i) I.zero =
      I.mul (I.const (δ ^ ω i)) (I.var i)
    rw [List.getD_append _ _ _ _ hlt]
    rw [Interp.pre_getD_of_lt I (scPre ω δ) hlt', torus_val_scPre I ω δ hlt', hsymm]
  | const c => rfl
  | gate k =>
    show (I.pre (scPre ω δ) (Fintype.card ι) ++ ws).getD (Fintype.card ι + k) I.zero = ws.getD k I.zero
    rw [List.getD_append_right _ _ _ _ (by rw [Interp.pre_length]; omega), Interp.pre_length,
      Nat.add_sub_cancel_left]

/-- The rescaled circuit's gate list: the prefix followed by the shifted gates, read in `I`, equals the prefix
values followed by the gates of `C1` read in `scVarI I ω δ`. Induction on the number of gates, as `pre_polar`. -/
theorem torus_pre_scale {V : Type*} (I : Interp ι V) (ω : ι → ℕ) (δ : ℝ) (gs : List (Gate ι)) (t : ℕ) :
    I.pre (scPre ω δ ++ gs.map scG) (Fintype.card ι + t) =
      I.pre (scPre ω δ) (Fintype.card ι) ++ (scVarI I ω δ).pre gs t := by
  induction t with
  | zero =>
    rw [Nat.add_zero, pre_append_left I _ _ (le_of_eq (torus_scPre_length ω δ).symm)]
    simp [Interp.pre]
  | succ t ih =>
    rw [← Nat.add_assoc, Interp.pre, Interp.pre, ih, List.append_assoc]
    congr 1
    have hget : (scPre ω δ ++ gs.map scG)[Fintype.card ι + t]? = (gs.map scG)[t]? := by
      rw [List.getElem?_append_right (by rw [torus_scPre_length]; omega), torus_scPre_length,
        Nat.add_sub_cancel_left]
    rw [hget, List.getElem?_map]
    cases hg : gs[t]? with
    | none => rfl
    | some g =>
      cases g with
      | add a b =>
        simp only [Option.map_some, Interp.step, scG]
        rw [torus_opd_scO I ω δ _ a, torus_opd_scO I ω δ _ b]
        rfl
      | mul a b =>
        simp only [Option.map_some, Interp.step, scG]
        rw [torus_opd_scO I ω δ _ a, torus_opd_scO I ω δ _ b]
        rfl

/-- The rescaled circuit computes `C1` on the scaled inputs `scVarI I ω δ`. -/
theorem torus_run_scale {V : Type*} (I : Interp ι V) (C1 : Circuit ι) (ω : ι → ℕ) (δ : ℝ) :
    I.run (scaleCirc C1 ω δ) = (scVarI I ω δ).run C1 := by
  have hlen : (scPre ω δ ++ C1.gates.map scG).length = Fintype.card ι + C1.gates.length := by
    simp [scPre]
  show I.opd (I.pre (scPre ω δ ++ C1.gates.map scG) (scPre ω δ ++ C1.gates.map scG).length) (scO C1.out) =
    (scVarI I ω δ).opd ((scVarI I ω δ).pre C1.gates C1.gates.length) C1.out
  rw [hlen, torus_pre_scale I ω δ C1.gates C1.gates.length, torus_opd_scO I ω δ _ C1.out]

theorem torus_size_scale (C1 : Circuit ι) (ω : ι → ℕ) (δ : ℝ) :
    (scaleCirc C1 ω δ).size = Fintype.card ι + C1.size := by
  simp [Circuit.size, scaleCirc, scPre]

end GwExponent.Algebra
