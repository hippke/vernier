-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBAppend
import GwExponent.Algebra.CircBChain
import GwExponent.Algebra.CircBRowHom
import GwExponent.Algebra.CircBGradHom
import GwExponent.Algebra.CircConvHom

/-!
# Polarisation identity (package `CircBPolarId`)

For `D ≥ 1`, any circuit `C` (no multilinearity) and any `y : ι → ℝ`, the colourful coefficient tensor of the copy
circuit (rows = copies) evaluated on the diagonal is `D!` times the degree-`D` formal component:
`tEval (colCoef (polar D C) Prod.snd) (y ∘ Prod.fst) = D! · p_D(y)`, `p = toPoly C`.
This is CANCEL Thm B, first bullet: "the output's one-variable-per-copy part is `D! P_D(X^(1), …, X^(D))`",
evaluated at `X^(c) = y` for all `c`.
Source: CANCEL.md sect. 3, Thm B, and the first line of its proof.

Proof plan.
1. Fix `z₀ : ι × Fin D` (from `hne`, `D ≥ 1`) and `ε = (fun z => if z = z₀ then 1 else 0)`, `∑ ε = 1`
   (`Finset.sum_ite_eq'`).
2. `colCoef (polar D C) snd = (compI snd).run (polar D C) univ` (`colCoef`, `compI_run_eq` of CircConvHom)
   `= (subI D (compI snd)).run C univ` (`run_polar`, CircBAppend).
3. Invariant `Inv P := ∀ I, RowsDep I (P I)`: holds for `0`, constants and every `compMap` (`rowsDep_compMap`,
   CircRows), for the inputs of `subI D (compI snd)` (`circB_chain_sum`, CircBChain: a finite sum of `compMap`s;
   `RowsDep` is closed under sums, prove inline), and is preserved by `+` and `rconv` (`rowsDep_mul`,
   `rowsDep_mono` with `I₁ ⊆ I`, `I \ I₁ ⊆ I`).
   Subtype trick: let `Isub : Interp ι {P // Inv P}` with the operations of `subI D (compI snd)`. Then
   `Interp.run_map Isub (subI D (compI snd)) Subtype.val` (all five conditions `rfl`) and
   `Interp.run_map Isub (gradI D y) (fun P I => rowEval y ε P.1 I)` (conditions: `rowEval_add`, `rowEval_rconv`
   (uses `Inv`), `rowEval_var` with `circB_chain_sum`, `rowEval_const`, `rowEval_zero`; CircBRowHom) give
   `rowEval y ε ((subI D (compI snd)).run C) I = (gradI D y).run C I` for all `I`.
4. `gradI_run` (CircBGradHom): `(gradI D y).run C univ = D! · p_D(y)` (`Finset.card_univ`, `Fintype.card_fin`).
5. At `I = univ` every row is inside, so `rowWt y ε univ c z = y z.1` and `rowEval y ε P univ = tEval (P univ) (y ∘ fst)`
   (unfold `rowEval`, `tEval`, `rowWt`; `Finset.mem_univ`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A finite sum of row-`I`-dependent functions is row-`I`-dependent. -/
private theorem rowsDep_sum' {D : ℕ} {κ : Type*} (I : Finset (Fin D)) (s : Finset κ)
    (f : κ → (Fin D → ι × Fin D) → ℝ) (h : ∀ k ∈ s, RowsDep I (f k)) :
    RowsDep I (fun w => ∑ k ∈ s, f k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w w' _; simp
  | insert a s ha ih =>
    intro w w' hw
    have h1 : f a w = f a w' := h a (Finset.mem_insert_self a s) w w' hw
    have h2 : ∑ k ∈ s, f k w = ∑ k ∈ s, f k w' :=
      ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) w w' hw
    show ∑ k ∈ insert a s, f k w = ∑ k ∈ insert a s, f k w'
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]

/-- The invariant subtype interpretation: values are row-`I`-dependent for every row set `I`. The operations are
those of `subI D (compI Prod.snd)`; `rowsDep_sum'`, `rowsDep_mono`, `rowsDep_mul`, `rowsDep_compMap` and `circB_chain_sum`
give the invariant. -/
private noncomputable def invI {D : ℕ} (hD : 1 ≤ D) :
    Interp ι {P : Finset (Fin D) → (Fin D → ι × Fin D) → ℝ // ∀ I, RowsDep I (P I)} where
  add a b := ⟨fun I w => a.1 I w + b.1 I w, fun I w w' hw => by
    show a.1 I w + b.1 I w = a.1 I w' + b.1 I w'
    rw [a.2 I w w' hw, b.2 I w w' hw]⟩
  mul a b := ⟨rconv a.1 b.1, fun I =>
    rowsDep_sum' I I.powerset (fun I1 w => a.1 I1 w * b.1 (I \ I1) w) (fun I1 hI1 =>
      rowsDep_mul (rowsDep_mono (mem_powerset.1 hI1) (a.2 I1))
        (rowsDep_mono sdiff_subset (b.2 (I \ I1))))⟩
  var l := ⟨(subI D (compI (Prod.snd : ι × Fin D → Fin D))).var l, fun I => by
    rw [circB_chain_sum hD Prod.snd l]
    exact rowsDep_sum' I univ (fun c w => (compI (Prod.snd : ι × Fin D → Fin D)).var (l, c) I w)
      (fun c _ => rowsDep_compMap Prod.snd (sqI.var (l, c)) I)⟩
  const c := ⟨(subI D (compI (Prod.snd : ι × Fin D → Fin D))).const c, fun I =>
    rowsDep_compMap Prod.snd (sqI.const c) I⟩
  zero := ⟨(subI D (compI (Prod.snd : ι × Fin D → Fin D))).zero, fun _ w w' _ => rfl⟩

theorem polar_colEval {D : ℕ} (hD : 1 ≤ D) (hne : Nonempty ι) (C : Circuit ι) (y : ι → ℝ) :
    tEval (colCoef (polar D C) (Prod.snd : ι × Fin D → Fin D)) (fun z => y z.1) =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ι × Fin D → ℝ, ∑ z, ε z = 1 :=
    ⟨fun z => if z = (hne.some, (⟨0, hD⟩ : Fin D)) then 1 else 0, by simp⟩
  -- subI-run equals the invariant run
  have h1 : (subI D (compI (Prod.snd : ι × Fin D → Fin D))).run C = ((invI hD).run C).1 :=
    Interp.run_map (invI hD) _ Subtype.val (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl C
  -- gradI-run equals the row evaluation of the invariant run
  have h2 : (gradI D y).run C = fun I => rowEval y ε ((invI hD).run C).1 I :=
    Interp.run_map (invI hD) (gradI D y) (fun P I => rowEval y ε P.1 I)
      (fun a b => funext fun I => rowEval_add y ε a.1 b.1 I)
      (fun a b => funext fun I => rowEval_rconv y ε hε a.1 b.1 a.2 b.2 I)
      (fun l => funext fun I => by
        show rowEval y ε ((subI D (compI (Prod.snd : ι × Fin D → Fin D))).var l) I = _
        rw [circB_chain_sum hD Prod.snd l]
        exact rowEval_var y ε hε l I)
      (fun k => funext fun I => rowEval_const y ε hε k I)
      (funext fun I => rowEval_zero y ε I) C
  have h3 : gradHom D y (toPoly C) univ = rowEval y ε ((invI hD).run C).1 univ := by
    rw [← gradI_run D y C]
    exact congrFun h2 univ
  have h4 : ((invI hD).run C).1 univ = colCoef (polar D C) (Prod.snd : ι × Fin D → Fin D) := by
    rw [← h1, ← run_polar hD (compI (Prod.snd : ι × Fin D → Fin D)) C, compI_run_eq]
    rfl
  have h5 : rowEval y ε ((invI hD).run C).1 univ =
      tEval (colCoef (polar D C) (Prod.snd : ι × Fin D → Fin D)) (fun z => y z.1) := by
    unfold rowEval tEval
    rw [h4]
    simp [rowWt]
  have h6 : gradHom D y (toPoly C) univ =
      (D.factorial : ℝ) * MvPolynomial.eval y (MvPolynomial.homogeneousComponent D (toPoly C)) := by
    unfold gradHom
    rw [Finset.card_univ, Fintype.card_fin]
  rw [← h5, ← h6, h3]

end GwExponent.Algebra
