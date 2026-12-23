-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpineWords
import GwExponent.Algebra.CircSpan

/-!
# From span on an initial segment to a prefix-word train step (package `SpineBridge`)

If `F ∈ span{U_h : h < s} ⊗ (rows ≥ a)` (Circ's `InSpan` on the initial segment `iseg j a`) and every `U_h` depends
only on the rows `< a`, then on prefix words (`extW`):
`F(ext(u ++ v)) = ∑_{h < s} U_h(ext u) · R_h(v)` for words `u` of length `a`, `v` of length `b`, `a + b ≤ j`.
This turns MLS Lemma 3.1 (c) (for the initial-segment chain of a shape) into the nesting hypothesis of
`train_level`.

Proof plan. From `InSpan` take `Q` (each `Q_h` depends on the rows outside `iseg j a`). Put
`R_h v := Q_h (extW i0 (Fin.append (fun _ => i0) v))`. For fixed `u v`: `extW i0 (Fin.append u v)` agrees with
`extW i0 u` on the rows `< a` and with `extW i0 (Fin.append (fun _ => i0) v)` on the rows `≥ a` (unfold `extW`,
`Fin.append_left`, `Fin.append_right`, `Fin.addCases`; case split on `c < a`, `c < a + b`). Apply the `RowsDep`
facts; convert `∑_{h ∈ range s}` to `∑_{h : Fin s}` (`Fin.sum_univ_eq_sum_range`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- On the rows `< a`, the extension of `Fin.append u v` is the extension of `u`. -/
private theorem extW_append_left {j a b : ℕ} (i0 : ι) (u : Fin a → ι) (v : Fin b → ι) (c : Fin j)
    (hc : c.val < a) : extW i0 (Fin.append u v) c = extW i0 u c := by
  unfold extW
  rw [dif_pos (by omega), dif_pos hc]
  exact Fin.append_left u v ⟨c.val, hc⟩

omit [Fintype ι] [DecidableEq ι] in
/-- On the rows `≥ a`, the extension of `Fin.append u v` agrees with the one whose left block is constant `i0`. -/
private theorem extW_append_right {j a b : ℕ} (i0 : ι) (u : Fin a → ι) (v : Fin b → ι) (c : Fin j)
    (hc : ¬ c.val < a) : extW i0 (Fin.append u v) c = extW i0 (Fin.append (fun _ : Fin a => i0) v) c := by
  unfold extW
  by_cases h2 : c.val < a + b
  · rw [dif_pos h2, dif_pos h2]
    have hk : (⟨c.val, h2⟩ : Fin (a + b)) = Fin.natAdd a ⟨c.val - a, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hk, Fin.append_right, Fin.append_right]
  · rw [dif_neg h2, dif_neg h2]

/-- From span on an initial segment to a prefix-word train step: the coefficients are the cofactors `Q h`
evaluated at the extension of `Fin.append (const i0) v`. -/
theorem prefix_rep {j a b s : ℕ} (hab : a + b ≤ j) (i0 : ι) (U : ℕ → (Fin j → ι) → ℝ) (F : (Fin j → ι) → ℝ)
    (hU : ∀ h, RowsDep (iseg j a) (U h)) (hspan : InSpan (fun h _ => U h) s (iseg j a) F) :
    ∃ R : Fin s → (Fin b → ι) → ℝ, ∀ (u : Fin a → ι) (v : Fin b → ι),
      F (extW i0 (Fin.append u v)) = ∑ h : Fin s, U h (extW i0 u) * R h v := by
  obtain ⟨Q, hQ, hF⟩ := hspan
  refine ⟨fun h v => Q h (extW i0 (Fin.append (fun _ : Fin a => i0) v)), ?_⟩
  intro u v
  have hmem : ∀ c : Fin j, c ∈ iseg j a ↔ c.val < a := fun c => by
    simp [iseg]
  have h1 : ∀ h ∈ range s, U h (extW i0 (Fin.append u v)) * Q h (extW i0 (Fin.append u v)) =
      U h (extW i0 u) * Q h (extW i0 (Fin.append (fun _ : Fin a => i0) v)) := by
    intro h _
    have hUh : U h (extW i0 (Fin.append u v)) = U h (extW i0 u) :=
      hU h _ _ (fun c hc => extW_append_left i0 u v c ((hmem c).1 hc))
    have hQh : Q h (extW i0 (Fin.append u v)) = Q h (extW i0 (Fin.append (fun _ : Fin a => i0) v)) :=
      hQ h _ _ (fun c hc => extW_append_right i0 u v c (fun h' => Finset.mem_compl.1 hc ((hmem c).2 h')))
    rw [hUh, hQh]
  rw [hF, Finset.sum_congr rfl h1,
    ← Fin.sum_univ_eq_sum_range (fun h => U h (extW i0 u) * Q h (extW i0 (Fin.append (fun _ : Fin a => i0) v))) s]

end GwExponent.Algebra
