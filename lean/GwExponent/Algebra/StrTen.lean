-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrML
import GwExponent.Algebra.SpinePolML
import GwExponent.Algebra.SpinePolHom

/-!
# Gate tensors of a structured circuit (package `StrTen`)

`gateTen C k g w = [w injective] · [x^{image w}] p_g`. Hence every element of the node space `V_k = span_g gateTen C k g`
is symmetric under row permutations and vanishes on non-injective words (SPLIT Lemma 2.0's hypotheses).

Proof plan. `gateTen_eq`: `unfold gateTen`; `polI_val_eq` (SpinePolHom) gives `polMap k (polyI.val C.gates g) univ w`;
`polMap_univ_of_ML (gate_ML hS g)` (SpinePolML); `sqVal_eq_coeff`. `inSpan_perm`: from `InSpanG` write `x = ∑ c_g gateTen g`;
`gateTen_eq` at `w ∘ σ`: `Function.Injective (w ∘ σ) ↔ Function.Injective w` (`σ` bijective) and
`univ.image (w ∘ σ) = univ.image w` (`Finset.image_comp`, `Finset.image_univ_equiv`). `inSpan_inj`: every term is `0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gate tensor on `k` rows is the squarefree coefficient of the gate polynomial on the image of the word, if the
word is injective, and `0` otherwise. -/
theorem gateTen_eq {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) (k : ℕ) (g : Fin C.size)
    (w : Fin k → ι) : gateTen C k g w = if Function.Injective w then sqVal C g (univ.image w) else 0 := by
  unfold gateTen
  rw [polI_val_eq, polMap_univ_of_ML (gate_ML hS g), sqVal_eq_coeff]

/-- Gate tensors are invariant under permuting the rows of the word: injectivity and the letter set of the word are
both unchanged by `σ`. -/
private theorem gateTen_perm {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) (k : ℕ)
    (g : Fin C.size) (σ : Equiv.Perm (Fin k)) (w : Fin k → ι) :
    gateTen C k g (w ∘ σ) = gateTen C k g w := by
  simp only [gateTen_eq hS, Equiv.injective_comp, Finset.image_comp, Finset.image_univ_equiv]

theorem inSpan_perm {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {k : ℕ}
    {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) (σ : Equiv.Perm (Fin k)) (w : Fin k → ι) :
    x (w ∘ σ) = x w := by
  obtain ⟨c, hc⟩ := hx
  rw [hc, hc]
  exact Finset.sum_congr rfl fun g _ => by rw [gateTen_perm hS k g σ w]

theorem inSpan_inj {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {k : ℕ}
    {x : (Fin k → ι) → ℝ} (hx : InSpanG (gateTen C k) x) (w : Fin k → ι) (hw : ¬ Function.Injective w) :
    x w = 0 := by
  obtain ⟨c, hc⟩ := hx
  rw [hc]
  exact Finset.sum_eq_zero fun g _ => by simp [gateTen_eq hS k g w, hw]

end GwExponent.Algebra
