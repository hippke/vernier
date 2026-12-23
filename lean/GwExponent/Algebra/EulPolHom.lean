-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulDefs

/-!
# Polarised components of a homogeneous polynomial live on row sets of its degree (package `EulPolHom`)

Source: CONJS.md sect. 1 ("for a homogeneous gate the polarised component on any row set of size deg g is `Pol(g)`;
on other row sets it is 0").

Statement. `eul_polMap_card_ne`: `f` homogeneous of degree `k`, `I.card ≠ k` ⇒ `polMap j f I w = 0`.

Proof plan. As `hkill` in `StabHomog.stab_polMap_univ_hc`: `aeval (polSub j) f` is homogeneous of degree `k`
(`MvPolynomial.IsHomogeneous.aeval` style: each `polSub j i` is homogeneous of degree 1 — copy the private lemmas
`polSub_isHomogeneous`, `aeval_polSub_hc_isHomogeneous` of StabHomog, using `hf : f = hc k f`
(`MvPolynomial.IsHomogeneous.homogeneousComponent... ` / `homogeneousComponent_of_mem`)); the monomial
`sqMono (I.image (fun c => (w c, c)))` has degree `I.card` (`degree_sqMono_rows` analogue: `Finsupp.degree` of a sum of
singles over an injective image, `Finset.card_image_of_injective`); `IsHomogeneous.coeff_eq_zero`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The substitution variable `polSub j i = ∑_k x_{(i,k)}` is homogeneous of degree `1`. -/
private lemma eulPol_polSub_isHomogeneous (j : ℕ) (i : ι) : (polSub j i).IsHomogeneous 1 := by
  unfold polSub
  exact MvPolynomial.IsHomogeneous.sum _ _ _ (fun k _ => MvPolynomial.isHomogeneous_X (R := ℝ) _)

/-- The substitution `polSub j` maps a homogeneous polynomial of degree `k` to a homogeneous one of degree `k`. -/
private lemma eulPol_aeval_polSub_isHomogeneous (j k : ℕ) {f : MvPolynomial ι ℝ} (hf : f.IsHomogeneous k) :
    (MvPolynomial.aeval (polSub j) f).IsHomogeneous k := by
  have h := hf.aeval (polSub j) (fun i => eulPol_polSub_isHomogeneous j i)
  simpa only [one_mul] using h

/-- For `I : Finset (Fin j)`, the squarefree monomial on the rows `I.image (k ↦ (w k, k))` has degree `I.card`. -/
private lemma eulPol_degree_sqMono_rows {j : ℕ} (I : Finset (Fin j)) (w : Fin j → ι) :
    (sqMono (I.image (fun k : Fin j => (w k, k)))).degree = I.card := by
  have hinj : Function.Injective (fun k : Fin j => (w k, k)) := fun a b h => (Prod.ext_iff.mp h).2
  unfold sqMono
  rw [map_sum]
  simp [Finsupp.degree_single, Finset.card_image_of_injective _ hinj]

/-- Polarised components of a homogeneous polynomial of degree `k` vanish on row sets of size `≠ k`. -/
theorem eul_polMap_card_ne {j k : ℕ} {f : MvPolynomial ι ℝ} (hf : f.IsHomogeneous k) {I : Finset (Fin j)}
    (hI : I.card ≠ k) (w : Fin j → ι) : polMap j f I w = 0 := by
  unfold polMap
  apply (eulPol_aeval_polSub_isHomogeneous j k hf).coeff_eq_zero
  rw [eulPol_degree_sqMono_rows]
  exact hI

end GwExponent.Algebra
