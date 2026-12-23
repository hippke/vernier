-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XpBasis

/-!
# Part Xp: segment-power tests are power tests (package `XpSegPT`)

Source: `CROSSCORR.md` sect. 3 Application 2 ("segment powers ‖P_(V_q) X‖² are functions of the 1-dim powers in any
orthonormal basis of V_q").

Index type `K := Σ q : Fin Q, Fin (finrank (V q))`, directions `u ⟨q, i⟩ := b^q i` with `b^q` from
`xp_exists_balanced_basis (V q) s` (any `s`; here also used with the signal `s` in `XpSegTIL`).

* `xp_sigma_orthonormal`: the concatenated family is orthonormal.
  Plan: `orthonormal_iff_ite`; same `q`: orthonormality of `b^q`; different `q`: `b^q i ∈ V q`, `b^q' j ∈ V q'`
  and `(V q).IsOrtho (V q')` give `⟪·,·⟫ = 0` (`Submodule.IsOrtho` unfolds to `V q ≤ (V q')ᗮ`;
  `Submodule.mem_orthogonal'`/`Submodule.inner_right_of_mem_orthogonal`). `Sigma.ext_iff`, `Fin` heq cases:
  `Sigma.mk.inj_iff`.
* `xp_segPow_eq`: `xpSegPow V x = xpSegSum Sigma.fst (xpCoords u x)`.
  Plan: `funext q`; the filter `{k | k.1 = q}` of the sigma type is the image of `Fin (finrank (V q))` under
  `Sigma.mk q` (`Finset.sum_sigma`/`Fintype.sum_sigma` with an `if`: `Finset.sum_filter`, `Finset.sum_ite_eq`);
  then the Parseval clause of `xp_exists_balanced_basis`.
* `xp_segTest_powerTest`: every `XpSegTest` is an `XpPowerTest` with the same pass event, each direction inside one
  segment subspace and exactly `finrank (V q)` directions in segment `q`.
  Plan: `XpPowerTest.ofSegments u (xp_sigma_orthonormal …) Sigma.fst T.B T.meas`; `passSet` equality by
  `Set.ext` and `xp_segPow_eq`; `seg := Sigma.fst`; card: `Finset.card_filter`/`Fintype.card_sigma`-fiber
  (`Finset.card_eq_of_equiv` with `{k // k.1 = q} ≃ Fin (finrank (V q))`).
-/

namespace GwExponent.Algebra

open GwExponent

/-- The concatenation of balanced bases of the segment subspaces (balanced for the vector `s`). -/
noncomputable def xpSigmaBasis {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (s : Sp d) :
    (Σ q : Fin Q, Fin (Module.finrank ℝ (V q))) → Sp d :=
  fun k => Classical.choose (xp_exists_balanced_basis (V k.1) s) k.2

/-- The specification of the chosen balanced basis of the `q`-th segment subspace. -/
private lemma xpSigmaBasis_spec {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (s : Sp d) (q : Fin Q) :
    Orthonormal ℝ (fun i => xpSigmaBasis V s ⟨q, i⟩) ∧ (∀ i, xpSigmaBasis V s ⟨q, i⟩ ∈ V q) ∧
      (∀ x, ‖(V q).starProjection x‖ ^ 2 = ∑ i, inner ℝ (xpSigmaBasis V s ⟨q, i⟩) x ^ 2) ∧
      ∀ i, inner ℝ (xpSigmaBasis V s ⟨q, i⟩) s ^ 2 =
        ‖(V q).starProjection s‖ ^ 2 / Module.finrank ℝ (V q) :=
  Classical.choose_spec (xp_exists_balanced_basis (V q) s)

theorem xp_sigmaBasis_mem {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (s : Sp d)
    (k : Σ q : Fin Q, Fin (Module.finrank ℝ (V q))) : xpSigmaBasis V s k ∈ V k.1 := by
  exact (xpSigmaBasis_spec V s k.1).2.1 k.2

theorem xp_sigma_orthonormal {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (s : Sp d) :
    Orthonormal ℝ (xpSigmaBasis V s) := by
  rw [orthonormal_iff_ite]
  rintro ⟨q, i⟩ ⟨q', j⟩
  by_cases hq : q = q'
  · subst hq
    have h := (orthonormal_iff_ite.mp (xpSigmaBasis_spec V s q).1) i j
    simpa [Sigma.mk.inj_iff, heq_eq_eq] using h
  · have h0 : inner ℝ (xpSigmaBasis V s ⟨q, i⟩) (xpSigmaBasis V s ⟨q', j⟩) = 0 :=
      (horth hq).inner_eq (xp_sigmaBasis_mem V s ⟨q, i⟩) (xp_sigmaBasis_mem V s ⟨q', j⟩)
    simp [h0, hq]

theorem xp_sigmaBasis_balanced {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (s : Sp d)
    (k : Σ q : Fin Q, Fin (Module.finrank ℝ (V q))) :
    inner ℝ (xpSigmaBasis V s k) s ^ 2 =
      ‖(V k.1).starProjection s‖ ^ 2 / Module.finrank ℝ (V k.1) := by
  exact (xpSigmaBasis_spec V s k.1).2.2.2 k.2

theorem xp_segPow_eq {d Q : ℕ} (V : Fin Q → Submodule ℝ (Sp d)) (s x : Sp d) :
    xpSegPow V x = xpSegSum Sigma.fst (xpCoords (xpSigmaBasis V s) x) := by
  funext q
  unfold xpSegPow xpSegSum xpCoords
  rw [(xpSigmaBasis_spec V s q).2.2.1 x, Finset.sum_filter, Fintype.sum_sigma]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    simp [hq']
  · simp

theorem xp_segTest_powerTest {d : ℕ} (T : XpSegTest d) :
    ∃ P : XpPowerTest d, P.passSet = T.passSet ∧ ∃ seg : P.K → Fin T.Q,
      (∀ k, P.u k ∈ T.V (seg k)) ∧
        ∀ q, ((Finset.univ.filter fun k => seg k = q).card : ℝ) = Module.finrank ℝ (T.V q) := by
  let s : Sp d := 0
  refine ⟨XpPowerTest.ofSegments (K := Σ q : Fin T.Q, Fin (Module.finrank ℝ (T.V q)))
    (xpSigmaBasis T.V s) (xp_sigma_orthonormal T.V T.orth s) Sigma.fst T.B T.meas, ?_, Sigma.fst,
    fun k => xp_sigmaBasis_mem T.V s k, ?_⟩
  · ext x
    simp [XpPowerTest.passSet, XpPowerTest.ofSegments, XpSegTest.passSet, xp_segPow_eq T.V s x]
  · intro q
    have : (Finset.univ.filter fun k : (Σ q : Fin T.Q, Fin (Module.finrank ℝ (T.V q))) => k.1 = q).card
        = Module.finrank ℝ (T.V q) := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'
        simp [hq']
      · simp
    exact_mod_cast this

end GwExponent.Algebra
