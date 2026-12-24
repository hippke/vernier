-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgPhaseOracle
import GwPaper.QgHadLayer
import GwPaper.QgWalsh

/-!
# The Grover circuit runs the Grover iterate on the input register (package `QgGroverState`)

Statements. If `Cf` computes `f` and `Cz` computes `zeroPred` (same flag `fl`), then
* one iteration: `(groverIter Cf Cz of oz fl).run (embed fl φ) = - embed fl (reflAbout (unif n) (phaseOr f φ))`;
* `(groverCircuit Cf Cz of oz fl j).run (ket 0) = embed fl ((-1)^j • G^[j] (unif n))` with
  `G v = reflAbout (unif n) (phaseOr f v)`.

Source: Grover (1996); the quantum-search notes, sect. 2 (step 3: "start in a uniform superposition, ... perform j Grover iterations").

Proof plan.
1. `groverIter` is a concatenation of four blocks (`Circuit.run_append`): `run_bennett_embed` (oracle of `f`), then
   `run_hadLayer_embed`, then `run_bennett_embed` for `Cz` (phase flip of `x = 0`), then `run_hadLayer_embed`:
   result `embed fl (walsh (phaseOr zeroPred (walsh (phaseOr f φ))))`, and `walsh_phaseZero_walsh` gives
   `-reflAbout (unif n) (phaseOr f φ)`; `embed_smul` with `c = -1` (`neg_one_smul`).
2. `groverCircuit = prep ++ flatten (replicate j iter)`: `run_prep`, then induction on `j`
   (`List.replicate_succ'`, `List.flatten_append`, `Circuit.run_append`, `embed_smul`, `pow_succ`,
   `Function.iterate_succ_apply'`, `smul_smul`), using linearity of `reflAbout s ∘ phaseOr f` in the scalar
   (`reflAbout`, `phaseOr` are pointwise linear: `inner_smul_right`, `smul_sub`).
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

theorem run_groverIter {Cf Cz : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of oz fl : A}
    (hf : Computes Cf f of fl) (hz : Computes Cz zeroPred oz fl) (φ : InSpace n) :
    (groverIter Cf Cz of oz fl).run (embed fl φ) = - embed fl (reflAbout (unif n) (phaseOr f φ)) := by
  unfold groverIter
  rw [Circuit.run_append, Circuit.run_append, Circuit.run_append, run_bennett_embed hf,
    run_hadLayer_embed, run_bennett_embed hz, run_hadLayer_embed, walsh_phaseZero_walsh]
  have h := embed_smul fl (-1 : ℂ) (reflAbout (unif n) (phaseOr f φ))
  rw [neg_one_smul, neg_one_smul] at h
  exact h

private theorem qggs_refl_smul (f : (Fin n → Bool) → Bool) (c : ℂ) (v : InSpace n) :
    reflAbout (unif n) (phaseOr f (c • v)) = c • reflAbout (unif n) (phaseOr f v) := by
  have h : phaseOr f (c • v) = c • phaseOr f v := by
    ext x; simp only [phaseOr, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h]
  unfold reflAbout
  rw [inner_smul_right, smul_sub, smul_smul, mul_left_comm]

theorem run_groverCircuit {Cf Cz : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of oz fl : A}
    (hf : Computes Cf f of fl) (hz : Computes Cz zeroPred oz fl) (j : ℕ) :
    (groverCircuit Cf Cz of oz fl j).run (ket (zeroStr _)) =
      embed fl (((-1 : ℂ) ^ j) • (fun v => reflAbout (unif n) (phaseOr f v))^[j] (unif n)) := by
  unfold groverCircuit
  rw [Circuit.run_append, run_prep]
  induction j with
  | zero => simp [Circuit.run]
  | succ j ih =>
    rw [List.replicate_succ', List.flatten_append, Circuit.run_append, ih]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [run_groverIter hf hz, qggs_refl_smul, Function.iterate_succ_apply', pow_succ, mul_neg_one,
      neg_smul]
    have hn : ∀ a : InSpace n, embed fl (-a) = -embed fl a := by
      intro a
      have h := embed_smul fl (-1 : ℂ) a
      rwa [neg_one_smul, neg_one_smul] at h
    rw [hn]

end GwPaper.Qg
