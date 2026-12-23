-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkDilAlg
import GwExponent.Algebra.SpkWords
import GwExponent.Algebra.SpkFrob
import GwExponent.Algebra.SpkFrameC
import GwExponent.Algebra.ShdDefs
import GwExponent.Algebra.SpkContract
import GwExponent.Algebra.SpkWordFrob

/-!
# Shd package: frame estimate and letter peeling for powers of real-letter dilations (any power `q`)

## frame estimate on the `q`-th power of the dilation (real letters)

Statements.
* `dil_rliftM`: `dil (rliftM B y) = ∑_l (y_l : ℂ) • dil (B_l)`.
* `eθ_cfrob_dil_pow_le`: with `FrameBound ν q K`:
  `E_θ ‖dil(M(ν_θ))^q‖_F² ≤ K ∑_{w : Fin q → κ} ‖dil(B_{w0}) ⋯ dil(B_{w(q-1)})‖_F²` (used with `q = 4` and `q = 8`).

Source: SHARED.md Lemma S_k proof ("(F) at length qk, summed over the entries"), after the reduction of a
degree-k lift to a linear lift over word letters (`ShdFrameWord`: `FrameBound μ (q k) K → FrameBound (wordMean μ k) q K`).
Template: `SpkEntry` (the `q = 8` case with complex samples); here the letters are already real and `q` is general.

Proof plan (about 80 lines).
* `dil_rliftM`: unfold `rliftM`; `dil_sum`, `dil_smul_real`.
* `eθ_cfrob_dil_pow_le`: `dil_rliftM` and `pow_sum_smul (fun l => dil (B l)) (ν θ) q` give
  `dil(..)^q = ∑_w (∏_t ν_θ(w t) : ℂ) • wprod R w`; entrywise (`Matrix.sum_apply`, `Matrix.smul_apply`); `eθ` of a double
  sum (unfold `eθ`, `Finset.sum_comm`, `Finset.sum_div`); `frame_complex ν hF (fun w => wprod R w a b)` for each `(a, b)`;
  `Finset.mul_sum`, `Finset.sum_comm`; exactly as in `SpkEntry.eθ_cfrob_dil_pow8_le`.

## peeling letters for real-letter dilations

Statements (for `B : κ → Matrix r c ℂ` with `RowColBound B s`, `s ≥ 0`).
* `dilB_contract`: `∑_l |dil(B_l) v|² ≤ s |v|²`.
* `sum_cfrob_dilB`: `∑_l ‖dil(B_l)‖_F² = 2 hsSq B`.
* `sum_cfrob_wprod_dilB`: `∑_{w : Fin (q+1) → κ} ‖dil(B_{w0}) ⋯ dil(B_{wq})‖_F² ≤ 2 s^q hsSq B`.

Source: SHARED.md Lemma S_k proof (`tr Φ^q(I) ≤ tr Φ(I)`), unnormalised. Template: `SpkContract`
(`rlet_contract`, with `c = 2s` there because each complex sample has two real letters; here `c = s`).

Proof plan (about 70 lines).
* `dilB_contract`: `dil_mulVec_cnsq` splits `|dil X v|² = |X v_c|² + |Xᴴ v_r|²`; sum over `l`, `Finset.sum_add_distrib`;
  the two halves of `RowColBound`; `cnsq_sum_type` (`|v|² = |v_r|² + |v_c|²`); `ring`/`linarith`.
* `sum_cfrob_dilB`: `cfrob_dil`, `Finset.mul_sum`, `hsSq`.
* `sum_cfrob_wprod_dilB`: `sum_cfrob_wprod_succ (fun l => dil (B l)) hs (dilB_contract B hB) q`,
  then `sum_cfrob_dilB`; `ring`.
-/

open Finset Matrix

namespace GwExponent.Algebra

variable {κ r c : Type*} [Fintype κ] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- The Hermitian dilation of a real-letter lift is the real-letter combination of the dilations. -/
theorem dil_rliftM (B : κ → Matrix r c ℂ) (y : κ → ℝ) :
    dil (rliftM B y) = ∑ l, ((y l : ℝ) : ℂ) • dil (B l) := by
  simp only [rliftM, dil_sum, dil_smul_real]

/-- `eθ` is additive over a finite sum of functions of `θ` (private copy for this file). -/
private lemma shdW_eθ_sum {β : Type*} [Fintype β] (f : β → Θ → ℝ) :
    eθ (fun θ => ∑ i, f i θ) = ∑ i, eθ (f i) := by
  simp only [eθ]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Entrywise Frobenius norm of the `q`-th power of the real-letter lift, expanded over the words of length `q`. -/
private lemma shdW_cfrob_pow (B : κ → Matrix r c ℂ) (ν : Θ → κ → ℝ) (q : ℕ) (θ : Θ) :
    cfrob (dil (rliftM B (ν θ)) ^ q) =
      ∑ a, ∑ b, ‖∑ w : Fin q → κ, wprod (fun l => dil (B l)) w a b * ((∏ t, ν θ (w t) : ℝ) : ℂ)‖ ^ 2 := by
  have hpow : dil (rliftM B (ν θ)) ^ q =
      ∑ w : Fin q → κ, ((∏ t, ν θ (w t) : ℝ) : ℂ) • wprod (fun l => dil (B l)) w := by
    rw [dil_rliftM]
    exact pow_sum_smul (fun l => dil (B l)) (ν θ) q
  rw [hpow]
  unfold cfrob
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Frame estimate on the `q`-th power of the real-letter dilation: the expected Frobenius norm is bounded by the
frame constant times the sum of the squared Frobenius norms of all word products of length `q`. -/
theorem eθ_cfrob_dil_pow_le (ν : Θ → κ → ℝ) (q : ℕ) {K : ℝ} (hF : FrameBound ν q K) (B : κ → Matrix r c ℂ) :
    eθ (fun θ => cfrob (dil (rliftM B (ν θ)) ^ q)) ≤
      K * ∑ w : Fin q → κ, cfrob (wprod (fun l => dil (B l)) w) := by
  -- Frame bound applied to each entry `(a, b)`, with complex coefficients `wprod _ w a b`.
  have hent : ∀ a b : r ⊕ c, eθ (fun θ => ‖∑ w : Fin q → κ, wprod (fun l => dil (B l)) w a b *
        ((∏ t, ν θ (w t) : ℝ) : ℂ)‖ ^ 2) ≤ K * ∑ w : Fin q → κ, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2 :=
    fun a b => frame_complex ν hF (fun w => wprod (fun l => dil (B l)) w a b)
  calc eθ (fun θ => cfrob (dil (rliftM B (ν θ)) ^ q))
      = eθ (fun θ => ∑ a, ∑ b, ‖∑ w : Fin q → κ, wprod (fun l => dil (B l)) w a b *
          ((∏ t, ν θ (w t) : ℝ) : ℂ)‖ ^ 2) := by
        simp only [shdW_cfrob_pow]
    _ = ∑ a, ∑ b, eθ (fun θ => ‖∑ w : Fin q → κ, wprod (fun l => dil (B l)) w a b *
          ((∏ t, ν θ (w t) : ℝ) : ℂ)‖ ^ 2) := by
        rw [shdW_eθ_sum]
        exact Finset.sum_congr rfl fun a _ => shdW_eθ_sum _
    _ ≤ ∑ a, ∑ b, K * ∑ w : Fin q → κ, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
    _ = K * ∑ a, ∑ b, ∑ w : Fin q → κ, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ = K * ∑ w : Fin q → κ, cfrob (wprod (fun l => dil (B l)) w) := by
        congr 1
        unfold cfrob
        calc ∑ a, ∑ b, ∑ w : Fin q → κ, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2
            = ∑ a, ∑ w : Fin q → κ, ∑ b, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ w : Fin q → κ, ∑ a, ∑ b, ‖wprod (fun l => dil (B l)) w a b‖ ^ 2 := Finset.sum_comm

end GwExponent.Algebra

open Finset Matrix

namespace GwExponent.Algebra

variable {κ r c : Type*} [Fintype κ] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- Quadratic-form contraction of the real-letter dilations: `∑_l |dil(B_l) v|² ≤ s |v|²`. -/
theorem dilB_contract (B : κ → Matrix r c ℂ) {s : ℝ} (hB : RowColBound B s) (v : r ⊕ c → ℂ) :
    ∑ l, cnsq (dil (B l) *ᵥ v) ≤ s * cnsq v := by
  have hsplit : ∑ l, cnsq (dil (B l) *ᵥ v) =
      ∑ l, cnsq (B l *ᵥ (fun b => v (Sum.inr b))) + ∑ l, cnsq ((B l)ᴴ *ᵥ (fun a => v (Sum.inl a))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => dil_mulVec_cnsq (B l) v
  rw [hsplit, cnsq_sum_type v, mul_add]
  linarith [hB.1 (fun a => v (Sum.inl a)), hB.2 (fun b => v (Sum.inr b))]

/-- Sum of the squared Frobenius norms of the real-letter dilations: `∑_l ‖dil(B_l)‖_F² = 2 ‖B‖_HS²`. -/
theorem sum_cfrob_dilB (B : κ → Matrix r c ℂ) : ∑ l, cfrob (dil (B l)) = 2 * hsSq B := by
  rw [hsSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => cfrob_dil (B l)

/-- Word sums of the real-letter dilations of length `q + 1`, contracted by `s ^ q`. -/
theorem sum_cfrob_wprod_dilB (B : κ → Matrix r c ℂ) {s : ℝ} (hs : 0 ≤ s) (hB : RowColBound B s) (q : ℕ) :
    ∑ w : Fin (q + 1) → κ, cfrob (wprod (fun l => dil (B l)) w) ≤ 2 * s ^ q * hsSq B := by
  have h := sum_cfrob_wprod_succ (fun l => dil (B l)) hs (dilB_contract B hB) q
  calc ∑ w : Fin (q + 1) → κ, cfrob (wprod (fun l => dil (B l)) w)
      ≤ s ^ q * ∑ k, cfrob (dil (B k)) := h
    _ = 2 * s ^ q * hsSq B := by rw [sum_cfrob_dilB]; ring

end GwExponent.Algebra
