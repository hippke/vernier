-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtCube
import GwExponent.Algebra.AdtBool
import GwExponent.Algebra.AdtSpan
import GwExponent.Algebra.AdtThmML
import GwExponent.Algebra.AdtAsymp
import GwExponent.Algebra.AdtAlarmChirp
import GwExponent.Algebra.AdtQuad

/-!
# Part `Adt`: headline theorems (ADT.md)

Source: `ADT.md`. Restated headlines, closed by the package theorems (no new proof content).
* `adt_path_cost_trivial` (Thm 2.1): every Boolean function on the cube has a comparison tree with `|ι|` input-sign
  comparisons and no arithmetic on every path.
* `adt_boolean_barrier` (Prop 2.3): a size bound for `Circ` + one threshold is a Boolean circuit bound (`4S + 2|ι|`).
* `adt_span_everywhere` (Prop 2.4): the span of the coordinates of `T` responds with energy `|T| h²/n` at every label.
* `adt_coverage_cost_asymp` (Cor 3.4): oracle programs building one circuit: `(1 - α0 - α1) n^{2-ε} ≤ E s + n`.
* `adt_alarm_chirp` (Cor 4.3): linear alarms: `(Δ - α) n² η¹⁶ ≤ 729 Cbox8 h¹⁶ E Q`.
The finite generic forms are `coverage_cost` (Thm 3.3), `coverage_cost_ML`, `coverage_cost_chirp`, `alarm_theorem` (Thm 4.2),
`lin_alarm_count`, `quad_footprint`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem adt_path_cost_trivial {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    ∃ T : CmpTree ι, T.InputCmpOnly ∧ ∀ x : ι → Bool,
      T.run (fun i => sgn (x i)) [] = f x ∧ T.cmpCount (fun i => sgn (x i)) [] = Fintype.card ι ∧
        T.opsCount (fun i => sgn (x i)) [] = 0 :=
  cube_tree_exists f

theorem adt_boolean_barrier {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) (s0 : ℕ)
    (hC : ∀ C : Circuit ι, (∀ x, thrFun (cubeFn C) (1 / 2) x = F x) → s0 ≤ C.size)
    (B : BCirc ι) (hB : ∀ x, (if B.eval x then (1 : ℝ) else 0) = F x) :
    s0 ≤ 4 * B.size + 2 * Fintype.card ι :=
  boolean_barrier F s0 hC B hB

theorem adt_span_everywhere (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θ : Label m) (T : Finset (Fin (m ^ 3)))
    (hT : T.Nonempty) :
    IsGreatest {r : ℝ | ∃ v : CIdx m → ℝ, (∀ i ∉ T ×ˢ (univ : Finset (Fin 2)), v i = 0) ∧
        ∑ i, v i ^ 2 = 1 ∧ r = (∑ i, v i * chirpMean m h θ i) ^ 2}
      (T.card * h ^ 2 / (m : ℝ) ^ 3) :=
  chirp_span_response m hm h θ T hT

theorem adt_coverage_cost_asymp {a B τ ε : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ jhi : ℕ, adtJ0 m ≤ jhi →
      (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → ∀ N : ℝ, 0 < N → N ≤ ((m : ℝ) ^ 3) ^ B →
      ∀ {R : Type} [Fintype R] (ρ : R → ℝ), (∀ r, 0 ≤ ρ r) → ∑ r, ρ r = 1 →
      ∀ (A : R → OProg (CIdx m)) (aO : Label m → ((CIdx m → Bool) → ℝ) → ℝ),
      (∀ θ f, |shift (chirpMean m (hPow a m)) f θ| ≤ τ * Real.sqrt (nullVar f) → aO θ f = e0Q f) →
      (∀ r, ∀ q ∈ (A r).nullQueries [], QueryOK (adtJ0 m) jhi N q.1 q.2) →
      ∀ α0 α1 : ℝ, accProbO ρ A e0Q ≤ α0 → eθ (fun θ => 1 - accProbO ρ A (aO θ)) ≤ α1 →
      (1 - α0 - α1) * ((m : ℝ) ^ 3) ^ (2 - ε) ≤ (∑ r, ρ r * ((A r).nullSize : ℝ)) + (m : ℝ) ^ 3 :=
  coverage_cost_asymp ha hB hτ hε

theorem adt_alarm_chirp {R : Type*} [Fintype R] (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ^ 2 ≤ (m : ℝ) ^ 3)
    {η : ℝ} (hη : 0 < η)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (T : R → CmpTree (CIdx m)) (des : R → ℕ → Bool)
    (W : R → ℕ → CIdx m → ℝ) (Bc Tt : R → ℕ → ℝ)
    (hlin : ∀ r, ∀ i < (T r).dCount (des r) 0, ∀ x : CIdx m → Bool,
      ((T r).dCmps (des r) (fun k => sgn (x k)) [] 0)[i]? =
        some (∑ k, W r i k * sgn (x k) + Bc r i, Tt r i))
    {α Δ : ℝ} (hα : ∀ r, ∑ i ∈ range ((T r).dCount (des r) 0),
      alarmRate (W r i) (Bc r i) (Tt r i) η (des r i) ≤ α)
    (hΔ : Δ ≤ eθ (fun θ => ∑ r, ρ r *
        evProb (prodLaw (chirpMean m h θ)) (fun x => (T r).run (fun k => sgn (x k)) [])) -
      ∑ r, ρ r * evProb nullLaw (fun x => (T r).run (fun k => sgn (x k)) [])) :
    (Δ - α) * (m : ℝ) ^ 6 * η ^ 16 ≤ 729 * (Cbox8 : ℝ) * h ^ 16 * ∑ r, ρ r * ((T r).dCount (des r) 0 : ℝ) :=
  chirp_lin_alarm_count m hm hh hη ρ hρ0 hρ1 T des W Bc Tt hlin hα hΔ

end GwExponent.Algebra
