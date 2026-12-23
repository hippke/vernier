-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtUnion
import GwExponent.Algebra.AdtOProg
import GwExponent.Algebra.AdtMid
import GwExponent.Algebra.AdtLow
import GwExponent.Algebra.AdtQuery

/-!
# The coverage-cost theorem in oracle form, finite (package `AdtThm`, ADT Thm 3.3)

Source: `ADT.md` sect. 3, Thm 3.3.

Statement (`coverage_cost`). Generic labels: `∑ μ² ≤ h²`, frame constants `C0 h^{2ℓ}` for every `ℓ ≥ 8` (for the chirp
`C0 = 729 Cbox8 / n²` contains the `1/N`). `0 < h, τ, N`, `24 ≤ j0 ≤ jhi`. A randomized oracle program `(ρ, A)` builds one
circuit with arbitrary reuse and queries its nodes; the null oracle answers `E₀ f`, the label-`θ` oracle `a θ` answers
`E₀ f` whenever this is within `τ sd(f)` of `E_θ f = mlExt f μ_θ` (lazy oracle). If every node queried on every null run
is admissible (`QueryOK`: (i) Walsh degree `≤ j0 - 1`, or (ii) Walsh degree `≤ jhi` and (N_opt) in the circuit's spaces
with cost `N √(j!) sd` at `j0 ≤ j ≤ jhi`), `P₀(accept) ≤ α0` and `E_θ P_θ(reject) ≤ α1`, then
  `1 - α0 - α1 ≤ ∑_r ρ_r (s_r κ_mid + (s_r + |ι|) κ_low)`, `s_r` = gates of the null-run circuit of seed `r`.

Deviations: (ii) is stated with Walsh degree `≤ jhi` instead of "formally multilinear of formal degree `≤ jhi`" (implied
by it) and with the existence form `OwnDecomp` of the Walsh tensor (no H1 needed; H1 enters only when (N_opt) is verified
from chain norms, `AdtThmML`). `|ι|` (= 2n) inputs as in the notes.

Proof plan (seed `r`, `Γ = nullGates [] (A r)`, `s = |Γ|`).
* `sq_union` (AdtUnion) with `Q = (ι → Bool) → ℝ`, `e0 = e0Q`, `bad = degBad μ τ` (`hlazy` gives the lazy property:
  `θ ∉ degBad ↔ |shift| ≤ τ sd`, `not_lt`), trees `(A r).toSQ []`. Unfold `accProbO`.
* For seed `r`: `mid_unif … Γ hj0 hwin` gives `E_r`; `U_r = E_r ∪ lowAll Γ` (`lowAll_card` with tolerance `τ/2`,
  `k = j0 - 1`, `K r = C0 h^{2 q_r r}` via `low_frames`); `|U_r| ≤ |Θ| (s κ_mid + (s + |ι|) κ_low)` (`kappaLow`).
* `pathBad_subset`: queries on the null path are `cubeFn ⟨gs₀, o⟩` for `(gs₀, o) ∈ nullQueries [] (A r)`
  (`toSQ_path_null`, `List.mem_map`), with `gs₀ ++ gs' = Γ` (`nullQueries_prefix`). For such a query and `θ ∉ U_r`:
  `θ ∉ lowBad (cubeFn ⟨gs₀, o⟩)` by `cubeFn_prefix_cases` (a gate of `Γ`, an input, or a constant: `lowBad_const`);
  case (i): `query_not_bad_low`; case (ii): `query_not_bad` with `mid_unif`'s bound. So `degBad ⊆ U_r`.
* Divide by `|Θ| > 0`, multiply by `ρ_r ≥ 0`, sum (`Finset.sum_le_sum`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {R : Type*} [Fintype R]

omit [DecidableEq Θ] in
/-- Off the bad set `degBad μ τ f` the lazy oracle answers the null value (`hlazy` in the form of `sq_union`). -/
private lemma lazy_of_not_degBad (μ : Θ → ι → ℝ) {τ : ℝ} (a : Θ → ((ι → Bool) → ℝ) → ℝ)
    (hlazy : ∀ θ f, |shift μ f θ| ≤ τ * Real.sqrt (nullVar f) → a θ f = e0Q f)
    (θ : Θ) (f : (ι → Bool) → ℝ) (hθ : θ ∉ degBad μ τ f) : a θ f = e0Q f := by
  apply hlazy
  simpa [degBad, Finset.mem_filter, not_lt] using hθ

/-- The labels on which the null path of one seed can be bad (`pathBad`) number at most
`|Θ| (s κ_mid + (s + |ι|) κ_low)`, with `s` the number of null-run gates. The set `U` of labels
that are bad for some node of the null run is the union of the mid exceptional set `E` (from `mid_unif`)
and the low-degree exceptional sets of all gates and inputs (from `lowAll_card`). -/
private lemma seed_pathBad_card (μ : Θ → ι → ℝ) {h C0 τ N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ) (hN : 0 < N)
    {j0 jhi : ℕ} (hj0 : 24 ≤ j0) (hwin : j0 ≤ jhi) (A : OProg ι)
    (hQ : ∀ q ∈ A.nullQueries [], QueryOK j0 jhi N q.1 q.2) :
    ((pathBad (degBad μ τ) (A.toSQ []) e0Q).card : ℝ) ≤
      Fintype.card Θ * (((A.nullSize : ℝ)) * kappaMid C0 τ N h j0 jhi +
        ((A.nullSize : ℝ) + Fintype.card ι) * kappaLow C0 h τ j0) := by
  classical
  obtain ⟨E, hEcard, hEgood⟩ := mid_unif μ hh hμ hC0 hF hτ hN (A.nullGates []) hj0 hwin
  have hτ2 : 0 < τ / 2 := half_pos hτ
  have hK0 : ∀ r ∈ Icc 1 (j0 - 1), 0 ≤ C0 * h ^ (2 * (qExp r * r)) :=
    fun r _ => mul_nonneg hC0 (pow_nonneg hh.le _)
  have hK : ∀ r ∈ Icc 1 (j0 - 1), FrameBound μ (qExp r * r) (C0 * h ^ (2 * (qExp r * r))) :=
    fun r hr => low_frames μ hF (Finset.mem_Icc.1 hr).1
  -- the low-degree exceptional labels of the gates and inputs of the null-run circuit
  have hLcard := lowAll_card μ (A.nullGates []) (Opd.const 0) hτ2
    (fun r => C0 * h ^ (2 * (qExp r * r))) hK0 hK
  set L : Finset Θ := ((range (A.nullGates []).length).biUnion
      (fun g => lowBad μ (τ / 2) (j0 - 1) (cubeFn (⟨A.nullGates [], Opd.gate g⟩ : Circuit ι)))) ∪
      (univ.biUnion (fun i => lowBad μ (τ / 2) (j0 - 1) (cubeFn (⟨A.nullGates [], Opd.var i⟩ : Circuit ι))))
    with hL
  set U : Finset Θ := E ∪ L with hU
  -- every label bad for a query of the null run lies in `U`
  have hkey : ∀ θ ∉ U, ∀ q ∈ A.nullQueries [], θ ∉ degBad μ τ (cubeFn (⟨q.1, q.2⟩ : Circuit ι)) := by
    intro θ hθU q hq hbad
    have hθE : θ ∉ E := fun hE => hθU (Finset.mem_union_left _ hE)
    have hθL : θ ∉ L := fun hL' => hθU (Finset.mem_union_right _ hL')
    obtain ⟨gs', hgs'⟩ := nullQueries_prefix [] A q hq
    have hgs'' : q.1 ++ gs' = A.nullGates [] := by simpa using hgs'
    -- the low part is harmless at every query node
    have hlow : θ ∉ lowBad μ (τ / 2) (j0 - 1) (cubeFn (⟨q.1, q.2⟩ : Circuit ι)) := by
      rcases cubeFn_prefix_cases q.1 gs' q.2 with ⟨k, hk, heq⟩ | ⟨i, heq⟩ | ⟨c, heq⟩
      · rw [hgs''] at heq hk
        rw [heq]
        intro hin
        apply hθL
        rw [hL]
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, hin⟩)
      · rw [heq]
        intro hin
        apply hθL
        rw [hL]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hin⟩)
      · rw [heq, lowBad_const μ (le_of_lt hτ2) (j0 - 1) c]
        simp
    have hQq := hQ q hq
    rcases hQq with hdeg | ⟨hdeg, hOD⟩
    · exact query_not_bad_low μ _ hτ hdeg θ hlow hbad
    · have hmid := hEgood θ hθE q.1 gs' q.2 hgs'' hOD
      exact query_not_bad μ _ hτ (by omega) hwin hdeg θ hlow hmid hbad
  -- the bad set of the null path lies in `U`
  have hsub : pathBad (degBad μ τ) (A.toSQ []) e0Q ⊆ U := by
    apply pathBad_subset
    intro P hP
    rw [toSQ_path_null] at hP
    obtain ⟨q, hq, hPq⟩ := List.mem_map.1 hP
    rw [← hPq]
    intro θ hθ
    by_contra hθU
    exact hkey θ hθU q hq hθ
  have hcard : ((pathBad (degBad μ τ) (A.toSQ []) e0Q).card : ℝ) ≤ (U.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card hsub
  have hUcard : (U.card : ℝ) ≤ (E.card : ℝ) + (L.card : ℝ) := by
    rw [hU]
    exact_mod_cast Finset.card_union_le E L
  have hLc : (L.card : ℝ) ≤ ((A.nullGates []).length + Fintype.card ι) *
      (Fintype.card Θ * kappaLow C0 h τ j0) := hLcard
  have hEc : (E.card : ℝ) ≤ Fintype.card Θ * (((A.nullGates []).length : ℝ) * kappaMid C0 τ N h j0 jhi) :=
    hEcard
  have hsz : (A.nullSize : ℝ) = ((A.nullGates []).length : ℝ) := rfl
  rw [hsz]
  have hexp : (Fintype.card Θ : ℝ) * (((A.nullGates []).length : ℝ) * kappaMid C0 τ N h j0 jhi +
      (((A.nullGates []).length : ℝ) + Fintype.card ι) * kappaLow C0 h τ j0) =
      Fintype.card Θ * (((A.nullGates []).length : ℝ) * kappaMid C0 τ N h j0 jhi) +
      ((A.nullGates []).length + Fintype.card ι) * (Fintype.card Θ * kappaLow C0 h τ j0) := by ring
  rw [hexp]
  linarith

/-- **ADT Thm 3.3 (coverage-cost theorem, oracle form, finite).** -/
theorem coverage_cost [Nonempty Θ] (μ : Θ → ι → ℝ) {h C0 τ N : ℝ} (hh : 0 < h)
    (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ) (hN : 0 < N)
    {j0 jhi : ℕ} (hj0 : 24 ≤ j0) (hwin : j0 ≤ jhi)
    (a : Θ → ((ι → Bool) → ℝ) → ℝ)
    (hlazy : ∀ θ f, |shift μ f θ| ≤ τ * Real.sqrt (nullVar f) → a θ f = e0Q f)
    (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (A : R → OProg ι)
    (hQ : ∀ r, ∀ q ∈ (A r).nullQueries [], QueryOK j0 jhi N q.1 q.2)
    {α0 α1 : ℝ} (hα0 : accProbO ρ A e0Q ≤ α0) (hα1 : eθ (fun θ => 1 - accProbO ρ A (a θ)) ≤ α1) :
    1 - α0 - α1 ≤ ∑ r, ρ r * (((A r).nullSize : ℝ) * kappaMid C0 τ N h j0 jhi +
      (((A r).nullSize : ℝ) + Fintype.card ι) * kappaLow C0 h τ j0) := by
  have hZ : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  -- union form of the generic SQ bound (AdtUnion), with the null path of each seed
  have hU : 1 - accProbO ρ A e0Q - eθ (fun θ => 1 - accProbO ρ A (a θ)) ≤
      ∑ r, ρ r * (((pathBad (degBad μ τ) ((A r).toSQ []) e0Q).card : ℝ) / Fintype.card Θ) :=
    sq_union e0Q a (degBad μ τ) (fun θ f hθ => lazy_of_not_degBad μ a hlazy θ f hθ) ρ hρ0 hρ1
      (fun r => (A r).toSQ [])
  -- each seed contributes at most its share of the coverage bound
  have hseed : ∀ r ∈ (univ : Finset R), ρ r * (((pathBad (degBad μ τ) ((A r).toSQ []) e0Q).card : ℝ) /
      Fintype.card Θ) ≤ ρ r * (((A r).nullSize : ℝ) * kappaMid C0 τ N h j0 jhi +
        (((A r).nullSize : ℝ) + Fintype.card ι) * kappaLow C0 h τ j0) := by
    intro r _
    apply mul_le_mul_of_nonneg_left _ (hρ0 r)
    rw [div_le_iff₀ hZ]
    exact le_of_le_of_eq (seed_pathBad_card μ hh hμ hC0 hF hτ hN hj0 hwin (A r) (hQ r)) (mul_comm _ _)
  have hsum := Finset.sum_le_sum hseed
  have hfin := le_trans hU hsum
  linarith [hα0, hα1, hfin]

end GwExponent.Algebra
