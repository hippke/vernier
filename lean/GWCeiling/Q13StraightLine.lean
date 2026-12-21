-- SPDX-License-Identifier: GPL-3.0-or-later
import GWCeiling.Q13Ops

/-!
# Theorem B1: Straight-line and bounded-sink RAM lower bound (constant 2.0)

Formalises Theorem B1 (`straight-line program lower bound`, the straight-line analysis, and
the RAM-operations analysis) on top of `GWCeiling.Q13` (`GWCeiling/Q13Ops.lean`).

## Why Q13's `WF 2` (`n ≤ 2 * w`) is insufficient for constant 2.0

In `Q13Ops.lean`, `Prog.WF 2` only requires `n ≤ 2 * w` for every counted operation `op n w f args next`.
With `k` executed operations of arities `n_j` and weights `w_j` (`K = ∑ w_j`), `m` distinct used sample
positions, and `s` sink operations (operations whose result never feeds another operation), counting
operand slots gives `m + (k - s) ≤ ∑ n_j`. Under `WF 2` alone, a chain of ops with `n = 4, w = 2`
(`s = 1` sink) achieves `cost / m → 5/3 < 2.0`, and a single op with `n = m, w = m/2` achieves `1.5`.

Tightening the arity condition to `WFSL` (`1 ≤ w ∧ n ≤ w + 1`, covering all unit-weight unary/binary
operations `n ≤ 2, w = 1` and FMA `n = 3, w = 2`) yields `∑ n_j ≤ K + k`, cancelling `k` to give
`m ≤ K + s`, and combined with `m ≤ R` (`card_used_le_reads`):

 `2 * #used ≤ cost + sinks` (pathwise, `Prog.cost_ge_straight_line`).

Moreover, when every sink operation has `n ≤ w` (e.g. a unary output/threshold operation `n = 1, w = 1`,
`Prog.UnarySinks`), the additive sink slack vanishes identically:

 `2 * #used ≤ cost` (pathwise, `Prog.cost_ge_exact_two`).

## Contents (namespace `GWCeiling.Q13`)

1. `Prog.WFSL`, `Prog.WFSL.toWF2` (`WFSL p → WF 2 p`), `Prog.opCount`, `Prog.resRefs`,
 `Prog.usedRes`, `Prog.sinkSet`, `Prog.sinks`, `Prog.cost_ge_straight_line`.
2. `Prog.opNW`, `Prog.UnarySinks`, `Prog.cost_ge_exact_two` (exact `2.0` bound with no `+ s` slack).
3. Theorem B1 in the exact `ops_power_lt` conclusion form on `Prog T`:
 * `bounded_sink_power_lt`: `E₀[cost] ≤ Cops`, `E₀[sinks] ≤ S`, `Cops + S ≤ 2 * Cmax`;
 * `straight_line_prog_power_lt`: pathwise `sinks p x ≤ s`, `Cops + s ≤ 2 * Cmax` (e.g. `s = 1`);
 * `unary_sink_power_lt`: pathwise `UnarySinks p x`, exact `Cops ≤ 2 * Cmax`.
4. Minimal straight-line program model `SLProg T` with dead-operation pruning `SLProg.prune`,
 embeddings `SLProg.toProg` and `SLProg.toProgWithDec` refining `Q13.Prog` (`WFSL → WF 2`),
 automatic `MeasProg` and `Integrable` cost, and Theorem B1 directly for `SLProg T`
 (`sl_power_lt` with `cost + 1 ≤ 2 * Cmax`, and `sl_with_dec_power_lt` with exact `cost ≤ 2 * Cmax`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace GWCeiling.Q13

/-! ## 1. Tightened arity `WFSL` and sink counting on `Prog` -/

lemma length_catFin_add_le {α β : Type} :
    ∀ (n : ℕ) (g : Fin n → List α) (h : Fin n → List β),
      (∀ i, (g i).length + (h i).length ≤ 1) →
      (catFin n g).length + (catFin n h).length ≤ n
  | 0, _, _, _ => by simp [catFin]
  | n + 1, g, h, hle => by
      simp only [catFin, List.length_append]
      have h1 := length_catFin_add_le n (fun i => g i.succ) (fun i => h i.succ) (fun i => hle i.succ)
      have h2 := hle 0
      omega

namespace Prog

variable {T : Type}

/-- Tightened arity condition for Theorem B1: every counted operation has weight `w ≥ 1` and at
most `w + 1` operands (`n ≤ w + 1`). Covers unit-weight unary/binary operations (`n ≤ 2, w = 1`)
and FMA (`n = 3, w = 2`). -/
def WFSL : Prog T → Prop
  | halt _ => True
  | read _ p => WFSL p
  | op n w _ _ next => 1 ≤ w ∧ n ≤ w + 1 ∧ ∀ v, WFSL (next v)

/-- Every `WFSL` program satisfies Q13's `WF 2` arity condition (`n ≤ 2 * w`). -/
lemma WFSL.toWF2 {p : Prog T} (h : WFSL p) : WF 2 p := by
  induction p with
  | halt _ => trivial
  | read _ _ ih => exact ih h
  | op n w _ _ _ ih =>
      have hw : 1 ≤ w := h.1
      have hnw : n ≤ w + 1 := h.2.1
      exact ⟨by omega, fun v => ih v (h.2.2 v)⟩

/-- Number of operations executed along the path. -/
def opCount : Prog T → (T → ℝ) → List T → List ℝ → ℕ
  | halt _, _, _, _ => 0
  | read t p, x, rds, env => opCount p x (rds ++ [t]) env
  | op _ _ f args next, x, rds, env =>
      1 + opCount (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

/-- Operation-result index behind an operand (empty unless it references an earlier result). -/
def opdRes (envLen : ℕ) : Operand → List ℕ
  | .res j => if j < envLen then [j] else []
  | _ => []

lemma length_opdPos_add_opdRes_le (rds : List T) (envLen : ℕ) (o : Operand) :
    (opdPos rds o).length + (opdRes envLen o).length ≤ 1 := by
  cases o with
  | rd j =>
      have h := length_opdPos_le rds (.rd j)
      simpa [opdRes] using h
  | res j =>
      simp only [opdPos, opdRes, List.length_nil, zero_add]
      split_ifs <;> simp
  | cst _ => simp [opdPos, opdRes]

/-- Earlier operation-result indices referenced by one operation, in operand order. -/
def opResRefs (envLen : ℕ) (n : ℕ) (args : Fin n → Operand) : List ℕ :=
  catFin n (fun i => opdRes envLen (args i))

lemma length_opRefs_add_opResRefs_le (rds : List T) (envLen : ℕ) (n : ℕ)
    (args : Fin n → Operand) :
    (opRefs rds n args).length + (opResRefs envLen n args).length ≤ n :=
  length_catFin_add_le n _ _ (fun i => length_opdPos_add_opdRes_le rds envLen (args i))

/-- Earlier operation-result indices used as `.res` operands along the path (with repetitions). -/
def resRefs : Prog T → (T → ℝ) → List T → List ℝ → List ℕ
  | halt _, _, _, _ => []
  | read t p, x, rds, env => resRefs p x (rds ++ [t]) env
  | op n _ f args next, x, rds, env =>
      opResRefs env.length n args ++
        resRefs (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

lemma mem_resRefs_lt : ∀ (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) (j : ℕ),
    j ∈ resRefs p x rds env → j < env.length + opCount p x rds env
  | halt _, _, _, _, _, h => by simp [resRefs] at h
  | read t p, x, rds, env, j, h => by
      simp only [resRefs, opCount] at h ⊢
      exact mem_resRefs_lt p x (rds ++ [t]) env j h
  | op n _ f args next, x, rds, env, j, h => by
      simp only [resRefs, opCount, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨i, hi⟩ := mem_catFin _ _ _ h
        cases ho : args i with
        | rd _ => simp [opdRes, ho] at hi
        | cst _ => simp [opdRes, ho] at hi
        | res k =>
            simp only [opdRes, ho] at hi
            split_ifs at hi with hk
            · simp only [List.mem_singleton] at hi
              subst hi; omega
            · simp at hi
      · have ih := mem_resRefs_lt (next (opv x rds env f args)) x rds
          (env ++ [opv x rds env f args]) j h
        simp only [List.length_append, List.length_singleton] at ih
        omega

lemma length_refs_add_resRefs_le : ∀ (p : Prog T), WFSL p →
    ∀ (x : T → ℝ) (rds : List T) (env : List ℝ),
      (refs p x rds env).length + (resRefs p x rds env).length ≤
        nops p x rds env + opCount p x rds env
  | halt _, _, _, _, _ => by simp [refs, resRefs, nops, opCount]
  | read t p, hp, x, rds, env => by
      simp only [refs, resRefs, nops, opCount]
      exact length_refs_add_resRefs_le p hp x (rds ++ [t]) env
  | op n w f args next, hp, x, rds, env => by
      simp only [refs, resRefs, nops, opCount, List.length_append]
      have h1 := length_opRefs_add_opResRefs_le rds env.length n args
      have h2 := length_refs_add_resRefs_le (next (opv x rds env f args)) (hp.2.2 _)
        x rds (env ++ [opv x rds env f args])
      have hnw := hp.2.1
      omega

/-- Set of executed operation indices whose result feeds at least one later operation. -/
def usedRes (p : Prog T) (x : T → ℝ) : Finset ℕ := (resRefs p x [] []).toFinset

/-- Set of sink operations on the path (operations whose result never feeds another operation). -/
def sinkSet (p : Prog T) (x : T → ℝ) : Finset ℕ :=
  Finset.range (opCount p x [] []) \ usedRes p x

/-- Number of sink operations on the path of `x`. -/
def sinks (p : Prog T) (x : T → ℝ) : ℕ := (sinkSet p x).card

lemma usedRes_subset_range (p : Prog T) (x : T → ℝ) :
    usedRes p x ⊆ Finset.range (opCount p x [] []) := by
  intro j hj
  rw [Finset.mem_range]
  have h := mem_resRefs_lt p x [] [] j (List.mem_toFinset.mp hj)
  simpa using h

lemma card_usedRes_add_sinks (p : Prog T) (x : T → ℝ) :
    (usedRes p x).card + sinks p x = opCount p x [] [] := by
  unfold sinks sinkSet
  rw [add_comm, Finset.card_sdiff_add_card_eq_card (usedRes_subset_range p x), Finset.card_range]

/-- Under `WFSL`, the number of distinct used sample positions is at most `nops + sinks`. -/
theorem card_used_le_nops_add_sinks [DecidableEq T] (p : Prog T) (hp : WFSL p) (x : T → ℝ) :
    (used p x).length ≤ nops p x [] [] + sinks p x := by
  have h1 : (used p x).length ≤ (refs p x [] []).length := by
    have := length_foldl_addNew_le (refs p x [] []) []
    simpa [used, foA] using this
  have h2 : (usedRes p x).card ≤ (resRefs p x [] []).length := List.toFinset_card_le _
  have h3 := length_refs_add_resRefs_le p hp x [] []
  have h4 := card_usedRes_add_sinks p x
  omega

/-- **Theorem B1 (pathwise operation count).** Under `WFSL` (`n ≤ w + 1`), every execution path
satisfies `2 · #used ≤ cost + sinks` (equivalently `cost ≥ 2 · #used - sinks`). -/
theorem cost_ge_straight_line [DecidableEq T] (p : Prog T) (hp : WFSL p) (x : T → ℝ) :
    2 * (used p x).length ≤ cost p x + sinks p x := by
  have hR := card_used_le_reads p x
  have hK := card_used_le_nops_add_sinks p hp x
  unfold cost
  omega

/-! ## 2. Exact `2.0` pathwise bound when every sink has `n ≤ w` -/

/-- `(arity, weight)` pairs of all operations executed along the path. -/
def opNW : Prog T → (T → ℝ) → List T → List ℝ → List (ℕ × ℕ)
  | halt _, _, _, _ => []
  | read t p, x, rds, env => opNW p x (rds ++ [t]) env
  | op n w f args next, x, rds, env =>
      (n, w) :: opNW (next (opv x rds env f args)) x rds (env ++ [opv x rds env f args])

lemma length_opNW : ∀ (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ),
    (opNW p x rds env).length = opCount p x rds env
  | halt _, _, _, _ => rfl
  | read t p, x, rds, env => length_opNW p x (rds ++ [t]) env
  | op _ _ f args next, x, rds, env => by
      simp only [opNW, opCount, List.length_cons]
      rw [length_opNW]
      omega

lemma sum_opNW_snd : ∀ (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ),
    ((opNW p x rds env).map Prod.snd).sum = nops p x rds env
  | halt _, _, _, _ => rfl
  | read t p, x, rds, env => sum_opNW_snd p x (rds ++ [t]) env
  | op _ _ f args next, x, rds, env => by
      simp only [opNW, nops, List.map_cons, List.sum_cons]
      rw [sum_opNW_snd]

lemma length_refs_add_resRefs_le_sum_opNW_fst :
    ∀ (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ),
      (refs p x rds env).length + (resRefs p x rds env).length ≤
        ((opNW p x rds env).map Prod.fst).sum
  | halt _, _, _, _ => by simp [refs, resRefs, opNW]
  | read t p, x, rds, env => length_refs_add_resRefs_le_sum_opNW_fst p x (rds ++ [t]) env
  | op n w f args next, x, rds, env => by
      simp only [refs, resRefs, opNW, List.length_append, List.map_cons, List.sum_cons]
      have h1 := length_opRefs_add_opResRefs_le rds env.length n args
      have h2 := length_refs_add_resRefs_le_sum_opNW_fst (next (opv x rds env f args)) x rds
        (env ++ [opv x rds env f args])
      omega

lemma opNW_wfsl : ∀ (p : Prog T), WFSL p →
    ∀ (x : T → ℝ) (rds : List T) (env : List ℝ) (pair : ℕ × ℕ),
      pair ∈ opNW p x rds env → 1 ≤ pair.2 ∧ pair.1 ≤ pair.2 + 1
  | halt _, _, _, _, _, _, h => by simp [opNW] at h
  | read t p, hp, x, rds, env, pair, h => opNW_wfsl p hp x (rds ++ [t]) env pair h
  | op n w f args next, hp, x, rds, env, pair, h => by
      simp only [opNW, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨hp.1, hp.2.1⟩
      · exact opNW_wfsl (next (opv x rds env f args)) (hp.2.2 _) x rds
          (env ++ [opv x rds env f args]) pair h

/-- Every sink operation on the path of `x` satisfies `n ≤ w` (e.g., unary output/threshold ops
`n = 1, w = 1`). -/
def UnarySinks (p : Prog T) (x : T → ℝ) : Prop :=
  ∀ j ∈ sinkSet p x, ∀ n w, (opNW p x [] [])[j]? = some (n, w) → n ≤ w

private lemma list_sum_map_eq_sum_range {α : Type} (L : List α) (g : α → ℕ) :
    (L.map g).sum = ∑ j ∈ Finset.range L.length, (L[j]?.elim 0 g) := by
  induction L with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
      rw [ih, add_comm]
      rfl

private lemma sum_fst_le_sum_snd_add_card (L : List (ℕ × ℕ)) (U : Finset ℕ)
    (hU : U ⊆ Finset.range L.length)
    (h1 : ∀ pair ∈ L, pair.1 ≤ pair.2 + 1)
    (h2 : ∀ j ∈ Finset.range L.length \ U, ∀ n w, L[j]? = some (n, w) → n ≤ w) :
    (L.map Prod.fst).sum ≤ (L.map Prod.snd).sum + U.card := by
  rw [list_sum_map_eq_sum_range L Prod.fst, list_sum_map_eq_sum_range L Prod.snd]
  have hsplit : ∀ f : ℕ → ℕ,
      ∑ j ∈ Finset.range L.length, f j =
        (∑ j ∈ Finset.range L.length \ U, f j) + ∑ j ∈ U, f j := fun f =>
    (Finset.sum_sdiff hU).symm
  rw [hsplit (fun j => L[j]?.elim 0 Prod.fst), hsplit (fun j => L[j]?.elim 0 Prod.snd)]
  have hA : ∑ j ∈ Finset.range L.length \ U, L[j]?.elim 0 Prod.fst ≤
      ∑ j ∈ Finset.range L.length \ U, L[j]?.elim 0 Prod.snd := by
    apply Finset.sum_le_sum
    intro j hj
    cases hL : L[j]? with
    | none => simp
    | some p => exact h2 j hj p.1 p.2 hL
  have hB : ∑ j ∈ U, L[j]?.elim 0 Prod.fst ≤ (∑ j ∈ U, L[j]?.elim 0 Prod.snd) + U.card := by
    calc ∑ j ∈ U, L[j]?.elim 0 Prod.fst
        ≤ ∑ j ∈ U, (L[j]?.elim 0 Prod.snd + 1) := by
            apply Finset.sum_le_sum
            intro j _
            cases hL : L[j]? with
            | none => simp
            | some p => exact h1 p (List.mem_of_getElem? hL)
      _ = (∑ j ∈ U, L[j]?.elim 0 Prod.snd) + U.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- **Exact `2.0` pathwise count (zero additive slack).** Under `WFSL`, if every sink operation
on the path has `n ≤ w` (e.g. a unary decision/threshold op `n = 1, w = 1`), then
`2 · #used ≤ cost` identically. -/
theorem cost_ge_exact_two [DecidableEq T] (p : Prog T) (hp : WFSL p) (x : T → ℝ)
    (hs : UnarySinks p x) :
    2 * (used p x).length ≤ cost p x := by
  have hlen : (opNW p x [] []).length = opCount p x [] [] := length_opNW p x [] []
  have hsub : usedRes p x ⊆ Finset.range (opNW p x [] []).length := by
    rw [hlen]; exact usedRes_subset_range p x
  have hsum := sum_fst_le_sum_snd_add_card (opNW p x [] []) (usedRes p x) hsub
    (fun pair hpair => (opNW_wfsl p hp x [] [] pair hpair).2)
    (fun j hj n w hnw => hs j (by simpa [sinkSet, hlen] using hj) n w hnw)
  rw [sum_opNW_snd] at hsum
  have h1 : (used p x).length ≤ (refs p x [] []).length := by
    have := length_foldl_addNew_le (refs p x [] []) []
    simpa [used, foA] using this
  have h2 : (usedRes p x).card ≤ (resRefs p x [] []).length := List.toFinset_card_le _
  have h3 := length_refs_add_resRefs_le_sum_opNW_fst p x [] []
  have hR := card_used_le_reads p x
  unfold cost
  omega

end Prog

/-! ## 3. Theorem B1 in the `ops_power_lt` form on `Prog T` -/

section MainB1

open GWCeiling.Q10 GWCeiling.Q11 GWCeiling.Q12 Prog

variable {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
variable {Θ : Type*} [Fintype Θ] {d : ℕ}

/-- **Theorem B1 (bounded-sink RAM, constant 2.0).** Same Q11/Q12 certificate hypotheses and
conclusion form as `GWCeiling.Q13.ops_power_lt`. For every measurable `WFSL` program (`1 ≤ w`
and `n ≤ w + 1`) with expected cost `E₀[cost] ≤ Cops`, expected sink count `E₀[sinks] ≤ S`, and
`Cops + S ≤ 2 · Cmax` (i.e. `E₀[m] ≤ (Cops + S) / 2 ≤ Cmax`), the population power is `< β` at
every depth `D' ≥ D`. -/
theorem bounded_sink_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (p : Prog T) (hWF : WFSL p) (hp : MeasProg p)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((lazyDesign p hp).pos k z) i * W j θ ((lazyDesign p hp).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    {Cops S : ℝ}
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hsinkI : Integrable (fun x => (sinks p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cops)
    (hsink : ∫ x, (sinks p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ S)
    (hbudget : Cops + S ≤ 2 * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  obtain ⟨hτ, hφa, hτm, hτN, hx⟩ := lazy_reduction 2 p hWF.toWF2 hp
  have hφ : TauCeti.IsStatisticalTest (lazyDec p) :=
    ⟨hout.1.comp (measurable_xfill hp _), fun z => hout.2 _⟩
  have hlevel' : ∫ x, lazyDec p ((lazyDesign p hp).tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simp only [fun x => (hx x).1]; exact hlevel
  have hcost' : ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax := by
    have hpt : ∀ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤
        ((1 : ℝ) / 2) * ((cost p x : ℝ) + (sinks p x : ℝ)) := by
      intro x
      rw [lazyStop_tr]
      have h : (2 : ℝ) * ((used p x).length : ℝ) ≤ (cost p x : ℝ) + (sinks p x : ℝ) := by
        exact_mod_cast cost_ge_straight_line p hWF x
      linarith
    calc ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)
        ≤ ∫ x, ((1 : ℝ) / 2) * ((cost p x : ℝ) + (sinks p x : ℝ)) ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _)
            ((hcostI.add hsinkI).const_mul _) (ae_of_all _ hpt)
      _ = ((1 : ℝ) / 2) * ∫ x, ((cost p x : ℝ) + (sinks p x : ℝ)) ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_const_mul _ _
      _ = ((1 : ℝ) / 2) * ((∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)) +
            ∫ x, (sinks p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)) := by
          rw [integral_add hcostI hsinkI]
      _ ≤ ((1 : ℝ) / 2) * (Cops + S) := by linarith
      _ ≤ Cmax := by linarith
  have hmain := power_lt_of_cert_region wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig cF hcF hF
    hα q hq hq1 B hBint hD hB hcert hL (C' := Cmax) le_rfl hDD (lazyDesign p hp) hle hM1
    (lazyStop p) hτm hτN hτ hφ hφa hlevel' hcost'
  simpa only [mixPower_lazy] using hmain

/-- **Theorem B1 (pathwise bounded-sink specialization, e.g. `s = 1` for straight-line programs).**
No integrability hypothesis on `sinks` is needed when `sinks p x ≤ s` pathwise. -/
theorem straight_line_prog_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (p : Prog T) (hWF : WFSL p) (hp : MeasProg p)
    {s : ℕ} (hsinks : ∀ x, sinks p x ≤ s)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((lazyDesign p hp).pos k z) i * W j θ ((lazyDesign p hp).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    {Cops : ℝ}
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cops)
    (hbudget : Cops + (s : ℝ) ≤ 2 * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  obtain ⟨hτ, hφa, hτm, hτN, hx⟩ := lazy_reduction 2 p hWF.toWF2 hp
  have hφ : TauCeti.IsStatisticalTest (lazyDec p) :=
    ⟨hout.1.comp (measurable_xfill hp _), fun z => hout.2 _⟩
  have hlevel' : ∫ x, lazyDec p ((lazyDesign p hp).tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simp only [fun x => (hx x).1]; exact hlevel
  have hcost' : ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax := by
    have hpt : ∀ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤
        ((1 : ℝ) / 2) * ((cost p x : ℝ) + (s : ℝ)) := by
      intro x
      rw [lazyStop_tr]
      have h1 : (2 : ℝ) * ((used p x).length : ℝ) ≤ (cost p x : ℝ) + (sinks p x : ℝ) := by
        exact_mod_cast cost_ge_straight_line p hWF x
      have h2 : (sinks p x : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsinks x
      linarith
    have hconstI : Integrable (fun _ : T → ℝ => (s : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)) :=
      integrable_const _
    calc ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)
        ≤ ∫ x, ((1 : ℝ) / 2) * ((cost p x : ℝ) + (s : ℝ)) ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _)
            ((hcostI.add hconstI).const_mul _) (ae_of_all _ hpt)
      _ = ((1 : ℝ) / 2) * ∫ x, ((cost p x : ℝ) + (s : ℝ)) ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_const_mul _ _
      _ = ((1 : ℝ) / 2) * ((∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)) + (s : ℝ)) := by
          rw [integral_add hcostI hconstI, integral_const]
          simp
      _ ≤ ((1 : ℝ) / 2) * (Cops + (s : ℝ)) := by linarith
      _ ≤ Cmax := by linarith
  have hmain := power_lt_of_cert_region wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig cF hcF hF
    hα q hq hq1 B hBint hD hB hcert hL (C' := Cmax) le_rfl hDD (lazyDesign p hp) hle hM1
    (lazyStop p) hτm hτN hτ hφ hφa hlevel' hcost'
  simpa only [mixPower_lazy] using hmain

/-- **Theorem B1 (exact 2.0 constant, zero additive slack).** When every sink operation has
`n ≤ w` (e.g. unary decision/threshold ops `n = 1, w = 1`, `UnarySinks p x`), the budget condition
is literally `Cops ≤ 2 * Cmax` — matching `ops_power_lt` with `2.0` in place of `1.5`. -/
theorem unary_sink_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (p : Prog T) (hWF : WFSL p) (hp : MeasProg p)
    (hsinks : ∀ x, UnarySinks p x)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => out p x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((lazyDesign p hp).pos k z) i * W j θ ((lazyDesign p hp).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, out p x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    {Cops : ℝ}
    (hcostI : Integrable (fun x => (cost p x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)))
    (hcost : ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cops)
    (hbudget : Cops ≤ 2 * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower p wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  obtain ⟨hτ, hφa, hτm, hτN, hx⟩ := lazy_reduction 2 p hWF.toWF2 hp
  have hφ : TauCeti.IsStatisticalTest (lazyDec p) :=
    ⟨hout.1.comp (measurable_xfill hp _), fun z => hout.2 _⟩
  have hlevel' : ∫ x, lazyDec p ((lazyDesign p hp).tr x) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simp only [fun x => (hx x).1]; exact hlevel
  have hcost' : ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ Cmax := by
    have hpt : ∀ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ≤ ((1 : ℝ) / 2) * (cost p x : ℝ) := by
      intro x
      rw [lazyStop_tr]
      have h : (2 : ℝ) * ((used p x).length : ℝ) ≤ (cost p x : ℝ) := by
        exact_mod_cast cost_ge_exact_two p hWF x (hsinks x)
      linarith
    calc ∫ x, (lazyStop p ((lazyDesign p hp).tr x) : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ)
        ≤ ∫ x, ((1 : ℝ) / 2) * (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _)
            (hcostI.const_mul _) (ae_of_all _ hpt)
      _ = ((1 : ℝ) / 2) * ∫ x, (cost p x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) := integral_const_mul _ _
      _ ≤ ((1 : ℝ) / 2) * Cops := by linarith
      _ ≤ Cmax := by linarith
  have hmain := power_lt_of_cert_region wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig cF hcF hF
    hα q hq hq1 B hBint hD hB hcert hL (C' := Cmax) le_rfl hDD (lazyDesign p hp) hle hM1
    (lazyStop p) hτm hτN hτ hφ hφa hlevel' hcost'
  simpa only [mixPower_lazy] using hmain

end MainB1

/-! ## 4. Minimal Straight-Line Program Model (`SLProg`) Refining `Q13.Prog` -/

/-- One operation in a straight-line program: arity `n`, weight `w`, function `f`, operands `args`. -/
structure SLOp where
  n : ℕ
  w : ℕ
  f : (Fin n → ℝ) → ℝ
  args : Fin n → Operand

/-- A minimal straight-line (non-branching, single-output) program over sample positions `T`:
* `reads` : fixed list of sample positions read (cost 1 each);
* `ops` : fixed sequence of operations (operation `j` can reference read registers `.rd r` and
 earlier results `.res i` with `i < j`);
* `dec` : decision rule applied to the final operation's output (or `0` if `ops` is empty).

Dead operations (operations whose output does not reach the final output) are allowed in `SLProg`
and eliminated automatically by `SLProg.prune` before applying Theorem B1. -/
structure SLProg (T : Type) where
  reads : List T
  ops : List SLOp
  dec : ℝ → ℝ

namespace SLProg

variable {T : Type}

/-- Tightened arity condition on a straight-line program (`1 ≤ w ∧ n ≤ w + 1`). -/
def WFSL (sl : SLProg T) : Prop :=
  ∀ o ∈ sl.ops, 1 ≤ o.w ∧ o.n ≤ o.w + 1

/-- Static cost of a straight-line program (reads + sum of operation weights). -/
def slCost (sl : SLProg T) : ℕ :=
  sl.reads.length + (sl.ops.map (·.w)).sum

/-- Static cost when the final decision rule `dec` is counted as a unary operation (weight 1)
whenever `ops` is nonempty, matching the RAM-operations analysis. -/
def slCostWithDec (sl : SLProg T) : ℕ :=
  sl.slCost + if sl.ops.isEmpty then 0 else 1

/-- Compile a list of straight-line operations into `Q13.Prog`, passing the final result (or `0`
if empty) to `cont`. -/
def compileOps : List SLOp → (ℝ → Prog T) → Prog T
  | [], cont => cont 0
  | [o], cont => Prog.op o.n o.w o.f o.args cont
  | o :: o' :: os, cont => Prog.op o.n o.w o.f o.args (fun _ => compileOps (o' :: os) cont)

/-- Prepend a fixed list of `Prog.read` instructions. -/
def compileReads : List T → Prog T → Prog T
  | [], p => p
  | t :: ts, p => Prog.read t (compileReads ts p)

/-- Embed a straight-line program into `Q13.Prog T` (decision folded into the last op's `halt`). -/
def toProg (sl : SLProg T) : Prog T :=
  compileReads sl.reads (compileOps sl.ops (fun v => Prog.halt (sl.dec v)))

/-- Embed a straight-line program into `Q13.Prog T` with the decision rule counted as a separate
unary operation (`n = 1, w = 1`) whenever `ops` is nonempty. -/
def toProgWithDec (sl : SLProg T) : Prog T :=
  if sl.ops.isEmpty then
    compileReads sl.reads (Prog.halt (sl.dec 0))
  else
    compileReads sl.reads
      (compileOps (sl.ops ++ [⟨1, 1, fun v => sl.dec (v 0), fun _ => .res (sl.ops.length - 1)⟩])
        (fun v => Prog.halt (id v)))

/-- Evaluate a list of straight-line operations on `(x, rds)`, extending `env`. -/
def evalOps (x : T → ℝ) (rds : List T) : List SLOp → List ℝ → List ℝ
  | [], env => env
  | o :: os, env =>
      let v := Prog.opv x rds env o.f o.args
      evalOps x rds os (env ++ [v])

lemma length_evalOps (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ), (evalOps x rds os env).length = env.length + os.length
  | [], _ => by simp [evalOps]
  | o :: os, env => by
      simp only [evalOps, List.length_cons]
      rw [length_evalOps]
      simp; omega

lemma evalOps_append (x : T → ℝ) (rds : List T) :
    ∀ (os₁ os₂ : List SLOp) (env : List ℝ),
      evalOps x rds (os₁ ++ os₂) env = evalOps x rds os₂ (evalOps x rds os₁ env)
  | [], _, _ => rfl
  | o :: os₁, os₂, env => by
      simp only [List.cons_append, evalOps]
      exact evalOps_append x rds os₁ os₂ _

lemma getD_evalOps_prefix (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ) (i : ℕ), i < env.length →
      (evalOps x rds os env).getD i 0 = env.getD i 0
  | [], _, _, _ => rfl
  | o :: os, env, i, hi => by
      simp only [evalOps]
      have h1 : i < (env ++ [Prog.opv x rds env o.f o.args]).length := by simp; omega
      rw [getD_evalOps_prefix x rds os _ i h1]
      simp [List.getD, List.getElem?_append_left hi]

lemma compileReads_out (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.out (compileReads ts p) x rds env = Prog.out p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.out, ih, List.append_assoc]

lemma compileReads_readList (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.readList (compileReads ts p) x rds env = ts ++ Prog.readList p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.readList, ih, List.append_assoc]

lemma compileReads_nops (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.nops (compileReads ts p) x rds env = Prog.nops p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.nops, ih, List.append_assoc]

lemma compileReads_opCount (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.opCount (compileReads ts p) x rds env = Prog.opCount p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.opCount, ih, List.append_assoc]

lemma compileReads_refs (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.refs (compileReads ts p) x rds env = Prog.refs p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.refs, ih, List.append_assoc]

lemma compileReads_resRefs (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.resRefs (compileReads ts p) x rds env = Prog.resRefs p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.resRefs, ih, List.append_assoc]

lemma compileReads_opNW (ts : List T) (p : Prog T) (x : T → ℝ) (rds : List T) (env : List ℝ) :
    Prog.opNW (compileReads ts p) x rds env = Prog.opNW p x (rds ++ ts) env := by
  induction ts generalizing rds with
  | nil => simp [compileReads]
  | cons t ts ih => simp [compileReads, Prog.opNW, ih, List.append_assoc]

lemma compileReads_wfsl (ts : List T) {p : Prog T} (hp : Prog.WFSL p) :
    Prog.WFSL (compileReads ts p) := by
  induction ts with
  | nil => exact hp
  | cons _ _ ih => exact ih

lemma compileOps_wfsl : ∀ (os : List SLOp) (cont : ℝ → Prog T),
    (∀ o ∈ os, 1 ≤ o.w ∧ o.n ≤ o.w + 1) → (∀ v, Prog.WFSL (cont v)) →
    Prog.WFSL (compileOps os cont)
  | [], cont, _, hc => hc 0
  | [o], cont, ho, hc =>
      let h := ho o (by simp)
      ⟨h.1, h.2, hc⟩
  | o :: o' :: os, cont, ho, hc =>
      let h := ho o (by simp)
      ⟨h.1, h.2, fun _ => compileOps_wfsl (o' :: os) cont (fun x hx => ho x (by simp [hx])) hc⟩

lemma compileOps_out_halt (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ), os ≠ [] →
      Prog.out (compileOps os (fun v => Prog.halt (dec v))) x rds env =
        dec ((evalOps x rds os env).getD (env.length + os.length - 1) 0)
  | [], _, h => absurd rfl h
  | [o], env, _ => by
      simp only [compileOps, Prog.out, evalOps, List.length_singleton]
      have hidx : env.length + 1 - 1 = env.length := by omega
      rw [hidx]
      simp [List.getD]
  | o :: o' :: os, env, _ => by
      simp only [compileOps, Prog.out, evalOps]
      rw [compileOps_out_halt dec x rds (o' :: os) _ (List.cons_ne_nil _ _)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      congr 2; omega

lemma compileOps_readList_halt (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ),
      Prog.readList (compileOps os (fun v => Prog.halt (dec v))) x rds env = []
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: o' :: os, _ => compileOps_readList_halt dec x rds (o' :: os) _

lemma compileOps_nops_halt (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ),
      Prog.nops (compileOps os (fun v => Prog.halt (dec v))) x rds env = (os.map (·.w)).sum
  | [], _ => rfl
  | [o], _ => by simp [compileOps, Prog.nops]
  | o :: o' :: os, env => by
      simp only [compileOps, Prog.nops, List.map_cons, List.sum_cons]
      rw [compileOps_nops_halt dec x rds (o' :: os)]
      simp

lemma compileOps_opCount_halt (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ),
      Prog.opCount (compileOps os (fun v => Prog.halt (dec v))) x rds env = os.length
  | [], _ => rfl
  | [_], _ => by simp [compileOps, Prog.opCount]
  | _ :: o' :: os, env => by
      simp only [compileOps, Prog.opCount]
      rw [compileOps_opCount_halt dec x rds (o' :: os)]
      simp; omega

lemma compileOps_opNW_halt (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ),
      Prog.opNW (compileOps os (fun v => Prog.halt (dec v))) x rds env =
        os.map (fun o => (o.n, o.w))
  | [], _ => rfl
  | [_], _ => by simp [compileOps, Prog.opNW]
  | _ :: o' :: os, env => by
      simp only [compileOps, Prog.opNW]
      rw [compileOps_opNW_halt dec x rds (o' :: os)]
      rfl

lemma compileOps_refs_indep (dec : ℝ → ℝ) (x x' : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env env' : List ℝ),
      Prog.refs (compileOps os (fun v => Prog.halt (dec v))) x rds env =
        Prog.refs (compileOps os (fun v => Prog.halt (dec v))) x' rds env'
  | [], _, _ => rfl
  | [_], _, _ => by simp [compileOps, Prog.refs]
  | _ :: o' :: os, _, _ => by
      simp only [compileOps, Prog.refs]
      rw [compileOps_refs_indep dec x x' rds (o' :: os)]

lemma compileOps_resRefs_eq (dec : ℝ → ℝ) (x : T → ℝ) (rds : List T) :
    ∀ (os : List SLOp) (env : List ℝ),
      Prog.resRefs (compileOps os (fun v => Prog.halt (dec v))) x rds env =
        (List.range os.length).flatMap (fun k =>
          match os[k]? with
          | some o => Prog.opResRefs (env.length + k) o.n o.args
          | none => [])
  | [], _ => by simp [compileOps, Prog.resRefs]
  | [o], env => by simp [compileOps, Prog.resRefs]
  | o :: o' :: os, env => by
      simp only [compileOps, Prog.resRefs]
      rw [compileOps_resRefs_eq dec x rds (o' :: os) (env ++ [Prog.opv x rds env o.f o.args])]
      conv_rhs =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getElem?_cons_zero, add_zero, List.getElem?_cons_succ, List.length_append,
        List.length_singleton]
      congr 1
      apply List.flatMap_congr
      intro k _
      have hlen : env.length + 1 + k = env.length + (k + 1) := by omega
      rw [hlen]

/-- Refinement: `toProg` preserves `WFSL` and hence satisfies Q13's `WF 2`. -/
theorem toProg_wfsl (sl : SLProg T) (h : sl.WFSL) : Prog.WFSL sl.toProg :=
  compileReads_wfsl sl.reads (compileOps_wfsl sl.ops _ h (fun _ => trivial))

theorem toProg_wf2 (sl : SLProg T) (h : sl.WFSL) : Prog.WF 2 sl.toProg :=
  (toProg_wfsl sl h).toWF2

theorem toProgWithDec_wfsl (sl : SLProg T) (h : sl.WFSL) : Prog.WFSL sl.toProgWithDec := by
  unfold toProgWithDec
  split_ifs
  · exact compileReads_wfsl sl.reads trivial
  · apply compileReads_wfsl
    apply compileOps_wfsl
    · intro o ho
      simp only [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | rfl
      · exact h o ho
      · simp
    · intro _; trivial

theorem toProgWithDec_wf2 (sl : SLProg T) (h : sl.WFSL) : Prog.WF 2 sl.toProgWithDec :=
  (toProgWithDec_wfsl sl h).toWF2

theorem toProg_cost (sl : SLProg T) (x : T → ℝ) :
    Prog.cost sl.toProg x = sl.slCost := by
  unfold Prog.cost toProg slCost
  rw [compileReads_readList, compileOps_readList_halt, List.append_nil,
    compileReads_nops, compileOps_nops_halt]

theorem toProgWithDec_cost (sl : SLProg T) (x : T → ℝ) :
    Prog.cost sl.toProgWithDec x = sl.slCostWithDec := by
  unfold Prog.cost toProgWithDec slCostWithDec slCost
  split_ifs with h
  · rw [compileReads_readList, compileReads_nops]
    simp [Prog.readList, Prog.nops, List.isEmpty_iff.mp h]
  · rw [compileReads_readList, compileOps_readList_halt, List.append_nil,
      compileReads_nops, compileOps_nops_halt]
    simp [add_assoc]

theorem toProgWithDec_out (sl : SLProg T) (x : T → ℝ) :
    Prog.out sl.toProgWithDec x [] [] = Prog.out sl.toProg x [] [] := by
  unfold toProgWithDec toProg
  split_ifs with h
  · rw [List.isEmpty_iff.mp h]
    simp [compileOps]
  · have hne : sl.ops ≠ [] := by simpa [List.isEmpty_iff] using h
    rw [compileReads_out, compileReads_out, List.nil_append]
    rw [compileOps_out_halt id x sl.reads _ [] (by simp)]
    rw [compileOps_out_halt sl.dec x sl.reads sl.ops [] hne]
    simp only [id, List.length_nil, zero_add, List.length_append, List.length_singleton]
    have hidx : sl.ops.length + 1 - 1 = sl.ops.length := by omega
    rw [hidx, evalOps_append]
    simp only [evalOps, Prog.opv, Prog.opdVal]
    have hlen : (evalOps x sl.reads sl.ops []).length = sl.ops.length := by
      simpa using length_evalOps x sl.reads sl.ops []
    rw [← hlen]
    simp [List.getD]

/-- Straight-line programs have data-independent `used` lists, hence satisfy `Prog.MeasProg`
automatically (no measurability assumption needed on the read order). -/
theorem toProg_measProg [DecidableEq T] (sl : SLProg T) : Prog.MeasProg sl.toProg := by
  intro l
  have hconst : ∀ x : T → ℝ, Prog.used sl.toProg x = Prog.used sl.toProg (fun _ => 0) := by
    intro x
    unfold Prog.used Prog.foA toProg
    rw [compileReads_refs, compileReads_refs, List.nil_append]
    rw [compileOps_refs_indep sl.dec x (fun _ => 0) sl.reads sl.ops [] []]
  have heq : {x : T → ℝ | Prog.used sl.toProg x = l} =
      if Prog.used sl.toProg (fun _ => 0) = l then Set.univ else ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, hconst x]
    split_ifs with h <;> simp [h]
  rw [heq]
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

theorem toProgWithDec_measProg [DecidableEq T] (sl : SLProg T) :
    Prog.MeasProg sl.toProgWithDec := by
  intro l
  have hconst : ∀ x : T → ℝ,
      Prog.used sl.toProgWithDec x = Prog.used sl.toProgWithDec (fun _ => 0) := by
    intro x
    unfold Prog.used Prog.foA toProgWithDec
    split_ifs
    · simp [compileReads_refs, Prog.refs]
    · rw [compileReads_refs, compileReads_refs, List.nil_append]
      rw [compileOps_refs_indep id x (fun _ => 0) sl.reads _ [] []]
  have heq : {x : T → ℝ | Prog.used sl.toProgWithDec x = l} =
      if Prog.used sl.toProgWithDec (fun _ => 0) = l then Set.univ else ∅ := by
    ext x
    rw [Set.mem_ofPred_eq, hconst x]
    split_ifs with h <;> simp [h]
  rw [heq]
  split_ifs
  · exact MeasurableSet.univ
  · exact MeasurableSet.empty

/-! ### Dead-operation pruning for `SLProg` -/

/-- Earlier operation indices directly referenced by operation `o` when located at step `idx`. -/
def opDeps (idx : ℕ) (o : SLOp) : Finset ℕ :=
  (Prog.opResRefs idx o.n o.args).toFinset

lemma mem_opDeps_lt (idx : ℕ) (o : SLOp) {a : ℕ} (ha : a ∈ opDeps idx o) : a < idx := by
  have hmem : a ∈ Prog.opResRefs idx o.n o.args := List.mem_toFinset.mp ha
  obtain ⟨i, hi⟩ := mem_catFin _ _ _ hmem
  cases ho : o.args i with
  | rd _ => simp [Prog.opdRes, ho] at hi
  | cst _ => simp [Prog.opdRes, ho] at hi
  | res k =>
      simp only [Prog.opdRes, ho] at hi
      split_ifs at hi with hk
      · simp only [List.mem_singleton] at hi
        subst hi; exact hk
      · simp at hi

lemma mem_opDeps_of_res (idx : ℕ) (o : SLOp) (i : Fin o.n) {k : ℕ}
    (harg : o.args i = .res k) (hk : k < idx) : k ∈ opDeps idx o := by
  rw [opDeps, List.mem_toFinset]
  apply mem_catFin_of o.n _ i
  simp [Prog.opdRes, harg, hk]

/-- Backward reachability from `acc` through operations `0, ..., j - 1`. -/
def backwardLive (ops : List SLOp) : ℕ → Finset ℕ → Finset ℕ
  | 0, acc => acc
  | j + 1, acc =>
      let acc' :=
        if j ∈ acc then
          match ops[j]? with
          | some o => acc ∪ opDeps j o
          | none => acc
        else acc
      backwardLive ops j acc'

lemma subset_backwardLive (ops : List SLOp) :
    ∀ (j : ℕ) (acc : Finset ℕ), acc ⊆ backwardLive ops j acc
  | 0, _ => Finset.Subset.refl _
  | j + 1, acc => by
      dsimp only [backwardLive]
      refine Finset.Subset.trans ?_ (subset_backwardLive ops j _)
      split_ifs
      · cases ops[j]? with
        | none => exact Finset.Subset.refl _
        | some o => exact Finset.subset_union_left
      · exact Finset.Subset.refl _

lemma mem_backwardLive_of_ge (ops : List SLOp) :
    ∀ (j : ℕ) (acc : Finset ℕ) (r : ℕ), j ≤ r →
      (r ∈ backwardLive ops j acc ↔ r ∈ acc)
  | 0, _, _, _ => Iff.rfl
  | j + 1, acc, r, hr => by
      dsimp only [backwardLive]
      rw [mem_backwardLive_of_ge ops j _ r (by omega)]
      split_ifs
      · cases h : ops[j]? with
        | none => rfl
        | some o =>
            simp only [Finset.mem_union]
            refine ⟨fun h' => h'.resolve_right (fun hd => ?_), Or.inl⟩
            have := mem_opDeps_lt j o hd
            omega
      · rfl

lemma backwardLive_lt (ops : List SLOp) :
    ∀ (j : ℕ) (acc : Finset ℕ) (bound : ℕ),
      j ≤ bound → (∀ a ∈ acc, a < bound) →
      ∀ a ∈ backwardLive ops j acc, a < bound
  | 0, _, _, _, hacc, a, ha => hacc a ha
  | j + 1, acc, bound, hj, hacc, a, ha => by
      dsimp only [backwardLive] at ha
      apply backwardLive_lt ops j _ bound (by omega) ?_ a ha
      intro x hx
      split_ifs at hx
      · cases h : ops[j]? with
        | none => rw [h] at hx; exact hacc x hx
        | some o =>
            rw [h, Finset.mem_union] at hx
            rcases hx with hx | hx
            · exact hacc x hx
            · have := mem_opDeps_lt j o hx
              omega
      · exact hacc x hx

lemma backwardLive_closed (ops : List SLOp) :
    ∀ (j : ℕ) (acc : Finset ℕ) (b : ℕ) (o : SLOp),
      b < j → b ∈ backwardLive ops j acc → ops[b]? = some o →
      opDeps b o ⊆ backwardLive ops j acc
  | 0, _, _, _, hb, _, _ => by omega
  | j + 1, acc, b, o, hb, hmem, hget => by
      dsimp only [backwardLive] at hmem ⊢
      by_cases hbj : b < j
      · exact backwardLive_closed ops j _ b o hbj hmem hget
      · have hbe : b = j := by omega
        subst hbe
        have hbin : b ∈ (if b ∈ acc then
            match ops[b]? with
            | some o' => acc ∪ opDeps b o'
            | none => acc
          else acc) := (mem_backwardLive_of_ge ops b _ b le_rfl).mp hmem
        have hbacc : b ∈ acc := by
          split_ifs at hbin with hba
          · exact hba
          · exact hbin
        refine Finset.Subset.trans ?_ (subset_backwardLive ops b _)
        simp only [hbacc, ↓reduceIte, hget]
        exact Finset.subset_union_right

lemma backwardLive_has_parent (ops : List SLOp) :
    ∀ (j : ℕ) (acc : Finset ℕ) (a : ℕ),
      a ∈ backwardLive ops j acc →
      a ∈ acc ∨ ∃ b ∈ backwardLive ops j acc, ∃ o : SLOp,
        b < j ∧ a < b ∧ ops[b]? = some o ∧ a ∈ opDeps b o
  | 0, _, _, ha => Or.inl ha
  | j + 1, acc, a, ha => by
      dsimp only [backwardLive] at ha ⊢
      rcases backwardLive_has_parent ops j _ a ha with h | ⟨b, hb, o, hbj, hab, hget, hdep⟩
      · split_ifs at h with hj
        · cases hgetj : ops[j]? with
          | none => rw [hgetj] at h; exact Or.inl h
          | some oj =>
              rw [hgetj, Finset.mem_union] at h
              rcases h with h | h
              · exact Or.inl h
              · right
                refine ⟨j, ?_, oj, Nat.lt_succ_self j, mem_opDeps_lt j oj h, hgetj, h⟩
                apply subset_backwardLive ops j
                simp only [hj, ↓reduceIte]
                exact Finset.mem_union_left _ hj
        · exact Or.inl h
      · exact Or.inr ⟨b, hb, o, by omega, hab, hget, hdep⟩

/-- Live operation indices of `ops` reachable from the final output `ops.length - 1`. -/
def liveSet (ops : List SLOp) : Finset ℕ :=
  if ops.isEmpty then ∅ else backwardLive ops ops.length {ops.length - 1}

/-- Compressed index of `i` among the live operations `L`. -/
def remapIdx (L : Finset ℕ) (i : ℕ) : ℕ :=
  (L.filter (· < i)).card

lemma remapIdx_strictMono {L : Finset ℕ} {a b : ℕ} (ha : a ∈ L) (hab : a < b) :
    remapIdx L a < remapIdx L b := by
  unfold remapIdx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hab⟩
  · have hmem : a ∈ L.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at hmem
    simp at hmem

lemma remapIdx_injOn (L : Finset ℕ) : Set.InjOn (remapIdx L) (L : Set ℕ) := by
  intro a ha b hb heq
  rcases lt_trichotomy a b with h | h | h
  · exact absurd heq (ne_of_lt (remapIdx_strictMono ha h))
  · exact h
  · exact absurd heq.symm (ne_of_lt (remapIdx_strictMono hb h))

/-- Remap one operand of operation `origIdx` to compressed indices in `L`. -/
def remapOpd (L : Finset ℕ) (origIdx : ℕ) : Operand → Operand
  | .rd r => .rd r
  | .res i => if i < origIdx then .res (remapIdx L i) else .cst 0
  | .cst c => .cst c

/-- Remap one operation at original index `origIdx` to compressed indices in `L`. -/
def remapOp (L : Finset ℕ) (origIdx : ℕ) (o : SLOp) : SLOp :=
  ⟨o.n, o.w, o.f, fun i => remapOpd L origIdx (o.args i)⟩

/-- Pruned operation prefix keeping only operations `j < k` that belong to `L`. -/
def prunePrefix (ops : List SLOp) (L : Finset ℕ) : ℕ → List SLOp
  | 0 => []
  | k + 1 =>
      prunePrefix ops L k ++
        if k ∈ L then
          match ops[k]? with
          | some o => [remapOp L k o]
          | none => []
        else []

/-- Dead-operation pruning of a straight-line program. -/
def prune (sl : SLProg T) : SLProg T :=
  ⟨sl.reads, prunePrefix sl.ops (liveSet sl.ops) sl.ops.length, sl.dec⟩

lemma length_prunePrefix (ops : List SLOp) (L : Finset ℕ) :
    ∀ k, k ≤ ops.length → (prunePrefix ops L k).length = (L.filter (· < k)).card
  | 0, _ => by simp [prunePrefix]
  | k + 1, hk => by
      simp only [prunePrefix, List.length_append]
      rw [length_prunePrefix ops L k (by omega)]
      by_cases hmem : k ∈ L
      · have hlt : k < ops.length := by omega
        have hsome : ops[k]? = some ops[k] := List.getElem?_eq_getElem hlt
        simp only [hmem, ↓reduceIte, hsome, List.length_singleton]
        have hfilt : L.filter (· < k + 1) = insert k (L.filter (· < k)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hxk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hxk with h | rfl
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl rfl
          · rintro (hxk | ⟨hx, hxk⟩)
            · subst hxk; exact ⟨hmem, Nat.lt_succ_self _⟩
            · exact ⟨hx, by omega⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp)]
      · simp only [hmem, ↓reduceIte, List.length_nil, add_zero]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hxk⟩
          exact ⟨hx, by omega⟩
        · rintro ⟨hx, hxk⟩
          refine ⟨hx, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hxk with h | rfl
          · exact h
          · exact absurd hx hmem

lemma prunePrefix_getElem? (ops : List SLOp) (L : Finset ℕ) :
    ∀ k, k ≤ ops.length → ∀ b, b < k → b ∈ L →
      ∀ o, ops[b]? = some o →
        (prunePrefix ops L k)[remapIdx L b]? = some (remapOp L b o)
  | 0, _, _, hb, _, _, _ => by omega
  | k + 1, hk, b, hb, hbL, o, ho => by
      simp only [prunePrefix]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbk | rfl
      · have hlt : remapIdx L b < (prunePrefix ops L k).length := by
          rw [length_prunePrefix ops L k (by omega)]
          exact remapIdx_strictMono hbL hbk
        rw [List.getElem?_append_left hlt]
        exact prunePrefix_getElem? ops L k (by omega) b hbk hbL o ho
      · have heq : (prunePrefix ops L b).length = remapIdx L b :=
          length_prunePrefix ops L b (by omega)
        rw [List.getElem?_append_right (le_of_eq heq), heq, Nat.sub_self]
        simp only [hbL, ↓reduceIte, ho]
        rfl

lemma prunePrefix_wfsl (ops : List SLOp) (L : Finset ℕ)
    (h : ∀ o ∈ ops, 1 ≤ o.w ∧ o.n ≤ o.w + 1) :
    ∀ k o, o ∈ prunePrefix ops L k → 1 ≤ o.w ∧ o.n ≤ o.w + 1
  | 0, _, ho => by simp [prunePrefix] at ho
  | k + 1, o, ho => by
      simp only [prunePrefix, List.mem_append] at ho
      rcases ho with ho | ho
      · exact prunePrefix_wfsl ops L h k o ho
      · split_ifs at ho
        · cases hget : ops[k]? with
          | none => rw [hget] at ho; simp at ho
          | some ok =>
              rw [hget, List.mem_singleton] at ho
              subst ho
              exact h ok (List.mem_of_getElem? hget)
        · simp at ho

lemma sum_weight_prunePrefix_le (ops : List SLOp) (L : Finset ℕ) :
    ∀ k, k ≤ ops.length →
      ((prunePrefix ops L k).map (·.w)).sum ≤ ((ops.take k).map (·.w)).sum
  | 0, _ => by simp [prunePrefix]
  | k + 1, hk => by
      have hlt : k < ops.length := by omega
      have htake : ops.take (k + 1) = ops.take k ++ [ops[k]] := List.take_succ_eq_append_getElem hlt
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [prunePrefix, List.map_append, List.sum_append]
      have ih := sum_weight_prunePrefix_le ops L k (by omega)
      split_ifs
      · rw [List.getElem?_eq_getElem hlt]
        simp only [List.map_singleton, List.sum_singleton, remapOp]
        omega
      · simp only [List.map_nil, List.sum_nil, add_zero]
        omega

private lemma evalOps_prunePrefix (ops : List SLOp) (L : Finset ℕ)
    (hclosed : ∀ b < ops.length, b ∈ L → ∀ o, ops[b]? = some o → opDeps b o ⊆ L)
    (x : T → ℝ) (rds : List T) :
    ∀ k, k ≤ ops.length →
      ∀ i < k, i ∈ L →
        (evalOps x rds (prunePrefix ops L k) []).getD (remapIdx L i) 0 =
          (evalOps x rds (ops.take k) []).getD i 0
  | 0, _, _, hi, _ => by omega
  | k + 1, hk, i, hi, hiL => by
      have hlt : k < ops.length := by omega
      have htake : ops.take (k + 1) = ops.take k ++ [ops[k]] := List.take_succ_eq_append_getElem hlt
      rw [htake, evalOps_append]
      simp only [prunePrefix, evalOps_append]
      set envF := evalOps x rds (ops.take k) []
      set envP := evalOps x rds (prunePrefix ops L k) []
      have hlenF : envF.length = k := by
        rw [length_evalOps, List.length_nil, zero_add, List.length_take_of_le (by omega)]
      have hlenP : envP.length = remapIdx L k := by
        rw [length_evalOps, List.length_nil, zero_add, length_prunePrefix ops L k (by omega)]
        rfl
      have ih := evalOps_prunePrefix ops L hclosed x rds k (by omega)
      by_cases hkL : k ∈ L
      · simp only [hkL, ↓reduceIte, List.getElem?_eq_getElem hlt]
        have hv : Prog.opv x rds envP (remapOp L k ops[k]).f (remapOp L k ops[k]).args =
            Prog.opv x rds envF ops[k].f ops[k].args := by
          unfold Prog.opv remapOp
          congr 1
          funext r
          dsimp only
          cases harg : ops[k].args r with
          | rd q => simp [remapOpd, Prog.opdVal]
          | cst c => simp [remapOpd, Prog.opdVal]
          | res a =>
              simp only [remapOpd]
              split_ifs with ha
              · have haL : a ∈ L :=
                  hclosed k hlt hkL ops[k] (List.getElem?_eq_getElem hlt)
                    (mem_opDeps_of_res k ops[k] r harg ha)
                exact ih a ha haL
              · simp only [Prog.opdVal, List.getD]
                rw [List.getElem?_eq_none (by omega)]
                rfl
        simp only [evalOps, hv]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · have hidxP : remapIdx L i < envP.length := by
            rw [hlenP]; exact remapIdx_strictMono hiL hik
          have hidxF : i < envF.length := by omega
          simp only [List.getD, List.getElem?_append_left hidxP, List.getElem?_append_left hidxF]
          exact ih i hik hiL
        · have hgetF : (envF ++ [Prog.opv x rds envF ops[i].f ops[i].args])[i]? =
              some (Prog.opv x rds envF ops[i].f ops[i].args) := by
            rw [List.getElem?_append_right (by omega), hlenF, Nat.sub_self]
            rfl
          simp only [List.getD, ← hlenP, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero, hgetF]
      · simp only [hkL, ↓reduceIte, evalOps]
        have hik : i < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact h
          · exact absurd hiL hkL
        have hidxF : i < envF.length := by omega
        simp only [List.getD, List.getElem?_append_left hidxF]
        exact ih i hik hiL

lemma liveSet_subset (ops : List SLOp) : ∀ a ∈ liveSet ops, a < ops.length := by
  intro a ha
  unfold liveSet at ha
  split_ifs at ha with h
  · simp at ha
  · have hne : ops ≠ [] := by simpa [List.isEmpty_iff] using h
    have hpos : 0 < ops.length := List.length_pos_iff.mpr hne
    exact backwardLive_lt ops ops.length {ops.length - 1} ops.length le_rfl
      (fun x hx => by simp at hx; omega) a ha

lemma liveSet_closed (ops : List SLOp) (b : ℕ) (hb : b < ops.length) (hbL : b ∈ liveSet ops)
    (o : SLOp) (ho : ops[b]? = some o) : opDeps b o ⊆ liveSet ops := by
  unfold liveSet at hbL ⊢
  split_ifs at hbL ⊢ with h
  · simp at hbL
  · exact backwardLive_closed ops ops.length {ops.length - 1} b o hb hbL ho

lemma prune_wfsl (sl : SLProg T) (h : sl.WFSL) : sl.prune.WFSL :=
  prunePrefix_wfsl sl.ops (liveSet sl.ops) h sl.ops.length

lemma prune_slCost_le (sl : SLProg T) : sl.prune.slCost ≤ sl.slCost := by
  unfold slCost prune
  dsimp only
  have h := sum_weight_prunePrefix_le sl.ops (liveSet sl.ops) sl.ops.length le_rfl
  rw [List.take_length] at h
  omega

lemma prune_ops_length (sl : SLProg T) : sl.prune.ops.length = (liveSet sl.ops).card := by
  unfold prune
  rw [length_prunePrefix sl.ops (liveSet sl.ops) sl.ops.length le_rfl]
  congr 1
  ext a
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact liveSet_subset sl.ops a

lemma prune_ops_isEmpty (sl : SLProg T) : sl.prune.ops.isEmpty = sl.ops.isEmpty := by
  cases h : sl.ops.isEmpty
  · have hne : sl.ops ≠ [] := by simpa [List.isEmpty_iff] using h
    have hpos : 0 < sl.ops.length := List.length_pos_iff.mpr hne
    have hlast : sl.ops.length - 1 ∈ liveSet sl.ops := by
      unfold liveSet
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact subset_backwardLive sl.ops sl.ops.length _ (Finset.mem_singleton_self _)
    have hcard : 0 < sl.prune.ops.length := by
      rw [prune_ops_length]
      exact Finset.card_pos.mpr ⟨_, hlast⟩
    simp [List.ne_nil_of_length_pos hcard]
  · have he : sl.ops = [] := List.isEmpty_iff.mp h
    simp [prune, he, prunePrefix]

lemma prune_slCostWithDec_le (sl : SLProg T) : sl.prune.slCostWithDec ≤ sl.slCostWithDec := by
  unfold slCostWithDec
  rw [prune_ops_isEmpty]
  have := prune_slCost_le sl
  omega

/-- Pruning preserves the program output identically on every data vector `x`. -/
theorem prune_out (sl : SLProg T) (x : T → ℝ) :
    Prog.out sl.prune.toProg x [] [] = Prog.out sl.toProg x [] [] := by
  by_cases hempty : sl.ops = []
  · simp [prune, toProg, hempty, prunePrefix]
  · have hpos : 0 < sl.ops.length := List.length_pos_iff.mpr hempty
    have hneP : sl.prune.ops ≠ [] := by
      intro h
      have he := prune_ops_isEmpty sl
      simp [h, hempty] at he
    unfold toProg
    have hreads : sl.prune.reads = sl.reads := rfl
    have hdec : sl.prune.dec = sl.dec := rfl
    rw [hreads, hdec]
    rw [compileReads_out, compileReads_out, List.nil_append]
    rw [compileOps_out_halt sl.dec x sl.reads sl.prune.ops [] hneP]
    rw [compileOps_out_halt sl.dec x sl.reads sl.ops [] hempty]
    simp only [List.length_nil, zero_add]
    have hlastL : sl.ops.length - 1 ∈ liveSet sl.ops := by
      unfold liveSet
      simp only [List.isEmpty_iff, hempty, ↓reduceIte]
      exact subset_backwardLive sl.ops sl.ops.length _ (Finset.mem_singleton_self _)
    have hlastIdx : remapIdx (liveSet sl.ops) (sl.ops.length - 1) = sl.prune.ops.length - 1 := by
      rw [prune_ops_length]
      unfold remapIdx
      have hfilt : (liveSet sl.ops).filter (· < sl.ops.length - 1) =
          (liveSet sl.ops).erase (sl.ops.length - 1) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨ha, hlt⟩; exact ⟨by omega, ha⟩
        · rintro ⟨hne, ha⟩
          have hlt := liveSet_subset sl.ops a ha
          exact ⟨ha, by omega⟩
      rw [hfilt, Finset.card_erase_of_mem hlastL]
    rw [← hlastIdx]
    have heval := evalOps_prunePrefix sl.ops (liveSet sl.ops) (liveSet_closed sl.ops)
      x sl.reads sl.ops.length le_rfl (sl.ops.length - 1) (by omega) hlastL
    rw [List.take_length] at heval
    exact congrArg sl.dec heval

private lemma remapIdx_mem_resRefs_prune (sl : SLProg T) (x : T → ℝ)
    (a : ℕ) (haL : a ∈ liveSet sl.ops) (hane : a ≠ sl.ops.length - 1) :
    remapIdx (liveSet sl.ops) a ∈
      Prog.resRefs (compileOps sl.prune.ops (fun v => Prog.halt (sl.dec v))) x sl.reads [] := by
  have hne : sl.ops ≠ [] := by
    intro h; simp [liveSet, h] at haL
  have hL : liveSet sl.ops = backwardLive sl.ops sl.ops.length {sl.ops.length - 1} := by
    unfold liveSet; simp only [List.isEmpty_iff, hne, ↓reduceIte]
  rw [hL] at haL
  rcases backwardLive_has_parent sl.ops sl.ops.length {sl.ops.length - 1} a haL with h | h
  · simp at h; exact absurd h hane
  · obtain ⟨b, hbL, ob, hblt, hab, hgetb, hdep⟩ := h
    rw [← hL] at hbL
    rw [compileOps_resRefs_eq sl.dec x sl.reads sl.prune.ops []]
    simp only [List.length_nil, zero_add, List.mem_flatMap, List.mem_range]
    refine ⟨remapIdx (liveSet sl.ops) b, ?_, ?_⟩
    · rw [prune_ops_length]
      have hsub : (liveSet sl.ops).filter (· < b) ⊂ liveSet sl.ops := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hb' : b ∈ (liveSet sl.ops).filter (· < b) := by rw [heq]; exact hbL
        simp at hb'
      exact Finset.card_lt_card hsub
    · have hpget : sl.prune.ops[remapIdx (liveSet sl.ops) b]? =
          some (remapOp (liveSet sl.ops) b ob) :=
        prunePrefix_getElem? sl.ops (liveSet sl.ops) sl.ops.length le_rfl b hblt hbL ob hgetb
      rw [hpget]
      have haL' : a ∈ liveSet sl.ops := by rw [hL]; exact haL
      have hmem : a ∈ Prog.opResRefs b ob.n ob.args := List.mem_toFinset.mp hdep
      obtain ⟨i, hi⟩ := mem_catFin _ _ _ hmem
      cases harg : ob.args i with
      | rd _ => simp [Prog.opdRes, harg] at hi
      | cst _ => simp [Prog.opdRes, harg] at hi
      | res k =>
          simp only [Prog.opdRes, harg] at hi
          split_ifs at hi with hk
          · simp only [List.mem_singleton] at hi
            subst hi
            apply mem_catFin_of ob.n _ i
            have hlt' : remapIdx (liveSet sl.ops) a < remapIdx (liveSet sl.ops) b :=
              remapIdx_strictMono haL' hab
            simp [remapOp, remapOpd, harg, hk, Prog.opdRes, hlt']
          · simp at hi

/-- After dead-operation pruning, a straight-line program has at most `1` sink on every path. -/
theorem prune_sinks_le_one (sl : SLProg T) (x : T → ℝ) :
    Prog.sinks sl.prune.toProg x ≤ 1 := by
  by_cases hempty : sl.ops = []
  · unfold Prog.sinks Prog.sinkSet toProg prune
    dsimp only
    rw [hempty]
    simp only [List.length_nil, prunePrefix, compileOps, compileReads_opCount, Prog.opCount,
      Finset.range_zero, Finset.empty_sdiff, Finset.card_empty]
    omega
  · have hlastL : sl.ops.length - 1 ∈ liveSet sl.ops := by
      unfold liveSet
      simp only [List.isEmpty_iff, hempty, ↓reduceIte]
      exact subset_backwardLive sl.ops sl.ops.length _ (Finset.mem_singleton_self _)
    have hsub : ((liveSet sl.ops).erase (sl.ops.length - 1)).image (remapIdx (liveSet sl.ops)) ⊆
        Prog.usedRes sl.prune.toProg x := by
      intro idx hidx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hidx
      obtain ⟨hane, haL⟩ := Finset.mem_erase.mp ha
      unfold Prog.usedRes toProg
      rw [List.mem_toFinset, compileReads_resRefs, List.nil_append]
      exact remapIdx_mem_resRefs_prune sl x a haL hane
    have hcard_img :
        (((liveSet sl.ops).erase (sl.ops.length - 1)).image (remapIdx (liveSet sl.ops))).card =
          (liveSet sl.ops).card - 1 := by
      rw [Finset.card_image_of_injOn
        ((remapIdx_injOn (liveSet sl.ops)).mono (by intro a ha; exact (Finset.mem_erase.mp ha).2)),
        Finset.card_erase_of_mem hlastL]
    have hle : (liveSet sl.ops).card - 1 ≤ (Prog.usedRes sl.prune.toProg x).card := by
      rw [← hcard_img]; exact Finset.card_le_card hsub
    have hopc : Prog.opCount sl.prune.toProg x [] [] = (liveSet sl.ops).card := by
      unfold toProg
      rw [compileReads_opCount, List.nil_append, compileOps_opCount_halt, prune_ops_length]
    have hadd := Prog.card_usedRes_add_sinks sl.prune.toProg x
    omega

/-- After dead-operation pruning, `toProgWithDec` has only unary sinks (`UnarySinks`), so its
exact `2.0` bound holds with zero additive slack. -/
theorem prune_toProgWithDec_unarySinks (sl : SLProg T) (x : T → ℝ) :
    Prog.UnarySinks sl.prune.toProgWithDec x := by
  intro j hj n w hnw
  unfold toProgWithDec at hj hnw
  split_ifs at hj hnw with hempty
  · simp [Prog.sinkSet, compileReads_opCount, Prog.opCount] at hj
  · have hne : sl.ops ≠ [] := by
      rw [prune_ops_isEmpty] at hempty
      simpa [List.isEmpty_iff] using hempty
    have hlastL : sl.ops.length - 1 ∈ liveSet sl.ops := by
      unfold liveSet
      simp only [List.isEmpty_iff, hne, ↓reduceIte]
      exact subset_backwardLive sl.ops sl.ops.length _ (Finset.mem_singleton_self _)
    set P := compileReads sl.prune.reads
      (compileOps (sl.prune.ops ++
        [⟨1, 1, fun v => sl.prune.dec (v 0), fun _ => .res (sl.prune.ops.length - 1)⟩])
        (fun v => Prog.halt (id v)))
    have hlen : Prog.opCount P x [] [] = sl.prune.ops.length + 1 := by
      simp only [P, compileReads_opCount, List.nil_append, compileOps_opCount_halt,
        List.length_append, List.length_singleton]
    have hj_lt : j < sl.prune.ops.length + 1 := by
      have := (Finset.mem_sdiff.mp hj).1
      rw [Finset.mem_range, hlen] at this
      exact this
    have hj_not : j ∉ Prog.usedRes P x := (Finset.mem_sdiff.mp hj).2
    have hres : ∀ idx < sl.prune.ops.length, idx ∈ Prog.usedRes P x := by
      intro idx hidx
      unfold Prog.usedRes
      rw [List.mem_toFinset]
      simp only [P, compileReads_resRefs, List.nil_append]
      rw [compileOps_resRefs_eq id x sl.prune.reads _ []]
      simp only [List.length_nil, zero_add, List.mem_flatMap, List.mem_range]
      by_cases hlast : idx = sl.prune.ops.length - 1
      · refine ⟨sl.prune.ops.length, by simp, ?_⟩
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        have hpos : 0 < sl.prune.ops.length := by omega
        have hlt : sl.prune.ops.length - 1 < sl.prune.ops.length := by omega
        subst hlast
        apply mem_catFin_of 1 _ 0
        simp [Prog.opdRes, hlt]
      · -- idx < sl.prune.ops.length - 1: idx is in the image of remapIdx on liveSet \ {last}
        have hcard_lt : idx < (liveSet sl.ops).card - 1 := by
          rw [← prune_ops_length]; omega
        -- Find a ∈ (liveSet sl.ops).erase (sl.ops.length - 1) with remapIdx a = idx
        have hbij : ((liveSet sl.ops).erase (sl.ops.length - 1)).image (remapIdx (liveSet sl.ops)) =
            Finset.range ((liveSet sl.ops).card - 1) := by
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨hane, haL⟩ := Finset.mem_erase.mp ha
            rw [Finset.mem_range]
            have halt : a < sl.ops.length - 1 := by
              have := liveSet_subset sl.ops a haL; omega
            have hlt' : remapIdx (liveSet sl.ops) a < remapIdx (liveSet sl.ops) (sl.ops.length - 1) :=
              remapIdx_strictMono haL halt
            have hlastIdx : remapIdx (liveSet sl.ops) (sl.ops.length - 1) = (liveSet sl.ops).card - 1 := by
              unfold remapIdx
              have hfilt : (liveSet sl.ops).filter (· < sl.ops.length - 1) =
                  (liveSet sl.ops).erase (sl.ops.length - 1) := by
                ext z
                simp only [Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨hz, hzl⟩; exact ⟨by omega, hz⟩
                · rintro ⟨hzne, hz⟩
                  have := liveSet_subset sl.ops z hz
                  exact ⟨hz, by omega⟩
              rw [hfilt, Finset.card_erase_of_mem hlastL]
            omega
          · rw [Finset.card_range, Finset.card_image_of_injOn
              ((remapIdx_injOn (liveSet sl.ops)).mono
                (by intro a ha; exact (Finset.mem_erase.mp ha).2)),
              Finset.card_erase_of_mem hlastL]
        have hmem_img : idx ∈ ((liveSet sl.ops).erase (sl.ops.length - 1)).image
            (remapIdx (liveSet sl.ops)) := by
          rw [hbij, Finset.mem_range]; exact hcard_lt
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem_img
        obtain ⟨hane, haL⟩ := Finset.mem_erase.mp ha
        have hm := remapIdx_mem_resRefs_prune sl x a haL hane
        rw [compileOps_resRefs_eq sl.dec x sl.reads sl.prune.ops []] at hm
        simp only [List.length_nil, zero_add, List.mem_flatMap, List.mem_range] at hm
        obtain ⟨k, hk, hmk⟩ := hm
        refine ⟨k, by simp; omega, ?_⟩
        rw [List.getElem?_append_left hk]
        exact hmk
    have hj_eq : j = sl.prune.ops.length := by
      by_contra hne'
      exact hj_not (hres j (by omega))
    subst hj_eq
    simp only [P, compileReads_opNW, List.nil_append, compileOps_opNW_halt, List.map_append,
      List.map_singleton] at hnw
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
      List.getElem?_cons_zero] at hnw
    cases hnw
    exact le_rfl

/-! ### Theorem B1 for `SLProg T` (exact `ops_power_lt` conclusion form) -/

section MainSL

open GWCeiling.Q10 GWCeiling.Q11 GWCeiling.Q12

variable [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
variable {Θ : Type*} [Fintype Θ] {d : ℕ}

/-- **Theorem B1 for explicit straight-line programs (`SLProg T`, decision folded into last op).**
Dead operations are pruned automatically; no `MeasProg` or `Integrable` hypothesis is needed.
With `sl.slCost + 1 ≤ 2 * Cmax`, population power is `< β` at every depth `D' ≥ D`. -/
theorem sl_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (sl : SLProg T) (hWF : sl.WFSL)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => Prog.out sl.toProg x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((Prog.lazyDesign sl.prune.toProg (toProg_measProg sl.prune)).pos k z) i *
      W j θ ((Prog.lazyDesign sl.prune.toProg (toProg_measProg sl.prune)).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, Prog.out sl.toProg x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (hbudget : (sl.slCost : ℝ) + 1 ≤ 2 * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower sl.toProg wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  have houtP : TauCeti.IsStatisticalTest (fun x : T → ℝ => Prog.out sl.prune.toProg x [] []) := by
    simpa only [prune_out] using hout
  have hlevelP : ∫ x, Prog.out sl.prune.toProg x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simpa only [prune_out] using hlevel
  have hcostEq : (fun x : T → ℝ => (Prog.cost sl.prune.toProg x : ℝ)) =
      fun _ => (sl.prune.slCost : ℝ) := by
    funext x; rw [toProg_cost]
  have hcostI : Integrable (fun x => (Prog.cost sl.prune.toProg x : ℝ)) (GwQ7.dataLaw (0 : T → ℝ)) := by
    rw [hcostEq]; exact integrable_const _
  have hcost : ∫ x, (Prog.cost sl.prune.toProg x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤ (sl.slCost : ℝ) := by
    rw [hcostEq, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact_mod_cast prune_slCost_le sl
  have hmain := straight_line_prog_power_lt wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig
    cF hcF hF hα q hq hq1 B hBint hD hB hcert hL hDD
    sl.prune.toProg (toProg_wfsl sl.prune (prune_wfsl sl hWF)) (toProg_measProg sl.prune)
    (s := 1) (prune_sinks_le_one sl) houtP hle hM1 hlevelP hcostI hcost (by simpa using hbudget)
  have hopEq : ∀ c, opPower sl.prune.toProg wt u (depthPrior ν D' c) =
      opPower sl.toProg wt u (depthPrior ν D' c) := by
    intro c
    simp only [opPower, prune_out]
  simpa only [hopEq] using hmain

/-- **Theorem B1 for explicit straight-line programs (`SLProg T`, decision counted as unary op).**
Exact `2.0` constant with zero additive slack (`sl.slCostWithDec ≤ 2 * Cmax`), matching
`ops_power_lt` with `2.0` in place of `1.5`. -/
theorem sl_with_dec_power_lt
    (wt : Θ → ℝ) (hw : ∀ θ, 0 ≤ wt θ) (hw1 : ∑ θ, wt θ = 1)
    (u : Θ → T → Fin d → ℝ) (ν : ℝ → Measure (Fin d → ℝ)) [∀ c, IsProbabilityMeasure (ν c)]
    {K : ℕ} (sched : Fin (K + 1) → ℕ) (hsched0 : sched 0 = 0) (hmono : Monotone sched)
    (W : Fin K → Θ → T → Fin d → ℝ) (A : Fin K → (Fin d → ℝ) → (Fin d → ℝ))
    (hA : ∀ j, Measurable (A j)) (hAlin : ∀ j (a : ℝ) m, A j (a • m) = a • A j m)
    (hsig : ∀ j θ m, GwQ7.signal (u θ) m = GwQ7.signal (W j θ) (A j m))
    (cF : Fin K → ℝ) (hcF : ∀ j, 0 < cF j)
    (hF : ∀ j (v : T → ℝ), ∑ θ, wt θ * ∑ i, (∑ p, v p * W j θ p i) ^ 2 ≤ cF j * ∑ p, v p ^ 2)
    {α β : ℝ} (hα : 0 ≤ α) (q : Fin K → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∀ j, α + q j ≤ 1)
    (B : Fin K → ℝ → ℝ) (hBint : ∀ j, IntegrableOn (B j) (Set.Icc (0 : ℝ) 1))
    {D : ℝ} (hD : 0 < D)
    (hB : ∀ j, ∀ c ∈ Set.Icc (0 : ℝ) 1, 1 ≤ B j c ∨
      ∃ H0 E : ℝ, (∀ δ > 0, ∃ (h' : (Fin d → ℝ) → ℝ) (Bh' Bd' : ℝ), Reg h' Bh' Bd' ∧
          (∀ x, 0 ≤ h' x) ∧ (∀ y, h' y ≤ Lmix ((depthPrior ν D c).map (A j)) y) ∧
          H0 - δ ≤ ∫ z, h' z ∂(μn d) ∧ ∫ z, ∑ i, grad h' z i ^ 2 ∂(μn d) ≤ E) ∧
        (1 - H0) + (α + q j) * H0 + varCoeff (α + q j) * Real.sqrt (cF j * E) ≤ B j c)
    (hcert : ∀ j, ∫ c in Set.Icc (0 : ℝ) 1, B j c < β)
    {Cmax : ℝ} (hL : Cmax < ∑ j : Fin K, ((sched j.succ - sched j.castSucc : ℕ) : ℝ) * q j)
    {D' : ℝ} (hDD : D ≤ D')
    (sl : SLProg T) (hWF : sl.WFSL)
    (hout : TauCeti.IsStatisticalTest (fun x : T → ℝ => Prog.out sl.toProgWithDec x [] []))
    (hle : sched (Fin.last K) ≤ Fintype.card T)
    (hM1 : ∀ j θ z i i', ∑ k ∈ univ.filter (fun k : Fin (Fintype.card T) => (k : ℕ) < sched j.succ),
      W j θ ((Prog.lazyDesign sl.prune.toProgWithDec (toProgWithDec_measProg sl.prune)).pos k z) i *
      W j θ ((Prog.lazyDesign sl.prune.toProgWithDec (toProgWithDec_measProg sl.prune)).pos k z) i' =
        if i = i' then 1 else 0)
    (hlevel : ∫ x, Prog.out sl.toProgWithDec x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α)
    (hbudget : (sl.slCostWithDec : ℝ) ≤ 2 * Cmax) :
    ∫⁻ c in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (opPower sl.toProgWithDec wt u (depthPrior ν D' c)) <
      ENNReal.ofReal β := by
  have houtEq : ∀ x, Prog.out sl.prune.toProgWithDec x [] [] = Prog.out sl.toProgWithDec x [] [] := by
    intro x; rw [toProgWithDec_out, toProgWithDec_out, prune_out]
  have houtP : TauCeti.IsStatisticalTest (fun x : T → ℝ => Prog.out sl.prune.toProgWithDec x [] []) := by
    simpa only [houtEq] using hout
  have hlevelP : ∫ x, Prog.out sl.prune.toProgWithDec x [] [] ∂GwQ7.dataLaw (0 : T → ℝ) ≤ α := by
    simpa only [houtEq] using hlevel
  have hcostEq : (fun x : T → ℝ => (Prog.cost sl.prune.toProgWithDec x : ℝ)) =
      fun _ => (sl.prune.slCostWithDec : ℝ) := by
    funext x; rw [toProgWithDec_cost]
  have hcostI : Integrable (fun x => (Prog.cost sl.prune.toProgWithDec x : ℝ))
      (GwQ7.dataLaw (0 : T → ℝ)) := by
    rw [hcostEq]; exact integrable_const _
  have hcost : ∫ x, (Prog.cost sl.prune.toProgWithDec x : ℝ) ∂GwQ7.dataLaw (0 : T → ℝ) ≤
      (sl.slCostWithDec : ℝ) := by
    rw [hcostEq, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact_mod_cast prune_slCostWithDec_le sl
  have hmain := unary_sink_power_lt wt hw hw1 u ν sched hsched0 hmono W A hA hAlin hsig
    cF hcF hF hα q hq hq1 B hBint hD hB hcert hL hDD
    sl.prune.toProgWithDec (toProgWithDec_wfsl sl.prune (prune_wfsl sl hWF))
    (toProgWithDec_measProg sl.prune) (prune_toProgWithDec_unarySinks sl)
    houtP hle hM1 hlevelP hcostI hcost hbudget
  have hopEq : ∀ c, opPower sl.prune.toProgWithDec wt u (depthPrior ν D' c) =
      opPower sl.toProgWithDec wt u (depthPrior ν D' c) := by
    intro c
    simp only [opPower, houtEq]
  simpa only [hopEq] using hmain

end MainSL

end SLProg

end GWCeiling.Q13
