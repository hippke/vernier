-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Basic

/-!
# Adaptive signed arithmetic programs (the model of the fifth-order jet simulation)

A program with fan-in `m` reads the data `x ∈ ℝ^d` and executes instructions one at a time. The
next instruction is an arbitrary function of the *history* of the run: one entry per executed step,
`none` for an arithmetic step and `some b` for a test with outcome `b`. Hence control flow, branch
choice (including branching on failed tests), memory addresses and early stopping are completely
arbitrary; numerical values influence control only through tests.

Wire `n < d` is the raw input coordinate `x n`; wire `d + k` is the output of the `k`-th arithmetic
step. Instructions:
* `lin c c0 args` : exact signed linear combination `c0 + ∑ c j * args j` (no smoothness needed);
* `op G args` : arbitrary scalar function `G` of `m` wires (smoothness is only assumed along the
  noise trace, see `Regular`);
* `test P args` : discrete outcome `P (args)`;
* `halt b` : stop with decision `b` (`true` = alarm).

**Faults.** `eT k j` is an error added to the `j`-th argument of a test executed at step `k`
(the stored wire is not modified); `eA k` is an additive error on the output of an arithmetic step at
step `k`. Errors are *allowed* (`Allowed τ`) if every test-argument error is at most `τ` and the
arithmetic errors have total Euclidean norm at most `τ`.

**Robust alarm.** `RobustAlarm P y τ`: no allowed faulty execution on input `y` ever halts with
decision `false`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent

/-- One instruction of a fan-in-`m` program. -/
inductive Instr (m : ℕ) where
  | lin (c : Fin m → ℝ) (c0 : ℝ) (args : Fin m → ℕ)
  | op (G : (Fin m → ℝ) → ℝ) (args : Fin m → ℕ)
  | test (P : (Fin m → ℝ) → Bool) (args : Fin m → ℕ)
  | halt (decision : Bool)

/-- A program: the next instruction as a function of the run history. -/
structure Prog (m : ℕ) where
  instr : List (Option Bool) → Instr m

/-- The state of a run. -/
structure PState where
  hist : List (Option Bool)
  wires : List ℝ
  out : Option Bool

/-- The value of wire `n`: a raw input coordinate if `n < d`, else an arithmetic output. -/
def wireVal {d : ℕ} (x : Sp d) (wires : List ℝ) (n : ℕ) : ℝ :=
  if h : n < d then x ⟨n, h⟩ else wires.getD (n - d) 0

variable {d m : ℕ}

/-- One step of a (possibly faulty) run, at step index `k`. -/
noncomputable def pstep (P : Prog m) (x : Sp d) (eT : ℕ → Fin m → ℝ) (eA : ℕ → ℝ) (k : ℕ)
    (σ : PState) : PState :=
  match σ.out with
  | some _ => σ
  | none =>
    match P.instr σ.hist with
    | .lin c c0 args =>
        { σ with hist := σ.hist ++ [none],
                 wires := σ.wires ++ [c0 + ∑ j, c j * wireVal x σ.wires (args j) + eA k] }
    | .op G args =>
        { σ with hist := σ.hist ++ [none],
                 wires := σ.wires ++ [G (fun j => wireVal x σ.wires (args j)) + eA k] }
    | .test Pr args =>
        { σ with hist := σ.hist ++ [some (Pr (fun j => wireVal x σ.wires (args j) + eT k j))] }
    | .halt b => { σ with out := some b }

/-- The state after `n` steps of the run on input `x` with fault sequences `eT`, `eA`. -/
noncomputable def exec (P : Prog m) (x : Sp d) (eT : ℕ → Fin m → ℝ) (eA : ℕ → ℝ) : ℕ → PState
  | 0 => ⟨[], [], none⟩
  | n + 1 => pstep P x eT eA n (exec P x eT eA n)

/-- The fault-free run. -/
noncomputable def run0 (P : Prog m) (x : Sp d) (n : ℕ) : PState := exec P x (fun _ _ => 0) (fun _ => 0) n

/-- Allowed fault sequences with budget `τ`. -/
def Allowed (τ : ℝ) (eT : ℕ → Fin m → ℝ) (eA : ℕ → ℝ) : Prop :=
  (∀ k j, |eT k j| ≤ τ) ∧ ∀ n, ∑ k ∈ Finset.range n, eA k ^ 2 ≤ τ ^ 2

/-- Robust alarm: no allowed faulty run on `y` ever halts with decision `false`. -/
def RobustAlarm (P : Prog m) (y : Sp d) (τ : ℝ) : Prop :=
  ∀ eT eA, Allowed τ eT eA → ∀ n, (exec P y eT eA n).out ≠ some false

/-- Expected work of the fault-free run under the null: `∑ₙ P₀(not halted after n steps)`
(the expected number of executed steps). -/
noncomputable def expWork (P : Prog m) : ℝ≥0∞ :=
  ∑' n, γ d {x | (run0 P x n).out = none}

/-! ### The frozen trace of a noise input -/

/-- Replay, on input `y`, the arithmetic steps that the fault-free run on `x` executes
(the "frozen trace" of `x`); tests are skipped. -/
noncomputable def frozenStep (P : Prog m) (x y : Sp d) (k : ℕ) (ws : List ℝ) : List ℝ :=
  match (run0 P x k).out with
  | some _ => ws
  | none =>
    match P.instr (run0 P x k).hist with
    | .lin c c0 args => ws ++ [c0 + ∑ j, c j * wireVal y ws (args j)]
    | .op G args => ws ++ [G (fun j => wireVal y ws (args j))]
    | .test _ _ => ws
    | .halt _ => ws

/-- The wires of the frozen trace of `x` after `n` steps, evaluated at input `y`. -/
noncomputable def frozen (P : Prog m) (x y : Sp d) : ℕ → List ℝ
  | 0 => []
  | n + 1 => frozenStep P x y n (frozen P x y n)

/-- The straight-line function of wire `w` along the frozen trace of `x` (first `M` steps). -/
noncomputable def wireFun (P : Prog m) (x : Sp d) (M : ℕ) (w : ℕ) (y : Sp d) : ℝ :=
  wireVal y (frozen P x y M) w

/-- Jet coefficient `a_{w,l}(s) = ∇ˡ f_w(x)[s,…,s] / l!`. -/
noncomputable def jetCoeff (P : Prog m) (x : Sp d) (M w l : ℕ) (s : Sp d) : ℝ :=
  iteratedFDeriv ℝ l (wireFun P x M w) x (fun _ => s) / (Nat.factorial l : ℝ)

/-- The argument wires read by the instruction executed at step `k` of the fault-free run on `x`
(empty if the run has halted or the instruction is `halt`). -/
noncomputable def stepArgs (P : Prog m) (x : Sp d) (k : ℕ) : Finset ℕ :=
  match (run0 P x k).out with
  | some _ => ∅
  | none =>
    match P.instr (run0 P x k).hist with
    | .lin _ _ args => Finset.univ.image args
    | .op _ args => Finset.univ.image args
    | .test _ args => Finset.univ.image args
    | .halt _ => ∅

/-- The summed twelfth-power jet size `∑_{k<M} ∑_{w ∈ args k} ∑_{l=1}^{5} |a_{w,l}(s)|^{12/l}`;
it dominates `∑ₖ zₖ¹²` with `zₖ = max_{w,l} |a_{w,l}|^{1/l}` over the arguments of step `k`. -/
noncomputable def jetSum (P : Prog m) (x s : Sp d) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, ∑ w ∈ stepArgs P x k, ∑ l ∈ Finset.Icc 1 5,
    |jetCoeff P x M w l s| ^ ((12 : ℝ) / l)

/-- Regularity of the noise trace of `x` up to step `M` with constant `K` (assumption 1 of the
paper's model): every non-linear arithmetic step `G` is `C⁶` with derivatives of orders `1..6`
bounded by `K` on the ball of radius `1/K` about its arguments, and every wire read in the first
`M` steps has `‖∇ˡ f_w(x)‖_F / l! ≤ K` for `l = 1..5`. -/
def Regular (P : Prog m) (x : Sp d) (M : ℕ) (K : ℝ) : Prop :=
  (∀ k < M, (run0 P x k).out = none → ∀ G args, P.instr (run0 P x k).hist = .op G args →
    let v : Fin m → ℝ := fun j => wireVal x (run0 P x k).wires (args j)
    ContDiffOn ℝ 6 G (Metric.ball v K⁻¹) ∧
      ∀ z ∈ Metric.ball v K⁻¹, ∀ l, 1 ≤ l → l ≤ 6 → ‖iteratedFDeriv ℝ l G z‖ ≤ K) ∧
  (∀ k < M, ∀ w ∈ stepArgs P x k, ∀ l, 1 ≤ l → l ≤ 5 →
    Real.sqrt (mfrob2 (iteratedFDeriv ℝ l (wireFun P x M w) x)) ≤ K * Nat.factorial l)

/-- The universal constant of the local jet-defect bound (generous). -/
def jetC : ℝ := 10 ^ 20

end GwExponent
