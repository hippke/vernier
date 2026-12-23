-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Defs
import GwExponent.Algebra.ValDefs
import GwExponent.Algebra.Box8Defs

/-!
# Statistical-query lower bounds for chirp detection: shared definitions (part SQ)

Source: `SQ.md` sect. 1-3. Everything is finite.

## Conventions (read this before using the file)

* **Uniform expectation.** `eθ` (from `Defs.lean`) is the uniform average over *any* finite type; it is used
  for labels `Θ`, for single samples `Z = L × (Fin 2 → Bool)` and for `k`-tuples `Fin k → Z`.
  `varU f = eθ f² - (eθ f)²` is the uniform variance.
* **Algorithms.** `SQTree Q` is an adaptive SQ algorithm with query type `Q`: a decision tree whose inner
  nodes ask a query and branch on the real answer (arbitrary dependence on the answer), leaves output a bit.
  An *oracle* is a function `Q → ℝ` (stateless). `run t a` is the output, `path t a` the list of queries asked
  on the run with oracle `a`. `DepthLe t q`: every run asks at most `q` queries (shorter runs count as
  padded). A randomized algorithm is a finite seed type `R` with weights `ρ` (non-negative, sum 1) and a tree
  `A r` per seed; `accProb ρ A a` is its probability of output `true` against oracle `a`.
* **Lazy oracles.** The generic theorem (Theorem 1 of SQ.md) takes an arbitrary oracle family
  `a : Θ → Q → ℝ` and a "bad set" `bad P ⊆ Θ` per query, with the single property that `a θ P` is the null
  value `e₀ P` whenever `θ ∉ bad P`. `lazyOracle` is the standard such family (answer `e₀ P` when it is
  within tolerance `T P` of the truth, the truth otherwise) and `badSet` its bad set.
* **VSTAT.** `vstatTol t p = max (1/t) (√(p(1-p)/t))` (SQ.md 1.1, `1201.1214` sect. 2). For `t ≤ 0` it is
  `0` (Lean's `1/0 = 0`); theorems carry `0 < t` or `1 ≤ t`.
* **Model (a): random-time samples.** A sample is `z = (l, s) ∈ Z = L × (Fin 2 → Bool)`, `l` uniform, then the
  two signs `s` with means `μ₀ (l, ·)`. A unary query is `φ : L → (Fin 2 → Bool) → ℝ`
  (`UQuery L`: values in `[0,1]`). `uMean μ₀ φ = (1/n) ∑_l E_{μ₀(l,·)} φ l` is `E_{D_θ} φ` for `μ₀ = μ θ`
  and the null value for `μ₀ = 0` (`n = card L`). `uShiftSum μ₀ φ = n (uMean μ₀ φ - uMean 0 φ)` and
  `uSdSum φ = ∑_l Var₀ (φ l) = n² sd(P_φ)²` (`P_φ(X) = (1/n) ∑_l φ_l(X_l)`, SQ.md 2.2 Cor 2.1).
  `aCoef φ (l, b) = (φ l)^({b})`, `bCoef φ l = (φ l)^({0,1})` (local Walsh coefficients).
  `mfQuery μ β θ` is the matched-filter unary query of SQ.md Thm 3 (U1).
* **k-sample queries.** `gDen μ₀ z = ∏_b (1 + μ₀(l,b) sgn s_b) - 1`, so that `D_θ(z) = D₀(z)(1 + g_θ(z))`
  with `D₀` uniform on `Z`. `kMean μ₀ k φ = E_{D₀^k}[φ ∏_i (1 + g(w_i))] = E_{D_θ^k} φ` for
  `φ : (Fin k → Z) → ℝ` (`KQuery L k`: values in `[0,1]`). `sqSlice i φ z` is `E[φ | w_i = z]` under `D₀^k`
  (average over the other coordinates, via `Equiv.funSplitAt`).
* **Model (c): degree-`k` queries.** `DegQuery ι k`: cube functions with Walsh degree `≤ k`. Null value
  `mlExt P 0 = E₀ P`, value under label `θ`: `mlExt P (μ θ)` (`= E_θ P` when `|μ| ≤ 1`), tolerance
  `τ √(nullVar P)`. `degBad μ τ P` = labels with `τ sd(P) < |shift μ P θ|`.
* **Label mass.** `sqEps K k τ = ∑_{r=1}^k K_r (k / (r! τ²))^{q_r}`, `q_r = qExp r = ⌈8/r⌉`, where `K_r` is the
  frame constant at word length `q_r r` (SQ.md Thm 2: for the chirp `K_r = C₀ h^{2 q_r r} / n²`).
* **Constant.** `sqC0 = 729 · Cbox8` (the `C₀` of SQ.md, frame constant of `chirp_frame_uncond`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-! ### Uniform variance -/

/-- Uniform variance on a finite type. -/
noncomputable def varU {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  eθ (fun z => f z ^ 2) - (eθ f) ^ 2

/-! ### Adaptive SQ algorithms -/

/-- An adaptive statistical-query algorithm: a decision tree over real answers. -/
inductive SQTree (Q : Type*) where
  | leaf : Bool → SQTree Q
  | node : Q → (ℝ → SQTree Q) → SQTree Q

namespace SQTree

variable {Q : Type*}

/-- Output of the algorithm against the oracle `a`. -/
def run : SQTree Q → (Q → ℝ) → Bool
  | leaf b, _ => b
  | node P k, a => run (k (a P)) a

/-- Queries asked on the run against the oracle `a`. -/
def path : SQTree Q → (Q → ℝ) → List Q
  | leaf _, _ => []
  | node P k, a => P :: path (k (a P)) a

/-- Every run asks at most `q` queries. -/
inductive DepthLe : SQTree Q → ℕ → Prop
  | leaf (b : Bool) (q : ℕ) : DepthLe (leaf b) q
  | node (P : Q) (k : ℝ → SQTree Q) (q : ℕ) (h : ∀ v, DepthLe (k v) q) : DepthLe (node P k) (q + 1)

end SQTree

/-- Probability that the randomized algorithm `(ρ, A)` outputs `true` against the oracle `a`. -/
noncomputable def accProb {Q R : Type*} [Fintype R] (ρ : R → ℝ) (A : R → SQTree Q) (a : Q → ℝ) : ℝ :=
  ∑ r, ρ r * (if (A r).run a then 1 else 0)

/-- The standard lazy oracle: the null value when it is within tolerance, the truth otherwise. -/
noncomputable def lazyOracle {Q Θ : Type*} (e0 : Q → ℝ) (e : Θ → Q → ℝ) (T : Q → ℝ) (θ : Θ) (P : Q) : ℝ :=
  if |e θ P - e0 P| ≤ T P then e0 P else e θ P

/-- Labels whose truth differs from the null value by more than the tolerance. -/
noncomputable def badSet {Q Θ : Type*} [Fintype Θ] (e0 : Q → ℝ) (e : Θ → Q → ℝ) (T : Q → ℝ) (P : Q) :
    Finset Θ :=
  univ.filter (fun θ => T P < |e θ P - e0 P|)

/-! ### VSTAT -/

/-- VSTAT(t) tolerance `max(1/t, √(p(1-p)/t))`. -/
noncomputable def vstatTol (t p : ℝ) : ℝ := max (1 / t) (Real.sqrt (p * (1 - p) / t))

/-! ### Model (a): random-time samples, unary queries -/

section Unary

variable {L : Type*} [Fintype L]

/-- Unary queries with values in `[0,1]`. -/
def UQuery (L : Type*) : Type _ :=
  {φ : L → (Fin 2 → Bool) → ℝ // ∀ l s, 0 ≤ φ l s ∧ φ l s ≤ 1}

/-- `E_{D} φ` for the random-time law with means `μ₀`: `(1/n) ∑_l E_{μ₀(l,·)} φ l`. -/
noncomputable def uMean (μ0 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ) : ℝ :=
  (∑ l, mlExt (φ l) (fun b => μ0 (l, b))) / Fintype.card L

/-- `n (E_D φ - E_{D₀} φ) = ∑_l (E_{μ₀(l,·)} φ l - E₀ φ l)`. -/
noncomputable def uShiftSum (μ0 : L × Fin 2 → ℝ) (φ : L → (Fin 2 → Bool) → ℝ) : ℝ :=
  ∑ l, (mlExt (φ l) (fun b => μ0 (l, b)) - mlExt (φ l) 0)

/-- `∑_l Var₀ (φ l) = n² sd(P_φ)²`. -/
noncomputable def uSdSum (φ : L → (Fin 2 → Bool) → ℝ) : ℝ := ∑ l, nullVar (φ l)

/-- Local degree-1 Walsh coefficients `a_{l,b}`. -/
noncomputable def aCoef (φ : L → (Fin 2 → Bool) → ℝ) (i : L × Fin 2) : ℝ := walsh (φ i.1) {i.2}

/-- Local degree-2 Walsh coefficient `b_l`. -/
noncomputable def bCoef (φ : L → (Fin 2 → Bool) → ℝ) (l : L) : ℝ := walsh (φ l) univ

/-- The product-model statistic `P_φ(x) = (1/n) ∑_l φ_l(x_l)` on `L × Fin 2`. -/
noncomputable def uStat (φ : L → (Fin 2 → Bool) → ℝ) (x : L × Fin 2 → Bool) : ℝ :=
  (∑ l, φ l (fun b => x (l, b))) / Fintype.card L

/-- Matched-filter unary query of label `θ`. -/
noncomputable def mfQuery {Θ : Type*} (μ : Θ → L × Fin 2 → ℝ) (β : ℝ) (θ : Θ) (l : L) (s : Fin 2 → Bool) : ℝ :=
  1 / 2 + (μ θ (l, 0) * sgn (s 0) + μ θ (l, 1) * sgn (s 1)) / (4 * β)

end Unary

/-! ### k-sample queries -/

section KSample

variable {L : Type*} [Fintype L]

/-- Density factor: `1 + gDen μ₀ z = ∏_b (1 + μ₀(l,b) sgn s_b) = D_θ(z) / D₀(z)`. -/
noncomputable def gDen (μ0 : L × Fin 2 → ℝ) (z : L × (Fin 2 → Bool)) : ℝ :=
  ∏ b, (1 + μ0 (z.1, b) * sgn (z.2 b)) - 1

/-- `E_{D_θ^k} φ = E_{D₀^k} [φ ∏_i (1 + g(w_i))]`. -/
noncomputable def kMean (μ0 : L × Fin 2 → ℝ) (k : ℕ) (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) : ℝ :=
  eθ (fun w => φ w * ∏ i, (1 + gDen μ0 (w i)))

/-- `k`-sample queries with values in `[0,1]`. -/
def KQuery (L : Type*) (k : ℕ) : Type _ :=
  {φ : (Fin k → L × (Fin 2 → Bool)) → ℝ // ∀ w, 0 ≤ φ w ∧ φ w ≤ 1}

/-- `E[φ | w_i = z]` under the uniform law on `k`-tuples. -/
noncomputable def sqSlice {k : ℕ} (i : Fin k) (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ)
    (z : L × (Fin 2 → Bool)) : ℝ :=
  eθ (fun r : {j // j ≠ i} → L × (Fin 2 → Bool) => φ ((Equiv.funSplitAt i _).symm (z, r)))

/-- The first-order part `ψ(z) = ∑_i E[φ | w_i = z]` as a unary query. -/
noncomputable def firstOrder {k : ℕ} (φ : (Fin k → L × (Fin 2 → Bool)) → ℝ) :
    L → (Fin 2 → Bool) → ℝ :=
  fun l s => ∑ i, sqSlice i φ (l, s)

end KSample

/-! ### Model (c): degree-k queries -/

section Degree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Cube functions of Walsh degree at most `k`. -/
def DegQuery (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Type _ :=
  {P : (ι → Bool) → ℝ // ∀ S : Finset ι, k < S.card → walsh P S = 0}

/-- Labels on which `P` moves by more than `τ` null standard deviations. -/
noncomputable def degBad (μ : Θ → ι → ℝ) (τ : ℝ) (P : (ι → Bool) → ℝ) : Finset Θ :=
  univ.filter (fun θ => τ * Real.sqrt (nullVar P) < |shift μ P θ|)

/-- Label-mass bound `∑_{r=1}^k K_r (k/(r! τ²))^{q_r}` of SQ.md Theorem 2. -/
noncomputable def sqEps (K : ℕ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  ∑ r ∈ Icc 1 k, K r * ((k : ℝ) / ((r.factorial : ℝ) * τ ^ 2)) ^ qExp r

end Degree

/-- `C₀ = 729 · Cbox8`. -/
noncomputable def sqC0 : ℝ := 729 * (Cbox8 : ℝ)

end GwExponent.Algebra
