-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfData

/-!
# Tf: the kernel-checkable power check of `tf_b2500` (left Riemann sum over 400 orientation nodes, 100 offset atoms)

All quantities are natural numbers in fixed point. For orientation node `i < 400` (`c = i/400`) and stage `k`:
* `tfLam k i = (num, den)`: the exact non-centrality scale `λ_k(c) = 0.24 g(c) L_k / D²`, `D = 126.53` (second design), as a fraction;
* `tfBeta k i`: `2^96 ×` an upper bound of `betaLat 100 (dk) (x_k) (L_k) D c amp μ_k σ_k` (`amp = 1 + 1e-6`), computed as
  `Σ_j w_j T(j)` with the atom weights `w_j = Fhat_j - Fhat_{j-1}` (scale `2^32`) and `T(j)` (scale `2^64`) the table
  value at the largest tabulated `Λ ≤ λ_k(c) · rhat_kj` (1 if there is none). The table is walked once per node in
  descending order (`tfSkip`), since `λ rhat_j` decreases with `j`.
* `tfNodePow i = 2^96 - tfBeta 0 i - tfBeta 1 i` (truncated at 0, i.e. `max 0`).
Soundness (`TfPowSound`): `1 - Σ_k betaLat_k(c_i) ≥ tfNodePow i / 2^96` whenever the table, `rhat` and `Fhat` facts
hold. The data come from a Python emulation with identical integers.
-/

namespace GwPaper.Ct

/-- Number of orientation nodes and of offset atoms. -/
def tfNc : ℕ := 400
def tfNa : ℕ := 100

/-- Numerators / denominators of `L_k` and `D` (`tfL`, `tfDepth`). -/
def tfLnum : ℕ → ℕ := fun k => if k = 0 then 2128912891294515 else 31342328677391477
def tfLden : ℕ → ℕ := fun k => if k = 0 then 10 ^ 8 else 10 ^ 9

/-- `λ_k(i/400) = 0.24 · g(i/400) · L_k / D²` as `(num, den)`, with
`g(c) = ((1+c²)²/4 + c²)/(8/10)` and `D = 12653/100`. -/
def tfLam (k i : ℕ) : ℕ × ℕ :=
  (240 * ((tfNc ^ 2 + i ^ 2) ^ 2 + 4 * i ^ 2 * tfNc ^ 2) * tfLnum k * 10000,
   3200 * tfNc ^ 4 * tfLden k * 12653 ^ 2)

/-- Drop the leading (largest-`Λ`) entries of a descending table with `Λ > v` (compared as
`Ln · den · 2^32 > v`, `v = num · r · 2^20`). -/
def tfSkip (v den : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: l => if v < e.1 * den * 2 ^ 32 then tfSkip v den l else e :: l

/-- Head table value (`2^64` if the table is exhausted: miss bound 1). -/
def tfHeadT : List (ℕ × ℕ) → ℕ
  | [] => 2 ^ 64
  | e :: _ => e.2

/-- Weighted sum `Σ_j w_j T(j)` over the atoms (lists `rs` of `rhat`, `ws` of weights), table descending. -/
def tfBetaAux (num den : ℕ) : List ℕ → List ℕ → List (ℕ × ℕ) → ℕ
  | r :: rs, w :: ws, tab =>
      let tab' := tfSkip (num * r * 2 ^ 20) den tab
      w * tfHeadT tab' + tfBetaAux num den rs ws tab'
  | _, _, _ => 0

/-- Atom weights `Fhat_j - Fhat_{j-1}`. -/
def tfWts : List ℕ := List.zipWith (fun a b => a - b) tfFhat (0 :: tfFhat)

/-- Descending tables. -/
def tfTabDesc (k : ℕ) : List (ℕ × ℕ) := if k = 0 then tfTab0.reverse else tfTab1.reverse

/-- Retained-power lower bounds of stage `k`. -/
def tfRhat (k : ℕ) : List ℕ := if k = 0 then tfRhat0 else tfRhat1

/-- `2^96 ×` the miss bound of stage `k` at node `i`. -/
def tfBeta (k i : ℕ) : ℕ := tfBetaAux (tfLam k i).1 (tfLam k i).2 (tfRhat k) tfWts (tfTabDesc k)

/-- `2^96 ×` the certified node power (truncated at 0). -/
def tfNodePow (i : ℕ) : ℕ := 2 ^ 96 - tfBeta 0 i - tfBeta 1 i

/-- Sum of the node powers of the nodes `i0 .. i0 + n - 1`. -/
def tfBlockSum (i0 n : ℕ) : ℕ := ((List.range n).map fun i => tfNodePow (i0 + i)).sum

end GwPaper.Ct
