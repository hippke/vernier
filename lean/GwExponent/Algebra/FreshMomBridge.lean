-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshTreeBasic

/-!
# The recursive moments are fresh expectations of path functionals (package `FreshMomBridge`)

Source: definitions of `FreshDefs` (`nR`, `vM`, `eM`, `fM`), which encode `E₀ τ`, `E₀ (c L - 1)²`,
`E₀ (c L - a - S)²`, `E₀ (s + A)⁴` for the adaptive likelihood ratio `L = pathLR μ`, linear term `S = pathLin μ`
and martingale `A = pathLin a`. Combined with `FreshBridge.freshE_eq_expect` this turns them into honest null
expectations over the input.

Statements (null weights written `fun _ => 0`):
* `nR_eq`:  `T.nR = T.freshE 0 (fun p _ => p.length)`.
* `vM_eq`:  `T.vM μ c = T.freshE 0 (fun p _ => (c * pathLR μ p - 1)²)`.
* `eM_eq`:  `T.eM μ c a = T.freshE 0 (fun p _ => (c * pathLR μ p - a - pathLin μ p)²)`.
* `fM_eq`:  `T.fM a s = T.freshE 0 (fun p _ => (s + pathLin a p)⁴)`.

Proof plan. Induction on `T` generalising the parameters (`c`, `a`, `s`). Leaf: `pathLR μ [] = 1`,
`pathLin a [] = 0`, `[].length = 0` (`simp [pathLR, pathLin]`). Node: unfold `freshE` (weights
`(1 + 0 * sgn b)/2 = 1/2`), use `pathLR μ ((i,b) :: p) = (1 + μ i * sgn b) * pathLR μ p`,
`pathLin a ((i,b) :: p) = a i * sgn b + pathLin a p`, `((i,b) :: p).length = p.length + 1`
(`List.map_cons`, `List.prod_cons`, `List.sum_cons`), rewrite each child functional by `funext` + `ring` into the
shape of the IH with the shifted parameter, and apply the IH. For `nR_eq` one needs
`freshE 0 t (fun p _ => p.length + 1) = freshE 0 t (fun p _ => p.length) + 1` (prove inline by induction: `freshE`
is affine in a constant shift because the weights sum to 1).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

namespace QTree

variable {ι α : Type*}
variable {ι α : Type*}

/-- The null fresh weights `(1 + 0 * sgn b) / 2` of the two children of a node are both `1/2`. -/
private lemma null_weight_false : (1 + 0 * sgn false) / 2 = (1 / 2 : ℝ) := by
  norm_num [sgn]

/-- The null fresh weights `(1 + 0 * sgn b) / 2` of the two children of a node are both `1/2`. -/
private lemma null_weight_true : (1 + 0 * sgn true) / 2 = (1 / 2 : ℝ) := by
  norm_num [sgn]

/-- Adding a constant `k` to the path functional adds `k` to the null fresh expectation, because the
two child weights of every node sum to one. -/
private theorem freshE_null_add_const (T : QTree ι α) :
    ∀ (Φ : List (ι × Bool) → α → ℝ) (k : ℝ),
      T.freshE (fun _ => 0) (fun p a => Φ p a + k) = T.freshE (fun _ => 0) Φ + k := by
  induction T with
  | leaf a => intro Φ k; simp [freshE]
  | node i t₀ t₁ ih₀ ih₁ =>
    intro Φ k
    have h0 := ih₀ (fun p a => Φ ((i, false) :: p) a) k
    have h1 := ih₁ (fun p a => Φ ((i, true) :: p) a) k
    simp only [freshE] at h0 h1 ⊢
    rw [h0, h1, null_weight_false, null_weight_true]
    ring

/-- The likelihood ratio of a path extended by one query. -/
private lemma pathLR_cons_eq (μ : ι → ℝ) (i : ι) (b : Bool) (p : List (ι × Bool)) :
    pathLR μ ((i, b) :: p) = (1 + μ i * sgn b) * pathLR μ p := by
  simp only [pathLR, List.map_cons, List.prod_cons]

/-- The linear term of a path extended by one query. -/
private lemma pathLin_cons_eq (a : ι → ℝ) (i : ι) (b : Bool) (p : List (ι × Bool)) :
    pathLin a ((i, b) :: p) = a i * sgn b + pathLin a p := by
  simp only [pathLin, List.map_cons, List.sum_cons]

theorem nR_eq (T : QTree ι α) : T.nR = T.freshE (fun _ => 0) (fun p _ => (p.length : ℝ)) := by
  induction T with
  | leaf a => simp [nR, freshE]
  | node i t₀ t₁ ih₀ ih₁ =>
    have k0 : t₀.freshE (fun _ => 0) (fun p _ => (((i, false) :: p).length : ℝ)) = t₀.nR + 1 := by
      rw [ih₀]
      have h := freshE_null_add_const t₀ (fun p _ => (p.length : ℝ)) 1
      rw [← h]
      congr 1
      funext p a
      simp
    have k1 : t₁.freshE (fun _ => 0) (fun p _ => (((i, true) :: p).length : ℝ)) = t₁.nR + 1 := by
      rw [ih₁]
      have h := freshE_null_add_const t₁ (fun p _ => (p.length : ℝ)) 1
      rw [← h]
      congr 1
      funext p a
      simp
    simp only [nR, freshE]
    rw [k0, k1, null_weight_false, null_weight_true]
    ring

theorem vM_eq (μ : ι → ℝ) (c : ℝ) (T : QTree ι α) :
    T.vM μ c = T.freshE (fun _ => 0) (fun p _ => (c * pathLR μ p - 1) ^ 2) := by
  induction T generalizing c with
  | leaf a => simp [vM, freshE, pathLR]
  | node i t₀ t₁ ih₀ ih₁ =>
    have e0 : t₀.freshE (fun _ => 0) (fun p _ => (c * (1 + μ i * sgn false) * pathLR μ p - 1) ^ 2)
        = t₀.freshE (fun _ => 0) (fun p _ => (c * pathLR μ ((i, false) :: p) - 1) ^ 2) := by
      congr 1
      funext p a
      rw [pathLR_cons_eq]
      ring
    have e1 : t₁.freshE (fun _ => 0) (fun p _ => (c * (1 + μ i * sgn true) * pathLR μ p - 1) ^ 2)
        = t₁.freshE (fun _ => 0) (fun p _ => (c * pathLR μ ((i, true) :: p) - 1) ^ 2) := by
      congr 1
      funext p a
      rw [pathLR_cons_eq]
      ring
    simp only [vM]
    rw [ih₀, ih₁, e0, e1]
    simp only [freshE]
    rw [null_weight_false, null_weight_true]
    ring

theorem eM_eq (μ : ι → ℝ) (c a : ℝ) (T : QTree ι α) :
    T.eM μ c a = T.freshE (fun _ => 0) (fun p _ => (c * pathLR μ p - a - pathLin μ p) ^ 2) := by
  induction T generalizing c a with
  | leaf x => simp [eM, freshE, pathLR, pathLin]
  | node i t₀ t₁ ih₀ ih₁ =>
    have e0 : t₀.freshE (fun _ => 0)
        (fun p _ => (c * (1 + μ i * sgn false) * pathLR μ p - (a + μ i * sgn false) - pathLin μ p) ^ 2)
        = t₀.freshE (fun _ => 0) (fun p _ => (c * pathLR μ ((i, false) :: p) - a - pathLin μ ((i, false) :: p)) ^ 2) := by
      congr 1
      funext p x
      rw [pathLR_cons_eq, pathLin_cons_eq]
      ring
    have e1 : t₁.freshE (fun _ => 0)
        (fun p _ => (c * (1 + μ i * sgn true) * pathLR μ p - (a + μ i * sgn true) - pathLin μ p) ^ 2)
        = t₁.freshE (fun _ => 0) (fun p _ => (c * pathLR μ ((i, true) :: p) - a - pathLin μ ((i, true) :: p)) ^ 2) := by
      congr 1
      funext p x
      rw [pathLR_cons_eq, pathLin_cons_eq]
      ring
    simp only [eM]
    rw [ih₀, ih₁, e0, e1]
    simp only [freshE]
    rw [null_weight_false, null_weight_true]
    ring

theorem fM_eq (a : ι → ℝ) (s : ℝ) (T : QTree ι α) :
    T.fM a s = T.freshE (fun _ => 0) (fun p _ => (s + pathLin a p) ^ 4) := by
  induction T generalizing s with
  | leaf x => simp [fM, freshE, pathLin]
  | node i t₀ t₁ ih₀ ih₁ =>
    have e0 : t₀.freshE (fun _ => 0) (fun p _ => (s + a i * sgn false + pathLin a p) ^ 4)
        = t₀.freshE (fun _ => 0) (fun p _ => (s + pathLin a ((i, false) :: p)) ^ 4) := by
      congr 1
      funext p x
      rw [pathLin_cons_eq]
      ring
    have e1 : t₁.freshE (fun _ => 0) (fun p _ => (s + a i * sgn true + pathLin a p) ^ 4)
        = t₁.freshE (fun _ => 0) (fun p _ => (s + pathLin a ((i, true) :: p)) ^ 4) := by
      congr 1
      funext p x
      rw [pathLin_cons_eq]
      ring
    simp only [fM]
    rw [ih₀, ih₁, e0, e1]
    simp only [freshE]
    rw [null_weight_false, null_weight_true]
    ring

end QTree

end GwExponent.Algebra
