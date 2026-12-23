-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FreshBridge
import GwExponent.Algebra.FreshMomF
import GwExponent.Algebra.FreshMomBridge
import GwExponent.Streaming.BlockKL

/-!
# Fourth moment of the adaptive log-likelihood ratio (package `FreshLogMoment`)

Source: FRESH.md, proof: "This fourth moment has expectation `O(q β⁴ E₀ τ)`. Indeed, `log L_q` has drift of
magnitude at most `β² τ` plus a Rademacher martingale `A` with predictable coefficients `|a_j| ≤ 2β 1_{j≤τ}` ...
For the drift use `β⁸ τ⁴ ≤ v² q β⁴ τ`."

Statements (`L = pathLR μ (T.path x)`, `|μ| ≤ β ≤ 1/2`):
* `log_pathLR_eq`: `log (pathLR μ p) = pathLin (atanhCoef μ) p - pathDrift μ p`.
* `pathDrift_bounds`: `0 ≤ pathDrift μ p ≤ (2/3) β² · p.length`.
* `atanhCoef_abs_le`: `|atanhCoef μ j| ≤ (3/2) β`.
* `expect_length_eq`: `E₀ (T.reads x).length = T.nR` (nodup).
* `expect_log_pathLR_four`: `depth ≤ q`, `1 ≤ q`, `q β² ≤ 1/4` ⇒ `E₀ (log L)⁴ ≤ 300 q β⁴ nR T`.

Constants: `(A - D)⁴ ≤ 8 A⁴ + 8 D⁴`; `E₀ A⁴ = fM a 0 T ≤ (6q+1) (3β/2)⁴ nR ≤ 7 q (81/16) β⁴ nR`, so
`8 E₀ A⁴ ≤ 283.5 q β⁴ nR`; `D ≤ (2/3) β² τ`, `τ ≤ q`, `D⁴ ≤ (16/81) β⁸ q³ τ ≤ (1/81) q β⁴ τ` (as `(q β²)² ≤ 1/16`),
`8 E₀ D⁴ ≤ 0.1 q β⁴ nR`. Total `≤ 284 q β⁴ nR ≤ 300 q β⁴ nR`.

Proof plan.
* `log_pathLR_eq`: induction on `p`; `Real.log_mul` (factors positive: `BKA.one_add_mul_sgn_pos`, products of
  positives `List.prod_pos`), `BKA.log_one_add_mul_sgn`; unfold `pathLin`, `pathDrift`, `atanhCoef`; `ring`.
* `pathDrift_bounds`: induction on `p`; `BKA.r_bounds` gives `0 ≤ -log(1-μ²)/2 ≤ (2/3) μ² ≤ (2/3) β²`
  (`sq_le_sq'` from `|μ j| ≤ β`).
* `atanhCoef_abs_le`: `BKA.logdiff_abs_le` (`|log(1+μ) - log(1-μ)| ≤ 3|μ|`), divide by 2.
* `expect_length_eq`: `FreshBridge.freshE_eq_expect` with `μ = 0`, `Φ p _ = p.length` (`nullLaw = prodLaw 0`
  by `rfl`; `reads = path.map Prod.fst`, `List.length_map`), then `FreshMomBridge.nR_eq`.
* `expect_log_pathLR_four`: pointwise `log L = A - D` (`log_pathLR_eq`, positivity of factors from
  `|μ| ≤ β ≤ 1/2`), `(A - D)⁴ ≤ 8 A⁴ + 8 D⁴` (`nlinarith [sq_nonneg (A + D), sq_nonneg (A - D), …]` or convexity),
  `E₀ A⁴ = fM (atanhCoef μ) 0 T` (`freshE_eq_expect` + `fM_eq`), `fM_zero_le` with `al = 3β/2`;
  `D⁴ ≤ ((2/3) β² τ)⁴ ≤ (16/81) β⁸ q³ τ` (`pathDrift_bounds`, `QTree.reads_length_le_depth`, `τ ≤ q`,
  `pow_le_pow_left₀`); `E₀ τ = nR` (`expect_length_eq`); linearity of `expect` (`BKA.expect_add`,
  `BKA.expect_mul_left`, monotonicity via `Finset.sum_le_sum` with `nullLaw_pos`); final arithmetic
  `nlinarith` using `q β² ≤ 1/4`, `1 ≤ q`, `nR ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- The likelihood ratio of a path is strictly positive when all `|μ j| ≤ 1/2`. -/
private lemma pathLR_pos {ι : Type*} (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (p : List (ι × Bool)) :
    0 < pathLR μ p := by
  unfold pathLR
  apply List.prod_pos
  intro r hr
  obtain ⟨jb, _, rfl⟩ := List.mem_map.1 hr
  exact BKA.one_add_mul_sgn_pos (hμ jb.1) jb.2

/-- `μ² ≤ β²` from `|μ| ≤ β`. -/
private lemma sq_le_sq_of_abs_le {μ β : ℝ} (h : |μ| ≤ β) : μ ^ 2 ≤ β ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg μ) h 2
  rwa [sq_abs] at this

/-- `(a + b)⁴ ≤ 8 a⁴ + 8 b⁴` in the form `(A - D)⁴ ≤ 8 A⁴ + 8 D⁴`. -/
private lemma four_pow_sub_le (A D : ℝ) : (A - D) ^ 4 ≤ 8 * A ^ 4 + 8 * D ^ 4 := by
  have h1 : (A - D) ^ 2 ≤ 2 * (A ^ 2 + D ^ 2) := by nlinarith [sq_nonneg (A + D)]
  have h2 : ((A - D) ^ 2) ^ 2 ≤ (2 * (A ^ 2 + D ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (A ^ 2 - D ^ 2)]

/-- Expectation under the null law is monotone (the law is positive). -/
private lemma expect_mono' {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) :
    GwExponent.Streaming.expect nullLaw f ≤ GwExponent.Streaming.expect nullLaw g := by
  unfold GwExponent.Streaming.expect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (BKA.nullLaw_pos x).le

/-- Drift fourth power: if `0 ≤ d ≤ (2/3) β² τ`, `0 ≤ τ ≤ q` and `q β² ≤ 1/4`, then
`d⁴ ≤ (1/81) q β⁴ τ`. -/
private lemma drift_pow4_le {d β q τ : ℝ} (hd : 0 ≤ d) (hdle : d ≤ 2 / 3 * β ^ 2 * τ)
    (hτ0 : 0 ≤ τ) (hτq : τ ≤ q) (hqβ : q * β ^ 2 ≤ 1 / 4) (hq0 : 0 ≤ q) :
    d ^ 4 ≤ 1 / 81 * q * β ^ 4 * τ := by
  have h1 : d ^ 4 ≤ (2 / 3 * β ^ 2 * τ) ^ 4 := pow_le_pow_left₀ hd hdle 4
  have h2 : τ ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ hτ0 hτq 3
  have hqb : 0 ≤ q * β ^ 2 := mul_nonneg hq0 (sq_nonneg β)
  have h3 : (q * β ^ 2) ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hqb hqβ 2
    linarith
  have e2 : β ^ 8 * τ ^ 3 * τ ≤ β ^ 8 * q ^ 3 * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hτ0
  have hpos : 0 ≤ q * β ^ 4 * τ := by positivity
  have e4 : (q * β ^ 2) ^ 2 * (q * β ^ 4 * τ) ≤ 1 / 16 * (q * β ^ 4 * τ) :=
    mul_le_mul_of_nonneg_right h3 hpos
  have e1 : (2 / 3 * β ^ 2 * τ) ^ 4 = 16 / 81 * (β ^ 8 * τ ^ 3 * τ) := by ring
  have e3 : β ^ 8 * q ^ 3 * τ = (q * β ^ 2) ^ 2 * (q * β ^ 4 * τ) := by ring
  linarith

/-- Log of the likelihood ratio along a path: atanh-linear term minus drift. -/
theorem log_pathLR_eq {ι : Type*} (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1 / 2) (p : List (ι × Bool)) :
    Real.log (pathLR μ p) = pathLin (atanhCoef μ) p - pathDrift μ p := by
  induction p with
  | nil => simp [pathLR, pathLin, pathDrift]
  | cons jb p ih =>
    obtain ⟨j, b⟩ := jb
    have h1 : 0 < 1 + μ j * sgn b := BKA.one_add_mul_sgn_pos (hμ j) b
    have h2 : 0 < pathLR μ p := pathLR_pos μ hμ p
    have hcons : pathLR μ ((j, b) :: p) = (1 + μ j * sgn b) * pathLR μ p := by
      simp [pathLR]
    rw [hcons, Real.log_mul h1.ne' h2.ne', ih, BKA.log_one_add_mul_sgn (hμ j) b]
    simp only [pathLin, pathDrift, atanhCoef, List.map_cons, List.sum_cons]
    ring

theorem pathDrift_bounds {ι : Type*} (μ : ι → ℝ) {β : ℝ} (hμ : ∀ j, |μ j| ≤ β) (hβ : β ≤ 1 / 2)
    (p : List (ι × Bool)) :
    0 ≤ pathDrift μ p ∧ pathDrift μ p ≤ 2 / 3 * β ^ 2 * p.length := by
  induction p with
  | nil => simp [pathDrift]
  | cons jb p ih =>
    obtain ⟨j, b⟩ := jb
    obtain ⟨ih0, ih1⟩ := ih
    have hr := BKA.r_bounds ((hμ j).trans hβ)
    have hsq : μ j ^ 2 ≤ β ^ 2 := sq_le_sq_of_abs_le (hμ j)
    have hcons : pathDrift μ ((j, b) :: p) = -Real.log (1 - μ j ^ 2) / 2 + pathDrift μ p := by
      simp [pathDrift]
    rw [hcons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith [hr.1, hr.2]
    · nlinarith [hr.1, hr.2, hsq, ih1]

theorem atanhCoef_abs_le {ι : Type*} (μ : ι → ℝ) {β : ℝ} (hμ : ∀ j, |μ j| ≤ β) (hβ : β ≤ 1 / 2)
    (j : ι) : |atanhCoef μ j| ≤ 3 / 2 * β := by
  have h := BKA.logdiff_abs_le ((hμ j).trans hβ)
  have hb : |μ j| ≤ β := hμ j
  unfold atanhCoef
  rw [abs_div, abs_two, div_le_iff₀ (by norm_num)]
  linarith

namespace QTree

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_length_eq (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup) :
    expect nullLaw (fun x => ((T.reads x).length : ℝ)) = T.nR := by
  have h := freshE_eq_expect (fun _ : ι => (0 : ℝ)) T hT (fun p _ => (p.length : ℝ))
  rw [nR_eq, ← h]
  simp only [reads, List.length_map]
  rfl

theorem expect_log_pathLR_four (μ : ι → ℝ) {β : ℝ} (hμ : ∀ j, |μ j| ≤ β) (hβ : β ≤ 1 / 2)
    {q : ℕ} (T : QTree ι α) (hT : ∀ x, (T.reads x).Nodup) (hq : T.depth ≤ q) (hq1 : 1 ≤ q)
    (hqβ : (q : ℝ) * β ^ 2 ≤ 1 / 4) :
    expect nullLaw (fun x => Real.log (pathLR μ (T.path x)) ^ 4) ≤ 300 * q * β ^ 4 * T.nR := by
  have hμ' : ∀ j, |μ j| ≤ 1 / 2 := fun j => (hμ j).trans hβ
  have hn : 0 ≤ T.nR := nR_nonneg T
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  -- fourth moment of the atanh-linear term: exact fM, bounded by fM_zero_le
  have hA4 : expect nullLaw (fun x => pathLin (atanhCoef μ) (T.path x) ^ 4)
      = T.fM (atanhCoef μ) 0 := by
    have h := freshE_eq_expect (fun _ : ι => (0 : ℝ)) T hT
      (fun p _ => (0 + pathLin (atanhCoef μ) p) ^ 4)
    rw [fM_eq, ← h]
    simp only [zero_add]
    rfl
  have hAbd : T.fM (atanhCoef μ) 0 ≤ (6 * (q : ℝ) + 1) * (3 / 2 * β) ^ 4 * T.nR :=
    fM_zero_le (atanhCoef μ) (fun j => atanhCoef_abs_le μ hμ hβ j) T hq
  -- pointwise drift bound
  have hD : ∀ x, pathDrift μ (T.path x) ^ 4 ≤ 1 / 81 * q * β ^ 4 * ((T.reads x).length : ℝ) := by
    intro x
    have hb := pathDrift_bounds μ hμ hβ (T.path x)
    have hl : ((T.path x).length : ℝ) = ((T.reads x).length : ℝ) := by
      simp [QTree.reads]
    rw [hl] at hb
    have hτq : ((T.reads x).length : ℝ) ≤ q := by
      exact_mod_cast (reads_length_le_depth x T).trans hq
    exact drift_pow4_le hb.1 hb.2 (Nat.cast_nonneg _) hτq hqβ hq0
  have hD' : expect nullLaw (fun x => pathDrift μ (T.path x) ^ 4)
      ≤ 1 / 81 * q * β ^ 4 * T.nR := by
    calc expect nullLaw (fun x => pathDrift μ (T.path x) ^ 4)
        ≤ expect nullLaw (fun x => 1 / 81 * q * β ^ 4 * ((T.reads x).length : ℝ)) :=
          expect_mono' hD
      _ = 1 / 81 * q * β ^ 4 * expect nullLaw (fun x => ((T.reads x).length : ℝ)) :=
          BKA.expect_mul_left _ _
      _ = 1 / 81 * q * β ^ 4 * T.nR := by rw [expect_length_eq T hT]
  -- pointwise split of the fourth power
  have hpt : ∀ x, Real.log (pathLR μ (T.path x)) ^ 4 ≤
      8 * pathLin (atanhCoef μ) (T.path x) ^ 4 + 8 * pathDrift μ (T.path x) ^ 4 := by
    intro x
    rw [log_pathLR_eq μ hμ' (T.path x)]
    exact four_pow_sub_le _ _
  have hmono : expect nullLaw (fun x => Real.log (pathLR μ (T.path x)) ^ 4)
      ≤ expect nullLaw (fun x => 8 * pathLin (atanhCoef μ) (T.path x) ^ 4
          + 8 * pathDrift μ (T.path x) ^ 4) := expect_mono' hpt
  have hsplit : expect nullLaw (fun x => 8 * pathLin (atanhCoef μ) (T.path x) ^ 4
          + 8 * pathDrift μ (T.path x) ^ 4)
      = 8 * expect nullLaw (fun x => pathLin (atanhCoef μ) (T.path x) ^ 4)
        + 8 * expect nullLaw (fun x => pathDrift μ (T.path x) ^ 4) := by
    simp only [BKA.expect_add, BKA.expect_mul_left]
  have hA_bd : expect nullLaw (fun x => pathLin (atanhCoef μ) (T.path x) ^ 4)
      ≤ (6 * (q : ℝ) + 1) * (3 / 2 * β) ^ 4 * T.nR := by
    rw [hA4]
    exact hAbd
  -- final arithmetic
  have h7 : 6 * (q : ℝ) + 1 ≤ 7 * q := by linarith
  have hX : 0 ≤ 81 / 16 * β ^ 4 * T.nR := mul_nonneg (by positivity) hn
  have hmul : (6 * (q : ℝ) + 1) * (81 / 16 * β ^ 4 * T.nR)
      ≤ 7 * q * (81 / 16 * β ^ 4 * T.nR) := mul_le_mul_of_nonneg_right h7 hX
  have hpos : 0 ≤ q * β ^ 4 * T.nR := mul_nonneg (mul_nonneg hq0 (by positivity)) hn
  have e : (6 * (q : ℝ) + 1) * (3 / 2 * β) ^ 4 * T.nR
      = (6 * (q : ℝ) + 1) * (81 / 16 * β ^ 4 * T.nR) := by ring
  rw [e] at hA_bd
  linarith [hmono, hsplit, hA_bd, hD', hmul, hpos]

end QTree

end GwExponent.Algebra
