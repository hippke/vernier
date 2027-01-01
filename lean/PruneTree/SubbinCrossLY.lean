-- SPDX-License-Identifier: GPL-3.0-or-later
import PruneTree.SubbinCross

/-!
# Lee–Yang / GHS tightening of the sub-bin cross-term MGF

For `ε ~ U[-1/2, 1/2)` and `κ ≥ 0`, define the tilted log-MGF
`F_κ(u) = log ∫ exp(κ e²) cosh(√u · e) dε`.
We prove that `F_κ` is concave and nondecreasing on `[0, ∞)` via the Ellis–Monroe (1975) /
Griffiths–Hurst–Sherman (GHS, 1970) 4-copy ferromagnetic Ising inequality on the dyadic binary
approximants `X_N = Σ_{i<N} 2^{-(i+2)} σ_i`, followed by the dyadic Riemann-sum limit `N → ∞`.

By Jensen's inequality on `F_{θ a²}`, for any cross-coefficients `α : Fin M → ℝ` with
`Σ_s α_s² ≤ M μt` and any `θ ≥ 0`, the product cross-term MGF is bounded by the equal-split MGF:

    ∏ s, E exp(θ (a² ε² + 2 a α_s ε)) ≤ (E [exp(θ a² ε²) cosh(2 θ a √(μt) ε)])^M,

replacing the `ε² ≤ 1/4` variance proxy of `SubbinCross.mgf_cross_le` by the exact tilted uniform
MGF (variance proxy `E_{Q_κ}[ε²] ≈ 1/12` at small `κ`).

* `em_site_nonneg`: single-site Ellis–Monroe monomial nonnegativity on `{-1, +1}⁴`.
* `IsEMCone`, `emCone_exp_sum_nonneg`: nonnegative cone of multi-site EM monomials.
* `dyadicPsi3_nonpos`: `ψ_N'''(h) ≤ 0` for `κ ≥ 0, h ≥ 0` (GHS inequality for dyadic Ising spins).
* `concaveOn_dyadicPsi_sqrt`: `u ↦ ψ_N(√u)` is concave on `[0, ∞)`.
* `tendsto_dyadic_riemann`: dyadic midpoint Riemann sums converge to `∫_{-1/2}^{1/2} f`.
* `concaveOn_tiltedLogMgf`: `F_κ` is concave on `[0, ∞)` for every `κ ≥ 0`.
* `prod_mgf_cross_le_ly`: equal-split MGF bound on `Fin M`.
* `chernoff_cross_uniform_ly`, `tail_crossY_ly`, `shift_averaged_miss_cross_top_ly`,
  `mgf_cross_ly_upper_riemann`: tightened certificate statements for `subbin_avg/2`.
-/

open Real Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace PruneTree

/-! ## 1. Single-site Ellis–Monroe nonnegativity -/

/-- Spin value `±1` for a Boolean spin. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Four independent spin copies at a single site. -/
abbrev Site4 := Bool × Bool × Bool × Bool

def emW (τ : Site4) : ℝ := spinVal τ.1 + spinVal τ.2.1 + spinVal τ.2.2.1 + spinVal τ.2.2.2
def emX (τ : Site4) : ℝ := -spinVal τ.1 - spinVal τ.2.1 + spinVal τ.2.2.1 + spinVal τ.2.2.2
def emY (τ : Site4) : ℝ := spinVal τ.1 - spinVal τ.2.1 + spinVal τ.2.2.1 - spinVal τ.2.2.2
def emZ (τ : Site4) : ℝ := spinVal τ.1 - spinVal τ.2.1 - spinVal τ.2.2.1 + spinVal τ.2.2.2

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num

private lemma one_add_neg_one_pow_nonneg (k : ℕ) : (0 : ℝ) ≤ 1 + (-1 : ℝ) ^ k := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith

private lemma em_corner_sum_nonneg (pa pb pc pd : ℝ)
    (ha : pa = 1 ∨ pa = -1) (hb : pb = 1 ∨ pb = -1) (hc : pc = 1 ∨ pc = -1) (hd : pd = 1 ∨ pd = -1) :
    (0 : ℝ) ≤ pb * pd + pb * pc + 1 + pa * pb + pc * pd + pa * pb * pc * pd + pa * pd + pa * pc := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- **Single-site Ellis–Monroe lemma:** every monomial in `(emW, emX, emY, emZ)` sums to a nonnegative
number over `{-1, +1}⁴`. -/
theorem em_site_nonneg (a b c d : ℕ) :
    0 ≤ ∑ τ : Site4, emW τ ^ a * emX τ ^ b * emY τ ^ c * emZ τ ^ d := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, emW, emX, emY, emZ, spinVal]
  norm_num
  have h4 : ∀ k : ℕ, (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k := fun k => by
    rw [show (-4 : ℝ) = (-1) * 4 by norm_num, mul_pow]
  have h2 : ∀ k : ℕ, (-2 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ k := fun k => by
    rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow]
  simp only [h4, h2]
  have hsplit :
      (4 : ℝ) ^ a * 0 ^ b * 0 ^ c * 0 ^ d +
      (2 : ℝ) ^ a * ((-1 : ℝ) ^ b * (2 : ℝ) ^ b) * (2 : ℝ) ^ c * ((-1 : ℝ) ^ d * (2 : ℝ) ^ d) +
      ((2 : ℝ) ^ a * ((-1 : ℝ) ^ b * (2 : ℝ) ^ b) * ((-1 : ℝ) ^ c * (2 : ℝ) ^ c) * (2 : ℝ) ^ d +
        0 ^ a * ((-1 : ℝ) ^ b * (4 : ℝ) ^ b) * 0 ^ c * 0 ^ d) +
      ((2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c * (2 : ℝ) ^ d +
        0 ^ a * 0 ^ b * (4 : ℝ) ^ c * 0 ^ d +
        (0 ^ a * 0 ^ b * 0 ^ c * (4 : ℝ) ^ d +
          ((-1 : ℝ) ^ a * (2 : ℝ) ^ a) * ((-1 : ℝ) ^ b * (2 : ℝ) ^ b) * (2 : ℝ) ^ c * (2 : ℝ) ^ d)) +
      ((2 : ℝ) ^ a * (2 : ℝ) ^ b * ((-1 : ℝ) ^ c * (2 : ℝ) ^ c) * ((-1 : ℝ) ^ d * (2 : ℝ) ^ d) +
        0 ^ a * 0 ^ b * 0 ^ c * ((-1 : ℝ) ^ d * (4 : ℝ) ^ d) +
        (0 ^ a * 0 ^ b * ((-1 : ℝ) ^ c * (4 : ℝ) ^ c) * 0 ^ d +
          ((-1 : ℝ) ^ a * (2 : ℝ) ^ a) * ((-1 : ℝ) ^ b * (2 : ℝ) ^ b) * ((-1 : ℝ) ^ c * (2 : ℝ) ^ c) * ((-1 : ℝ) ^ d * (2 : ℝ) ^ d)) +
        (0 ^ a * (4 : ℝ) ^ b * 0 ^ c * 0 ^ d +
          ((-1 : ℝ) ^ a * (2 : ℝ) ^ a) * (2 : ℝ) ^ b * (2 : ℝ) ^ c * ((-1 : ℝ) ^ d * (2 : ℝ) ^ d) +
          (((-1 : ℝ) ^ a * (2 : ℝ) ^ a) * (2 : ℝ) ^ b * ((-1 : ℝ) ^ c * (2 : ℝ) ^ c) * (2 : ℝ) ^ d +
            ((-1 : ℝ) ^ a * (4 : ℝ) ^ a) * 0 ^ b * 0 ^ c * 0 ^ d)))
      = (1 + (-1 : ℝ) ^ a) * ((4 : ℝ) ^ a * 0 ^ b * 0 ^ c * 0 ^ d)
        + (1 + (-1 : ℝ) ^ b) * (0 ^ a * (4 : ℝ) ^ b * 0 ^ c * 0 ^ d)
        + (1 + (-1 : ℝ) ^ c) * (0 ^ a * 0 ^ b * (4 : ℝ) ^ c * 0 ^ d)
        + (1 + (-1 : ℝ) ^ d) * (0 ^ a * 0 ^ b * 0 ^ c * (4 : ℝ) ^ d)
        + (2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c * (2 : ℝ) ^ d *
          ((-1 : ℝ) ^ b * (-1 : ℝ) ^ d + (-1 : ℝ) ^ b * (-1 : ℝ) ^ c + 1
            + (-1 : ℝ) ^ a * (-1 : ℝ) ^ b + (-1 : ℝ) ^ c * (-1 : ℝ) ^ d
            + (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 : ℝ) ^ c * (-1 : ℝ) ^ d
            + (-1 : ℝ) ^ a * (-1 : ℝ) ^ d + (-1 : ℝ) ^ a * (-1 : ℝ) ^ c) := by ring
  rw [hsplit]
  have t1 := mul_nonneg (one_add_neg_one_pow_nonneg a) (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ a * 0 ^ b * 0 ^ c * 0 ^ d)
  have t2 := mul_nonneg (one_add_neg_one_pow_nonneg b) (by positivity : (0 : ℝ) ≤ 0 ^ a * (4 : ℝ) ^ b * 0 ^ c * 0 ^ d)
  have t3 := mul_nonneg (one_add_neg_one_pow_nonneg c) (by positivity : (0 : ℝ) ≤ 0 ^ a * 0 ^ b * (4 : ℝ) ^ c * 0 ^ d)
  have t4 := mul_nonneg (one_add_neg_one_pow_nonneg d) (by positivity : (0 : ℝ) ≤ 0 ^ a * 0 ^ b * 0 ^ c * (4 : ℝ) ^ d)
  have t5 := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c * (2 : ℝ) ^ d)
    (em_corner_sum_nonneg _ _ _ _ (neg_one_pow_eq_or ℝ a) (neg_one_pow_eq_or ℝ b)
      (neg_one_pow_eq_or ℝ c) (neg_one_pow_eq_or ℝ d))
  linarith

/-! ## 2. Multi-site Ellis–Monroe cone -/

abbrev Cfg (N : ℕ) := Fin N → Bool
abbrev Cfg4 (N : ℕ) := Fin N → Site4
abbrev Exp4 (N : ℕ) := Fin N → ℕ × ℕ × ℕ × ℕ

def emMon {N : ℕ} (m : Exp4 N) (σ : Cfg4 N) : ℝ :=
  ∏ i : Fin N, emW (σ i) ^ (m i).1 * emX (σ i) ^ (m i).2.1 * emY (σ i) ^ (m i).2.2.1 * emZ (σ i) ^ (m i).2.2.2

/-- Nonnegative cone generated by multi-site Ellis–Monroe monomials. -/
def IsEMCone {N : ℕ} (f : Cfg4 N → ℝ) : Prop :=
  ∃ L : List (ℝ × Exp4 N), (∀ p ∈ L, 0 ≤ p.1) ∧ ∀ σ, f σ = (L.map fun p => p.1 * emMon p.2 σ).sum

lemma emMon_sum_nonneg {N : ℕ} (m : Exp4 N) : 0 ≤ ∑ σ : Cfg4 N, emMon m σ := by
  unfold emMon
  rw [← Fintype.prod_sum (fun (i : Fin N) (τ : Site4) =>
    emW τ ^ (m i).1 * emX τ ^ (m i).2.1 * emY τ ^ (m i).2.2.1 * emZ τ ^ (m i).2.2.2)]
  exact Finset.prod_nonneg fun i _ => em_site_nonneg _ _ _ _

lemma emCone_sum_nonneg {N : ℕ} {f : Cfg4 N → ℝ} (hf : IsEMCone f) : 0 ≤ ∑ σ : Cfg4 N, f σ := by
  rcases hf with ⟨L, hL, hEq⟩
  have h : ∑ σ : Cfg4 N, f σ = ∑ σ : Cfg4 N, (L.map fun p => p.1 * emMon p.2 σ).sum :=
    Finset.sum_congr rfl fun σ _ => hEq σ
  rw [h]
  clear h hEq f
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp : 0 ≤ p.1 := hL p (by simp)
    have hL' : ∀ q ∈ L, 0 ≤ q.1 := fun q hq => hL q (by simp [hq])
    exact add_nonneg (mul_nonneg hp (emMon_sum_nonneg p.2)) (ih hL')

lemma emCone_const {N : ℕ} (c : ℝ) (hc : 0 ≤ c) : IsEMCone (N := N) (fun _ => c) := by
  refine ⟨[(c, fun _ => (0, 0, 0, 0))], by simp [hc], fun σ => ?_⟩
  simp [emMon]

lemma emCone_varW {N : ℕ} (i : Fin N) : IsEMCone (N := N) (fun σ => emW (σ i)) := by
  refine ⟨[(1, fun j => if j = i then (1, 0, 0, 0) else (0, 0, 0, 0))], by simp, fun σ => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, emMon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma emCone_varX {N : ℕ} (i : Fin N) : IsEMCone (N := N) (fun σ => emX (σ i)) := by
  refine ⟨[(1, fun j => if j = i then (0, 1, 0, 0) else (0, 0, 0, 0))], by simp, fun σ => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, emMon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma emCone_varY {N : ℕ} (i : Fin N) : IsEMCone (N := N) (fun σ => emY (σ i)) := by
  refine ⟨[(1, fun j => if j = i then (0, 0, 1, 0) else (0, 0, 0, 0))], by simp, fun σ => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, emMon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma emCone_varZ {N : ℕ} (i : Fin N) : IsEMCone (N := N) (fun σ => emZ (σ i)) := by
  refine ⟨[(1, fun j => if j = i then (0, 0, 0, 1) else (0, 0, 0, 0))], by simp, fun σ => ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, emMon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma emCone_add {N : ℕ} {f g : Cfg4 N → ℝ} (hf : IsEMCone f) (hg : IsEMCone g) :
    IsEMCone (fun σ => f σ + g σ) := by
  rcases hf with ⟨L1, hL1, h1⟩
  rcases hg with ⟨L2, hL2, h2⟩
  refine ⟨L1 ++ L2, ?_, fun σ => ?_⟩
  · intro p hp; rcases List.mem_append.1 hp with h | h
    · exact hL1 p h
    · exact hL2 p h
  · dsimp only
    rw [List.map_append, List.sum_append, h1 σ, h2 σ]

def exp4Add {N : ℕ} (m1 m2 : Exp4 N) : Exp4 N :=
  fun i => ((m1 i).1 + (m2 i).1, (m1 i).2.1 + (m2 i).2.1, (m1 i).2.2.1 + (m2 i).2.2.1, (m1 i).2.2.2 + (m2 i).2.2.2)

lemma emMon_mul {N : ℕ} (m1 m2 : Exp4 N) (σ : Cfg4 N) :
    emMon m1 σ * emMon m2 σ = emMon (exp4Add m1 m2) σ := by
  unfold emMon exp4Add
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [pow_add]; ring

lemma emCone_mul {N : ℕ} {f g : Cfg4 N → ℝ} (hf : IsEMCone f) (hg : IsEMCone g) :
    IsEMCone (fun σ => f σ * g σ) := by
  rcases hf with ⟨L1, hL1, h1⟩
  rcases hg with ⟨L2, hL2, h2⟩
  refine ⟨L1.flatMap fun p => L2.map fun q => (p.1 * q.1, exp4Add p.2 q.2), ?_, fun σ => ?_⟩
  · intro r hr
    rw [List.mem_flatMap] at hr
    rcases hr with ⟨p, hp, hr⟩
    rw [List.mem_map] at hr
    rcases hr with ⟨q, hq, rfl⟩
    exact mul_nonneg (hL1 p hp) (hL2 q hq)
  · dsimp only
    rw [h1 σ, h2 σ]
    clear h1 h2 hL1 hL2 f g
    induction L1 with
    | nil => simp
    | cons p L1 ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        add_mul, ih]
      congr 1
      clear ih L1
      induction L2 with
      | nil => simp
      | cons q L2 ih2 =>
        simp only [List.map_cons, List.sum_cons, mul_add, ih2]
        congr 1
        rw [← emMon_mul]; ring

lemma emCone_pow {N : ℕ} {f : Cfg4 N → ℝ} (hf : IsEMCone f) (n : ℕ) :
    IsEMCone (fun σ => f σ ^ n) := by
  induction n with
  | zero => simpa using emCone_const (1 : ℝ) zero_le_one
  | succ n ih => simpa [pow_succ] using emCone_mul ih hf

lemma emCone_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cfg4 N → ℝ)
    (hf : ∀ i ∈ s, IsEMCone (f i)) : IsEMCone (fun σ => ∑ i ∈ s, f i σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using emCone_const (0 : ℝ) le_rfl
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using emCone_add h1 h2

/-- If `f` and `H` are in the EM cone, then `∑ σ, f σ * exp (H σ) ≥ 0` via the power series of `exp`. -/
theorem emCone_exp_sum_nonneg {N : ℕ} {f H : Cfg4 N → ℝ} (hf : IsEMCone f) (hH : IsEMCone H) :
    0 ≤ ∑ σ : Cfg4 N, f σ * Real.exp (H σ) := by
  have hterm : ∀ σ : Cfg4 N, HasSum (fun n : ℕ => f σ * (H σ ^ n / (Nat.factorial n : ℝ))) (f σ * Real.exp (H σ)) := by
    intro σ
    have hexp : HasSum (fun n : ℕ => H σ ^ n / (Nat.factorial n : ℝ)) (Real.exp (H σ)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (H σ)
    exact hexp.mul_left (f σ)
  have hsum : HasSum (fun n : ℕ => ∑ σ : Cfg4 N, f σ * (H σ ^ n / (Nat.factorial n : ℝ)))
      (∑ σ : Cfg4 N, f σ * Real.exp (H σ)) := hasSum_sum fun σ _ => hterm σ
  refine hsum.nonneg fun n => ?_
  have hcn : IsEMCone (fun σ => f σ * (H σ ^ n / (Nat.factorial n : ℝ))) := by
    have : (fun σ => f σ * (H σ ^ n / (Nat.factorial n : ℝ)))
        = fun σ => (f σ * H σ ^ n) * ((Nat.factorial n : ℝ)⁻¹) := by funext σ; ring
    rw [this]
    exact emCone_mul (emCone_mul hf (emCone_pow hH n)) (emCone_const _ (by positivity))
  exact emCone_sum_nonneg hcn

/-! ## 3. Four-copy third-cumulant identity and GHS inequality -/

/-- Algebraic 4-copy identity for any real variable `x` with weight `w` on a finite type. -/
theorem four_copy_cumulant3 {α : Type*} [Fintype α] (x w : α → ℝ) :
    ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
      (-x a - x b + x c + x d) * (x a - x b + x c - x d) * (x a - x b - x c + x d) * (w a * w b * w c * w d)
    = -4 * ((∑ a, x a ^ 3 * w a) * (∑ a, w a) ^ 3
          - 3 * (∑ a, x a ^ 2 * w a) * (∑ a, x a * w a) * (∑ a, w a) ^ 2
          + 2 * (∑ a, x a * w a) ^ 3 * (∑ a, w a)) := by
  set S0 := ∑ a : α, w a with hS0
  set S1 := ∑ a : α, x a * w a with hS1
  set S2 := ∑ a : α, x a ^ 2 * w a with hS2
  set S3 := ∑ a : α, x a ^ 3 * w a with hS3
  have hsum_d : ∀ a b c : α,
      ∑ d : α, (-x a - x b + x c + x d) * (x a - x b + x c - x d) * (x a - x b - x c + x d) * (w a * w b * w c * w d)
      = ((-x a - x b + x c) * (x a - x b + x c) * (x a - x b - x c) * S0
        + ((x a - x b) ^ 2 - 2 * (x a + x b) * x c + x c ^ 2) * S1
        + (x a + x b + x c) * S2 - S3) * (w a * w b * w c) := by
    intro a b c
    have hpt : ∀ d : α,
        (-x a - x b + x c + x d) * (x a - x b + x c - x d) * (x a - x b - x c + x d) * (w a * w b * w c * w d)
        = ((-x a - x b + x c) * (x a - x b + x c) * (x a - x b - x c) * (w a * w b * w c)) * w d
          + (((x a - x b) ^ 2 - 2 * (x a + x b) * x c + x c ^ 2) * (w a * w b * w c)) * (x d * w d)
          + ((x a + x b + x c) * (w a * w b * w c)) * (x d ^ 2 * w d)
          - (w a * w b * w c) * (x d ^ 3 * w d) := fun d => by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS0, ← hS1, ← hS2, ← hS3]
    ring
  have hsum_c : ∀ a b : α,
      ∑ c : α, ((-x a - x b + x c) * (x a - x b + x c) * (x a - x b - x c) * S0
        + ((x a - x b) ^ 2 - 2 * (x a + x b) * x c + x c ^ 2) * S1
        + (x a + x b + x c) * S2 - S3) * (w a * w b * w c)
      = ((-((x a + x b) * (x a - x b) ^ 2) * S0 + (x a - x b) ^ 2 * S1 + (x a + x b) * S2 - S3) * S0
        + ((x a - x b) ^ 2 * S0 - 2 * (x a + x b) * S1 + S2) * S1
        + ((x a + x b) * S0 + S1) * S2
        - S0 * S3) * (w a * w b) := by
    intro a b
    have hpt : ∀ c : α,
        ((-x a - x b + x c) * (x a - x b + x c) * (x a - x b - x c) * S0
          + ((x a - x b) ^ 2 - 2 * (x a + x b) * x c + x c ^ 2) * S1
          + (x a + x b + x c) * S2 - S3) * (w a * w b * w c)
        = ((-((x a + x b) * (x a - x b) ^ 2) * S0 + (x a - x b) ^ 2 * S1 + (x a + x b) * S2 - S3) * (w a * w b)) * w c
          + (((x a - x b) ^ 2 * S0 - 2 * (x a + x b) * S1 + S2) * (w a * w b)) * (x c * w c)
          + (((x a + x b) * S0 + S1) * (w a * w b)) * (x c ^ 2 * w c)
          - (S0 * (w a * w b)) * (x c ^ 3 * w c) := fun c => by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS0, ← hS1, ← hS2, ← hS3]
    ring
  have hsum_b : ∀ a : α,
      ∑ b : α, ((-((x a + x b) * (x a - x b) ^ 2) * S0 + (x a - x b) ^ 2 * S1 + (x a + x b) * S2 - S3) * S0
        + ((x a - x b) ^ 2 * S0 - 2 * (x a + x b) * S1 + S2) * S1
        + ((x a + x b) * S0 + S1) * S2
        - S0 * S3) * (w a * w b)
      = ((-x a ^ 3 * S0 ^ 2 + 2 * x a ^ 2 * S0 * S1 + 2 * x a * S0 * S2 - 2 * x a * S1 ^ 2 - 2 * S0 * S3 + 2 * S1 * S2) * S0
        + (x a ^ 2 * S0 ^ 2 - 4 * x a * S0 * S1 + 2 * S0 * S2 - 2 * S1 ^ 2) * S1
        + (x a * S0 ^ 2 + 2 * S0 * S1) * S2
        - S0 ^ 2 * S3) * w a := by
    intro a
    have hpt : ∀ b : α,
        ((-((x a + x b) * (x a - x b) ^ 2) * S0 + (x a - x b) ^ 2 * S1 + (x a + x b) * S2 - S3) * S0
          + ((x a - x b) ^ 2 * S0 - 2 * (x a + x b) * S1 + S2) * S1
          + ((x a + x b) * S0 + S1) * S2
          - S0 * S3) * (w a * w b)
        = ((-x a ^ 3 * S0 ^ 2 + 2 * x a ^ 2 * S0 * S1 + 2 * x a * S0 * S2 - 2 * x a * S1 ^ 2 - 2 * S0 * S3 + 2 * S1 * S2) * w a) * w b
          + ((x a ^ 2 * S0 ^ 2 - 4 * x a * S0 * S1 + 2 * S0 * S2 - 2 * S1 ^ 2) * w a) * (x b * w b)
          + ((x a * S0 ^ 2 + 2 * S0 * S1) * w a) * (x b ^ 2 * w b)
          - (S0 ^ 2 * w a) * (x b ^ 3 * w b) := fun b => by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS0, ← hS1, ← hS2, ← hS3]
    ring
  simp only [hsum_d, hsum_c, hsum_b]
  have hpt : ∀ a : α,
      ((-x a ^ 3 * S0 ^ 2 + 2 * x a ^ 2 * S0 * S1 + 2 * x a * S0 * S2 - 2 * x a * S1 ^ 2 - 2 * S0 * S3 + 2 * S1 * S2) * S0
        + (x a ^ 2 * S0 ^ 2 - 4 * x a * S0 * S1 + 2 * S0 * S2 - 2 * S1 ^ 2) * S1
        + (x a * S0 ^ 2 + 2 * S0 * S1) * S2
        - S0 ^ 2 * S3) * w a
      = (-3 * S0 ^ 2 * S3 + 6 * S0 * S1 * S2 - 2 * S1 ^ 3) * w a
        + (3 * S0 ^ 2 * S2 - 6 * S0 * S1 ^ 2) * (x a * w a)
        + (3 * S0 ^ 2 * S1) * (x a ^ 2 * w a)
        - S0 ^ 3 * (x a ^ 3 * w a) := fun a => by ring
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS0, ← hS1, ← hS2, ← hS3]
  ring

/-- Dyadic binary expansion `X_N(σ) = Σ_{i<N} 2^{-(i+2)} s(σ_i)` in `[-1/2, 1/2]`. -/
noncomputable def dyadicX (N : ℕ) (σ : Cfg N) : ℝ :=
  ∑ i : Fin N, (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (σ i)

/-- Moments `M_r(N, κ, h) = Σ_σ X_N(σ)^r exp(κ X_N(σ)² + h X_N(σ))`. -/
noncomputable def dyadicMom (r N : ℕ) (κ h : ℝ) : ℝ :=
  ∑ σ : Cfg N, dyadicX N σ ^ r * Real.exp (κ * dyadicX N σ ^ 2 + h * dyadicX N σ)

noncomputable def dyadicZ (N : ℕ) (κ h : ℝ) : ℝ := dyadicMom 0 N κ h
noncomputable def dyadicPsi (N : ℕ) (κ h : ℝ) : ℝ := Real.log (dyadicZ N κ h)
noncomputable def dyadicPsi1 (N : ℕ) (κ h : ℝ) : ℝ := dyadicMom 1 N κ h / dyadicZ N κ h
noncomputable def dyadicPsi2 (N : ℕ) (κ h : ℝ) : ℝ :=
  dyadicMom 2 N κ h / dyadicZ N κ h - (dyadicMom 1 N κ h / dyadicZ N κ h) ^ 2
noncomputable def dyadicPsi3 (N : ℕ) (κ h : ℝ) : ℝ :=
  dyadicMom 3 N κ h / dyadicZ N κ h
  - 3 * (dyadicMom 2 N κ h / dyadicZ N κ h) * (dyadicMom 1 N κ h / dyadicZ N κ h)
  + 2 * (dyadicMom 1 N κ h / dyadicZ N κ h) ^ 3

lemma dyadicZ_pos (N : ℕ) (κ h : ℝ) : 0 < dyadicZ N κ h := by
  unfold dyadicZ dyadicMom
  refine Finset.sum_pos (fun σ _ => by positivity) ⟨fun _ => true, Finset.mem_univ _⟩

lemma hasDerivAt_dyadicMom (r N : ℕ) (κ h : ℝ) :
    HasDerivAt (fun t => dyadicMom r N κ t) (dyadicMom (r + 1) N κ h) h := by
  unfold dyadicMom
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have he : HasDerivAt (fun t => Real.exp (κ * dyadicX N σ ^ 2 + t * dyadicX N σ))
      (Real.exp (κ * dyadicX N σ ^ 2 + h * dyadicX N σ) * dyadicX N σ) h := by
    simpa using (((hasDerivAt_id h).mul_const (dyadicX N σ)).const_add (κ * dyadicX N σ ^ 2)).exp
  convert he.const_mul (dyadicX N σ ^ r) using 1
  rw [pow_succ]; ring

lemma hasDerivAt_dyadicPsi (N : ℕ) (κ h : ℝ) :
    HasDerivAt (dyadicPsi N κ) (dyadicPsi1 N κ h) h := by
  unfold dyadicPsi dyadicPsi1 dyadicZ
  exact (hasDerivAt_dyadicMom 0 N κ h).log (dyadicZ_pos N κ h).ne'

lemma hasDerivAt_dyadicPsi1 (N : ℕ) (κ h : ℝ) :
    HasDerivAt (dyadicPsi1 N κ) (dyadicPsi2 N κ h) h := by
  unfold dyadicPsi1 dyadicPsi2 dyadicZ
  have hZ := (dyadicZ_pos N κ h).ne'
  convert (hasDerivAt_dyadicMom 1 N κ h).fun_div (hasDerivAt_dyadicMom 0 N κ h) hZ using 1
  field_simp [hZ]

lemma hasDerivAt_dyadicPsi2 (N : ℕ) (κ h : ℝ) :
    HasDerivAt (dyadicPsi2 N κ) (dyadicPsi3 N κ h) h := by
  unfold dyadicPsi2 dyadicPsi3 dyadicZ
  have hZ : dyadicMom 0 N κ h ≠ 0 := (dyadicZ_pos N κ h).ne'
  have hd1 := (hasDerivAt_dyadicMom 2 N κ h).fun_div (hasDerivAt_dyadicMom 0 N κ h) hZ
  have hd2 := ((hasDerivAt_dyadicMom 1 N κ h).fun_div (hasDerivAt_dyadicMom 0 N κ h) hZ).fun_pow 2
  convert hd1.fun_sub hd2 using 1
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hZ]
  ring

lemma dyadicX_neg (N : ℕ) (σ : Cfg N) : dyadicX N (fun i => !σ i) = -dyadicX N σ := by
  unfold dyadicX
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [spinVal, h]

lemma dyadicPsi1_zero (N : ℕ) (κ : ℝ) : dyadicPsi1 N κ 0 = 0 := by
  unfold dyadicPsi1 dyadicMom
  suffices h : ∑ σ : Cfg N, dyadicX N σ ^ 1 * Real.exp (κ * dyadicX N σ ^ 2 + 0 * dyadicX N σ) = 0 by
    rw [h, zero_div]
  let e : Cfg N ≃ Cfg N :=
    { toFun := fun σ i => !σ i
      invFun := fun σ i => !σ i
      left_inv := fun σ => by funext i; simp
      right_inv := fun σ => by funext i; simp }
  have hsym := Equiv.sum_comp e (fun σ => dyadicX N σ ^ 1 * Real.exp (κ * dyadicX N σ ^ 2 + 0 * dyadicX N σ))
  have hneg : ∀ σ : Cfg N,
      dyadicX N (e σ) ^ 1 * Real.exp (κ * dyadicX N (e σ) ^ 2 + 0 * dyadicX N (e σ))
      = -(dyadicX N σ ^ 1 * Real.exp (κ * dyadicX N σ ^ 2 + 0 * dyadicX N σ)) := by
    intro σ
    change dyadicX N (fun i => !σ i) ^ 1 * Real.exp (κ * dyadicX N (fun i => !σ i) ^ 2 + 0 * dyadicX N (fun i => !σ i)) = _
    rw [dyadicX_neg]; simp [pow_one]
  simp only [hneg, Finset.sum_neg_distrib] at hsym
  linarith

/-- Equivalence between site-indexed 4-copies `Cfg4 N` and four independent configurations. -/
def cfg4Equiv (N : ℕ) : Cfg4 N ≃ Cfg N × Cfg N × Cfg N × Cfg N where
  toFun σ := (fun i => (σ i).1, fun i => (σ i).2.1, fun i => (σ i).2.2.1, fun i => (σ i).2.2.2)
  invFun p := fun i => (p.1 i, p.2.1 i, p.2.2.1 i, p.2.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **GHS inequality for dyadic Ising spins:** `ψ_N'''(h) ≤ 0` for all `κ ≥ 0` and `h ≥ 0`. -/
theorem dyadicPsi3_nonpos (N : ℕ) (κ h : ℝ) (hκ : 0 ≤ κ) (hh : 0 ≤ h) :
    dyadicPsi3 N κ h ≤ 0 := by
  let c : Fin N → ℝ := fun i => (1 / 2 : ℝ) ^ (i.1 + 2)
  let W : Cfg4 N → ℝ := fun σ => ∑ i : Fin N, c i * emW (σ i)
  let X : Cfg4 N → ℝ := fun σ => ∑ i : Fin N, c i * emX (σ i)
  let Y : Cfg4 N → ℝ := fun σ => ∑ i : Fin N, c i * emY (σ i)
  let Z : Cfg4 N → ℝ := fun σ => ∑ i : Fin N, c i * emZ (σ i)
  have hc : ∀ i : Fin N, 0 ≤ c i := fun i => by positivity
  have hW : IsEMCone W := emCone_finset_sum Finset.univ _ fun i _ => emCone_mul (emCone_const _ (hc i)) (emCone_varW i)
  have hX : IsEMCone X := emCone_finset_sum Finset.univ _ fun i _ => emCone_mul (emCone_const _ (hc i)) (emCone_varX i)
  have hY : IsEMCone Y := emCone_finset_sum Finset.univ _ fun i _ => emCone_mul (emCone_const _ (hc i)) (emCone_varY i)
  have hZ : IsEMCone Z := emCone_finset_sum Finset.univ _ fun i _ => emCone_mul (emCone_const _ (hc i)) (emCone_varZ i)
  let H4 : Cfg4 N → ℝ := fun σ =>
    (κ / 4) * (W σ * W σ + X σ * X σ + Y σ * Y σ + Z σ * Z σ) + h * W σ
  have hH4 : IsEMCone H4 :=
    emCone_add
      (emCone_mul (emCone_const (κ / 4) (by positivity))
        (emCone_add (emCone_add (emCone_add (emCone_mul hW hW) (emCone_mul hX hX)) (emCone_mul hY hY)) (emCone_mul hZ hZ)))
      (emCone_mul (emCone_const h hh) hW)
  have hXYZ : IsEMCone (fun σ => X σ * Y σ * Z σ) := emCone_mul (emCone_mul hX hY) hZ
  have hnonneg : 0 ≤ ∑ σ : Cfg4 N, X σ * Y σ * Z σ * Real.exp (H4 σ) :=
    emCone_exp_sum_nonneg hXYZ hH4
  have hW_eq : ∀ p : Cfg N × Cfg N × Cfg N × Cfg N,
      W ((cfg4Equiv N).symm p) = dyadicX N p.1 + dyadicX N p.2.1 + dyadicX N p.2.2.1 + dyadicX N p.2.2.2 := by
    intro p
    dsimp only [W, dyadicX, cfg4Equiv, Equiv.coe_fn_symm_mk, emW, c]
    simp only [mul_add, Finset.sum_add_distrib]
  have hX_eq : ∀ p : Cfg N × Cfg N × Cfg N × Cfg N,
      X ((cfg4Equiv N).symm p) = -dyadicX N p.1 - dyadicX N p.2.1 + dyadicX N p.2.2.1 + dyadicX N p.2.2.2 := by
    intro p
    dsimp only [X, dyadicX, cfg4Equiv, Equiv.coe_fn_symm_mk, emX, c]
    have hpt : ∀ i : Fin N,
        (1 / 2 : ℝ) ^ (i.1 + 2) * (-spinVal (p.1 i) - spinVal (p.2.1 i) + spinVal (p.2.2.1 i) + spinVal (p.2.2.2 i))
        = -((1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.1 i)) - (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.1 i)
          + (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.1 i) + (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.2 i) :=
      fun i => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hY_eq : ∀ p : Cfg N × Cfg N × Cfg N × Cfg N,
      Y ((cfg4Equiv N).symm p) = dyadicX N p.1 - dyadicX N p.2.1 + dyadicX N p.2.2.1 - dyadicX N p.2.2.2 := by
    intro p
    dsimp only [Y, dyadicX, cfg4Equiv, Equiv.coe_fn_symm_mk, emY, c]
    have hpt : ∀ i : Fin N,
        (1 / 2 : ℝ) ^ (i.1 + 2) * (spinVal (p.1 i) - spinVal (p.2.1 i) + spinVal (p.2.2.1 i) - spinVal (p.2.2.2 i))
        = (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.1 i) - (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.1 i)
          + (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.1 i) - (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.2 i) :=
      fun i => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hZ_eq : ∀ p : Cfg N × Cfg N × Cfg N × Cfg N,
      Z ((cfg4Equiv N).symm p) = dyadicX N p.1 - dyadicX N p.2.1 - dyadicX N p.2.2.1 + dyadicX N p.2.2.2 := by
    intro p
    dsimp only [Z, dyadicX, cfg4Equiv, Equiv.coe_fn_symm_mk, emZ, c]
    have hpt : ∀ i : Fin N,
        (1 / 2 : ℝ) ^ (i.1 + 2) * (spinVal (p.1 i) - spinVal (p.2.1 i) - spinVal (p.2.2.1 i) + spinVal (p.2.2.2 i))
        = (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.1 i) - (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.1 i)
          - (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.1 i) + (1 / 2 : ℝ) ^ (i.1 + 2) * spinVal (p.2.2.2 i) :=
      fun i => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hH4_eq : ∀ p : Cfg N × Cfg N × Cfg N × Cfg N,
      Real.exp (H4 ((cfg4Equiv N).symm p))
      = Real.exp (κ * dyadicX N p.1 ^ 2 + h * dyadicX N p.1)
        * Real.exp (κ * dyadicX N p.2.1 ^ 2 + h * dyadicX N p.2.1)
        * Real.exp (κ * dyadicX N p.2.2.1 ^ 2 + h * dyadicX N p.2.2.1)
        * Real.exp (κ * dyadicX N p.2.2.2 ^ 2 + h * dyadicX N p.2.2.2) := by
    intro p
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [H4, hW_eq, hX_eq, hY_eq, hZ_eq]
    ring
  rw [← Equiv.sum_comp (cfg4Equiv N).symm] at hnonneg
  simp only [Fintype.sum_prod_type, hX_eq, hY_eq, hZ_eq, hH4_eq] at hnonneg
  have hid := four_copy_cumulant3 (dyadicX N) (fun σ => Real.exp (κ * dyadicX N σ ^ 2 + h * dyadicX N σ))
  rw [hid] at hnonneg
  set Z0 := ∑ a : Cfg N, Real.exp (κ * dyadicX N a ^ 2 + h * dyadicX N a) with hZ0def
  set M1 := ∑ a : Cfg N, dyadicX N a * Real.exp (κ * dyadicX N a ^ 2 + h * dyadicX N a) with hM1def
  set M2 := ∑ a : Cfg N, dyadicX N a ^ 2 * Real.exp (κ * dyadicX N a ^ 2 + h * dyadicX N a) with hM2def
  set M3 := ∑ a : Cfg N, dyadicX N a ^ 3 * Real.exp (κ * dyadicX N a ^ 2 + h * dyadicX N a) with hM3def
  have hZeq : dyadicZ N κ h = Z0 := by unfold dyadicZ dyadicMom; simp [hZ0def]
  have hM1eq : dyadicMom 1 N κ h = M1 := by unfold dyadicMom; simp [hM1def]
  have hM2eq : dyadicMom 2 N κ h = M2 := rfl
  have hM3eq : dyadicMom 3 N κ h = M3 := rfl
  have hZpos : 0 < Z0 := hZeq ▸ dyadicZ_pos N κ h
  have hrel : dyadicPsi3 N κ h * Z0 ^ 4 = M3 * Z0 ^ 3 - 3 * M2 * M1 * Z0 ^ 2 + 2 * M1 ^ 3 * Z0 := by
    unfold dyadicPsi3
    rw [hZeq, hM1eq, hM2eq, hM3eq]
    field_simp [hZpos.ne']
  have hZ4pos : 0 < Z0 ^ 4 := pow_pos hZpos 4
  nlinarith

/-! ## 4. Concavity of `u ↦ ψ_N(√u)` on `[0, ∞)` -/

lemma dyadic_sublinear (N : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) {h : ℝ} (hh : 0 ≤ h) :
    h * dyadicPsi2 N κ h - dyadicPsi1 N κ h ≤ 0 := by
  let g : ℝ → ℝ := fun t => t * dyadicPsi2 N κ t - dyadicPsi1 N κ t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * dyadicPsi3 N κ t) t := by
    intro t
    have h1 := (hasDerivAt_id t).fun_mul (hasDerivAt_dyadicPsi2 N κ t)
    have h2 := h1.fun_sub (hasDerivAt_dyadicPsi1 N κ t)
    simpa [g] using h2.congr_deriv (by simp)
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hderiv t).deriv]
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact mul_nonpos_of_nonneg_of_nonpos ht0 (dyadicPsi3_nonpos N κ t hκ ht0)
  have hg0 : g 0 = 0 := by simp [g, dyadicPsi1_zero]
  have := hanti (le_refl (0 : ℝ)) hh hh
  linarith

/-- For every `N` and `κ ≥ 0`, `u ↦ ψ_N(√u)` is concave on `[0, ∞)`. -/
theorem concaveOn_dyadicPsi_sqrt (N : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ConcaveOn ℝ (Ici 0) (fun u => dyadicPsi N κ (√u)) := by
  let F : ℝ → ℝ := fun u => dyadicPsi N κ (√u)
  let dF : ℝ → ℝ := fun u => dyadicPsi1 N κ (√u) / (2 * √u)
  let ddF : ℝ → ℝ := fun u => (√u * dyadicPsi2 N κ (√u) - dyadicPsi1 N κ (√u)) / (4 * √u ^ 3)
  have hZcont : Continuous (dyadicZ N κ) := by
    unfold dyadicZ dyadicMom
    fun_prop
  have hF_cont : Continuous F :=
    (hZcont.log fun t => (dyadicZ_pos N κ t).ne').comp Real.continuous_sqrt
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0) hF_cont.continuousOn
    (f' := dF) (f'' := ddF) ?_ ?_ ?_
  · intro u hu
    have hu0 : (0 : ℝ) < u := by simpa [interior_Ici] using hu
    have hsq : HasDerivAt Real.sqrt (1 / (2 * √u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have hc : HasDerivAt F (dyadicPsi1 N κ (√u) * (1 / (2 * √u))) u :=
      (hasDerivAt_dyadicPsi N κ (√u)).comp u hsq
    exact (hc.congr_deriv (by dsimp [dF]; ring)).hasDerivWithinAt
  · intro u hu
    have hu0 : (0 : ℝ) < u := by simpa [interior_Ici] using hu
    have hs : 0 < √u := Real.sqrt_pos.2 hu0
    have hsq : HasDerivAt Real.sqrt (1 / (2 * √u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have hnum : HasDerivAt (fun t => dyadicPsi1 N κ (√t)) (dyadicPsi2 N κ (√u) * (1 / (2 * √u))) u :=
      (hasDerivAt_dyadicPsi1 N κ (√u)).comp u hsq
    have hden : HasDerivAt (fun t => 2 * √t) (2 * (1 / (2 * √u))) u := hsq.const_mul 2
    have hq := hnum.fun_div hden (by positivity)
    have hd : HasDerivAt dF (ddF u) u := by
      simpa [dF, ddF] using hq.congr_deriv (by field_simp [hs.ne']; ring)
    exact hd.hasDerivWithinAt
  · intro u hu
    have hu0 : (0 : ℝ) < u := by simpa [interior_Ici] using hu
    have hs : 0 < √u := Real.sqrt_pos.2 hu0
    exact div_nonpos_of_nonpos_of_nonneg (dyadic_sublinear N κ hκ hs.le) (by positivity)

/-! ## 5. Dyadic Riemann-sum convergence and concavity of `F_κ` -/

lemma sum_dyadicX_eq_midpoints (N : ℕ) (f : ℝ → ℝ) :
    ∑ σ : Cfg N, f (dyadicX N σ)
    = ∑ k ∈ Finset.range (2 ^ N), f (-(1 / 2 : ℝ) + (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (N + 1)) := by
  induction N generalizing f with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
      pow_one, dyadicX, Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : ∑ _σ : Cfg 0, f 0 = f 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
    rw [h1]; congr 1; norm_num
  | succ N ih =>
    let splitEquiv : Cfg (N + 1) ≃ Bool × Cfg N :=
      { toFun := fun σ => (σ 0, fun i => σ i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => by ext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => by ext <;> rfl }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hstep : ∀ (b : Bool) (σ : Cfg N),
        dyadicX (N + 1) (splitEquiv.symm (b, σ)) = (1 / 4 : ℝ) * spinVal b + (1 / 2 : ℝ) * dyadicX N σ := by
      intro b σ
      unfold dyadicX
      rw [Fin.sum_univ_succ]
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
        Fin.val_succ, zero_add, Finset.mul_sum]
      congr 1
      · norm_num
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [show i.1 + 1 + 2 = (i.1 + 2) + 1 by omega, pow_succ]; ring
    simp only [hstep, spinVal, ite_true, Bool.false_eq_true, ite_false]
    rw [ih (fun x => f ((1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * x)),
        ih (fun x => f ((1 / 4 : ℝ) * (-1) + (1 / 2 : ℝ) * x))]
    conv_rhs => rw [pow_succ', two_mul, Finset.sum_range_add]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; rw [pow_succ (2 : ℝ) (N + 1)]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      push_cast
      rw [pow_succ (2 : ℝ) (N + 1)]
      have h2pos : (2 : ℝ) ^ (N + 1) ≠ 0 := by positivity
      field_simp [h2pos]
      rw [pow_succ (2 : ℝ) N]; ring

theorem tendsto_dyadic_riemann (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * ∑ σ : Cfg N, f (dyadicX N σ))
      atTop (nhds (∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc (ε / 2) (by linarith) with ⟨δ, hδ, hdist⟩
  have htend : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at htend
  rcases htend δ hδ with ⟨N0, hN0⟩
  refine ⟨N0, fun N hN => ?_⟩
  have hstep_lt : (1 / 2 : ℝ) ^ N < δ := by
    have := hN0 N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [sum_dyadicX_eq_midpoints, Real.dist_eq]
  set M := 2 ^ N
  let a : ℕ → ℝ := fun k => -(1 / 2 : ℝ) + (k : ℝ) / (M : ℝ)
  let mid : ℕ → ℝ := fun k => -(1 / 2 : ℝ) + (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (N + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hinvM : (1 / 2 : ℝ) ^ N = 1 / (M : ℝ) := by
    simp [M, one_div, inv_pow]
  have hint_split : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), f x = ∑ k ∈ Finset.range M, ∫ x in a k..a (k + 1), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (f := f) (n := M)
      fun k _ => hf.intervalIntegrable _ _
    have ha0 : a 0 = -(1 / 2 : ℝ) := by simp [a]
    have haM : a M = 1 / 2 := by
      simp only [a, div_self hMpos.ne']; norm_num
    rw [ha0, haM] at h
    exact h.symm
  have hsum_int : (1 / 2 : ℝ) ^ N * ∑ k ∈ Finset.range M, f (mid k)
      = ∑ k ∈ Finset.range M, ∫ _x in a k..a (k + 1), f (mid k) := by
    rw [hinvM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : a (k + 1) - a k = 1 / (M : ℝ) := by
      simp only [a]; push_cast; field_simp [hMpos.ne']; ring
    rw [hlen]
  rw [hint_split, hsum_int, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range M, ((∫ _x in a k..a (k + 1), f (mid k)) - ∫ x in a k..a (k + 1), f x)|
      ≤ ∑ k ∈ Finset.range M, |(∫ _x in a k..a (k + 1), f (mid k)) - ∫ x in a k..a (k + 1), f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range M, (ε / 2) * (1 / (M : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkM : k < M := Finset.mem_range.1 hk
        have hak_le : a k ≤ a (k + 1) := by
          simp only [a]; gcongr; exact_mod_cast Nat.le_succ k
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
        have hlen : a (k + 1) - a k = 1 / (M : ℝ) := by
          simp only [a]; push_cast; field_simp [hMpos.ne']; ring
        have hbound : ∀ x ∈ uIoc (a k) (a (k + 1)), ‖f (mid k) - f x‖ ≤ ε / 2 := by
          intro x hx
          rw [Set.uIoc_of_le hak_le] at hx
          have hmid_mem : mid k ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
            constructor
            · simp only [mid]; linarith [show (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (N + 1) by positivity]
            · simp only [mid]
              have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hkM
              have h2N1 : (2 : ℝ) ^ (N + 1) = 2 * (M : ℝ) := by simp [M, pow_succ]; ring
              rw [h2N1]
              have hfrac : (2 * (k : ℝ) + 1) / (2 * (M : ℝ)) ≤ 1 :=
                (div_le_one (by positivity)).2 (by linarith)
              linarith
          have hx_mem : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
            constructor
            · have : -(1 / 2 : ℝ) ≤ a k := by simp only [a]; linarith [show (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) by positivity]
              linarith [hx.1]
            · have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
              have : a (k + 1) ≤ 1 / 2 := by
                simp only [a]; rw [show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num]
                linarith [(div_le_one hMpos).2 hk1]
              linarith [hx.2]
          have hdx : dist (mid k) x < δ := by
            rw [Real.dist_eq]
            have hmid_eq : mid k = (a k + a (k + 1)) / 2 := by
              simp only [mid, a]; push_cast
              have h2N1 : (2 : ℝ) ^ (N + 1) = 2 * (M : ℝ) := by simp [M, pow_succ]; ring
              rw [h2N1]; field_simp [hMpos.ne']; ring
            have hax : |mid k - x| ≤ 1 / (M : ℝ) := by
              rw [abs_le, hmid_eq]; constructor <;> linarith [hx.1, hx.2, hlen]
            exact lt_of_le_of_lt hax (hinvM ▸ hstep_lt)
          have hd := hdist (mid k) hmid_mem x hx_mem hdx
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact le_of_lt hd
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hak_le), hlen] at hni
        exact hni
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hMpos.ne']
    _ < ε := by linarith

/-- The tilted uniform log-MGF `F_κ(u) = log ∫ exp(κ e²) cosh(√u · e) dε`. -/
noncomputable def tiltedLogMgf (κ u : ℝ) : ℝ :=
  Real.log (∫ e, Real.exp (κ * e ^ 2) * Real.cosh (√u * e) ∂residLaw)

lemma integral_exp_cosh_eq (κ h : ℝ) :
    (∫ e, Real.exp (κ * e ^ 2) * Real.cosh (h * e) ∂residLaw)
    = ∫ e, Real.exp (κ * e ^ 2 + h * e) ∂residLaw := by
  rw [integral_residLaw, integral_residLaw]
  have hf : Continuous fun x : ℝ => Real.exp (κ * x ^ 2 + h * x) := by fun_prop
  have hfn : Continuous fun x : ℝ => Real.exp (κ * (-x) ^ 2 + h * (-x)) := hf.comp continuous_neg
  have hsym : (∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (κ * (-x) ^ 2 + h * (-x)))
      = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (κ * x ^ 2 + h * x) := by
    have h0 := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun x => Real.exp (κ * x ^ 2 + h * x))
    rw [neg_neg] at h0
    exact h0
  have hpt : ∀ x : ℝ,
      Real.exp (κ * x ^ 2) * Real.cosh (h * x)
      = (1 / 2 : ℝ) * (Real.exp (κ * x ^ 2 + h * x) + Real.exp (κ * (-x) ^ 2 + h * (-x))) := by
    intro x
    rw [Real.cosh_eq, Real.exp_add, neg_sq, mul_neg, Real.exp_add]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hfn.intervalIntegrable _ _), hsym]
  ring

lemma integral_exp_cosh_pos (κ h : ℝ) :
    0 < ∫ e, Real.exp (κ * e ^ 2) * Real.cosh (h * e) ∂residLaw := by
  rw [integral_residLaw]
  refine intervalIntegral.integral_pos (by norm_num)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (κ * x ^ 2) * Real.cosh (h * x)).continuousOn)
    (fun x _ => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    ⟨0, by norm_num, mul_pos (Real.exp_pos _) (Real.cosh_pos _)⟩

lemma tendsto_dyadicPsi_sub (κ u : ℝ) :
    Tendsto (fun N : ℕ => dyadicPsi N κ (√u) - (N : ℝ) * Real.log 2) atTop (nhds (tiltedLogMgf κ u)) := by
  have hR := tendsto_dyadic_riemann (fun x => Real.exp (κ * x ^ 2 + √u * x)) (by fun_prop)
  have hpos : 0 < ∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (κ * x ^ 2 + √u * x) := by
    have := integral_exp_cosh_pos κ (√u)
    rwa [integral_exp_cosh_eq, integral_residLaw] at this
  have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hR
  have heq : ∀ N : ℕ,
      Real.log ((1 / 2 : ℝ) ^ N * ∑ σ : Cfg N, Real.exp (κ * dyadicX N σ ^ 2 + √u * dyadicX N σ))
      = dyadicPsi N κ (√u) - (N : ℝ) * Real.log 2 := by
    intro N
    have hZ : ∑ σ : Cfg N, Real.exp (κ * dyadicX N σ ^ 2 + √u * dyadicX N σ) = dyadicZ N κ (√u) := by
      unfold dyadicZ dyadicMom; simp
    rw [hZ, Real.log_mul (by positivity) (dyadicZ_pos N κ (√u)).ne', Real.log_pow, one_div, Real.log_inv]
    unfold dyadicPsi; ring
  have hlim : Real.log (∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (κ * x ^ 2 + √u * x)) = tiltedLogMgf κ u := by
    unfold tiltedLogMgf; rw [integral_exp_cosh_eq, integral_residLaw]
  rw [hlim] at hlog
  exact hlog.congr heq

/-- **Main concavity theorem (Lee–Yang / GHS):** for every `κ ≥ 0`,
`u ↦ log ∫ exp(κ e²) cosh(√u · e) dε` is concave on `[0, ∞)`. -/
theorem concaveOn_tiltedLogMgf (κ : ℝ) (hκ : 0 ≤ κ) :
    ConcaveOn ℝ (Ici 0) (tiltedLogMgf κ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hN : ∀ N : ℕ,
      a * (dyadicPsi N κ (√x) - (N : ℝ) * Real.log 2) + b * (dyadicPsi N κ (√y) - (N : ℝ) * Real.log 2)
      ≤ dyadicPsi N κ (√(a * x + b * y)) - (N : ℝ) * Real.log 2 := by
    intro N
    have hc := (concaveOn_dyadicPsi_sqrt N κ hκ).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hc
    have : a * ((N : ℝ) * Real.log 2) + b * ((N : ℝ) * Real.log 2) = (N : ℝ) * Real.log 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hL := ((tendsto_dyadicPsi_sub κ x).const_mul a).add ((tendsto_dyadicPsi_sub κ y).const_mul b)
  have hR := tendsto_dyadicPsi_sub κ (a * x + b * y)
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hN)

/-- `F_κ(u)` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_tiltedLogMgf (κ : ℝ) : MonotoneOn (tiltedLogMgf κ) (Ici 0) := by
  intro u _ v _ huv
  unfold tiltedLogMgf
  refine Real.log_le_log (integral_exp_cosh_pos κ (√u)) ?_
  rw [integral_residLaw, integral_residLaw]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (κ * x ^ 2) * Real.cosh (√u * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (κ * x ^ 2) * Real.cosh (√v * x)).intervalIntegrable _ _)
    fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine Real.cosh_le_cosh.2 ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u), abs_of_nonneg (Real.sqrt_nonneg v)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huv) (abs_nonneg x)

/-! ## 6. Tightened cross-term MGF, Chernoff, and certificate statements -/

private lemma concaveOn_avg_le {M : ℕ} (hM : 0 < M) {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Ici 0) F)
    (u : Fin M → ℝ) (hu : ∀ s, 0 ≤ u s) :
    (1 / (M : ℝ)) * ∑ s : Fin M, F (u s) ≤ F ((1 / (M : ℝ)) * ∑ s : Fin M, u s) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hw_sum : ∑ _s ∈ (Finset.univ : Finset (Fin M)), (1 / (M : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hMr.ne']
  have h := hF.le_map_sum (t := Finset.univ) (w := fun _ : Fin M => (1 / (M : ℝ))) (p := u)
    (fun _ _ => by positivity) hw_sum (fun s _ => hu s)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  exact h

/-- **Equal-split MGF bound (Lee–Yang / GHS):** for `M > 0`, `θ ≥ 0`, `μt ≥ 0` and `Σ_s α_s² ≤ M μt`,
`∏_s E exp(θ (a² ε² + 2 a α_s ε)) ≤ (E [exp(θ a² ε²) cosh(2 θ a √(μt) ε)])^M`. -/
theorem prod_mgf_cross_le_ly (M : ℕ) (hM : 0 < M) (α : Fin M → ℝ) (a θ μt : ℝ)
    (hθ : 0 ≤ θ) (hμt : 0 ≤ μt) (hα : ∑ s, α s ^ 2 ≤ M * μt) :
    ∏ s : Fin M, (∫ e, Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α s * e)) ∂residLaw)
      ≤ (∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw) ^ M := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set κ : ℝ := θ * a ^ 2
  have hκ : 0 ≤ κ := by positivity
  have hfac : ∀ s : Fin M,
      ∫ e, Real.exp (θ * (a ^ 2 * e ^ 2 + 2 * a * α s * e)) ∂residLaw
      = Real.exp (tiltedLogMgf κ ((2 * θ * a * α s) ^ 2)) := by
    intro s
    unfold tiltedLogMgf
    rw [Real.exp_log (integral_exp_cosh_pos κ _), integral_exp_cosh_eq]
    have hsqrt : √((2 * θ * a * α s) ^ 2) = |2 * θ * a * α s| := Real.sqrt_sq_eq_abs _
    rw [hsqrt]
    by_cases hs : 0 ≤ 2 * θ * a * α s
    · rw [abs_of_nonneg hs]
      refine congrArg (fun f : ℝ → ℝ => ∫ e, f e ∂residLaw) (funext fun e => ?_)
      congr 1; simp only [κ]; ring
    · rw [abs_of_neg (lt_of_not_ge hs)]
      rw [integral_residLaw, integral_residLaw]
      have hsym := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2)
        (f := fun e => Real.exp (κ * e ^ 2 + (-(2 * θ * a * α s)) * e))
      rw [neg_neg] at hsym
      rw [← hsym]
      refine intervalIntegral.integral_congr fun e _ => ?_
      congr 1; simp only [κ]; ring
  have hrhs_eq :
      ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw
      = Real.exp (tiltedLogMgf κ ((2 * θ * a) ^ 2 * μt)) := by
    unfold tiltedLogMgf
    rw [Real.exp_log (integral_exp_cosh_pos κ _)]
    have hsqrt : √((2 * θ * a) ^ 2 * μt) = |2 * θ * a| * √μt := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hsqrt]
    refine congrArg (fun f : ℝ → ℝ => ∫ e, f e ∂residLaw) (funext fun e => ?_)
    rw [← Real.cosh_abs (|2 * θ * a| * √μt * e), ← Real.cosh_abs (2 * θ * a * √μt * e)]
    simp only [abs_mul, abs_abs, κ]
  have hjensen :
      (1 / (M : ℝ)) * ∑ s : Fin M, tiltedLogMgf κ ((2 * θ * a * α s) ^ 2)
      ≤ tiltedLogMgf κ ((1 / (M : ℝ)) * ∑ s : Fin M, (2 * θ * a * α s) ^ 2) :=
    concaveOn_avg_le hM (concaveOn_tiltedLogMgf κ hκ) (fun s => (2 * θ * a * α s) ^ 2) (fun s => sq_nonneg _)
  have havg_le : (1 / (M : ℝ)) * ∑ s : Fin M, (2 * θ * a * α s) ^ 2 ≤ (2 * θ * a) ^ 2 * μt := by
    have he : (1 / (M : ℝ)) * ∑ s : Fin M, (2 * θ * a * α s) ^ 2
        = ((2 * θ * a) ^ 2 / (M : ℝ)) * ∑ s : Fin M, α s ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [he]
    have h1 : ((2 * θ * a) ^ 2 / (M : ℝ)) * ∑ s : Fin M, α s ^ 2
        ≤ ((2 * θ * a) ^ 2 / (M : ℝ)) * ((M : ℝ) * μt) :=
      mul_le_mul_of_nonneg_left hα (by positivity)
    refine le_trans h1 (le_of_eq ?_)
    field_simp [hMr.ne']
  have hmono :
      tiltedLogMgf κ ((1 / (M : ℝ)) * ∑ s : Fin M, (2 * θ * a * α s) ^ 2)
      ≤ tiltedLogMgf κ ((2 * θ * a) ^ 2 * μt) :=
    monotoneOn_tiltedLogMgf κ
      (Set.mem_Ici.2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
        (Finset.sum_nonneg fun s _ => sq_nonneg _)))
      (Set.mem_Ici.2 (by positivity : (0 : ℝ) ≤ (2 * θ * a) ^ 2 * μt))
      havg_le
  have hsum_le :
      ∑ s : Fin M, tiltedLogMgf κ ((2 * θ * a * α s) ^ 2)
      ≤ (M : ℝ) * tiltedLogMgf κ ((2 * θ * a) ^ 2 * μt) := by
    have h1 := le_trans hjensen hmono
    have := mul_le_mul_of_nonneg_left h1 hMr.le
    rwa [← mul_assoc, mul_one_div_cancel hMr.ne', one_mul] at this
  rw [Finset.prod_congr rfl (fun s _ => hfac s), hrhs_eq]
  rw [← Real.exp_sum, ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.2 hsum_le

/-- **Tightened Chernoff bound (Lee–Yang / GHS), Python form.**
`Mbar ≥ E [exp(θ a² ε²) cosh(2 θ a √(μt) ε)]`, `Σ α_s² ≤ M μt`, `θ ≥ 0`, `μt ≥ 0`:
`P(Y ≥ y) ≤ exp(M (log Mbar - θ y))`. -/
theorem chernoff_cross_uniform_ly (M : ℕ) (hM : 0 < M) (α : Fin M → ℝ) (a θ : ℝ)
    (hθ : 0 ≤ θ) (Mbar μt y : ℝ) (hμt : 0 ≤ μt)
    (hMbar : ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw ≤ Mbar)
    (hα : ∑ s, α s ^ 2 ≤ M * μt) :
    ((Measure.pi fun _ : Fin M => residLaw)
        {r | y ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}).toReal
      ≤ Real.exp (M * (Real.log Mbar - θ * y)) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have i1 := residLaw_isProb
  have hset : {r : Fin M → ℝ | y ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}
      = {r | y ≤ ∑ s, (1 / (M : ℝ)) * (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)} := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mul_sum]
  rw [hset]
  have hch := chernoff_pi_dep M residLaw (fun s e => (1 / (M : ℝ)) * (a ^ 2 * e ^ 2 + 2 * a * α s * e))
    (M * θ) (mul_nonneg hMr.le hθ) (fun s => integrable_residLaw (by fun_prop)) y
  have hv : ∀ s e, (M : ℝ) * θ * ((1 / (M : ℝ)) * (a ^ 2 * e ^ 2 + 2 * a * α s * e))
      = θ * (a ^ 2 * e ^ 2 + 2 * a * α s * e) := fun s e => by field_simp [hMr.ne']
  simp_rw [hv] at hch
  have hIpos : 0 < ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw :=
    integral_exp_cosh_pos (θ * a ^ 2) (2 * θ * a * √μt)
  have hMb0 : 0 < Mbar := lt_of_lt_of_le hIpos hMbar
  have hprod := le_trans (prod_mgf_cross_le_ly M hM α a θ μt hθ hμt hα)
    (pow_le_pow_left₀ hIpos.le hMbar M)
  calc ((Measure.pi fun _ : Fin M => residLaw)
          {r | y ≤ ∑ s, (1 / (M : ℝ)) * (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)}).toReal
      ≤ Real.exp (-(M * θ) * y) * Mbar ^ M :=
        le_trans hch (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
    _ = Real.exp (-(M * θ) * y) * Real.exp (M * Real.log Mbar) := by
        rw [Real.exp_natCast_mul, Real.exp_log hMb0]
    _ = Real.exp (M * (Real.log Mbar - θ * y)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Tail of `crossY` under the shift law using the Lee–Yang / GHS bound. -/
theorem tail_crossY_ly (M : ℕ) (hM : 0 < M) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ) (α : Fin M → ℝ)
    (a θ : ℝ) (hθ : 0 ≤ θ) (Mbar μt q yev : ℝ) (hμt : 0 ≤ μt)
    (hMbar : ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw ≤ Mbar)
    (hα : ∑ s, α s ^ 2 ≤ M * μt) (hyev : yev ≤ q) :
    ((Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
        {u | q < crossY M a α (GwReach.subbin M X x u)}).toReal
      ≤ min 1 (Real.exp (M * (Real.log Mbar - θ * yev))) := by
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  have i2 := residLaw_isProb
  have hset : {u | q < crossY M a α (GwReach.subbin M X x u)}
      = GwReach.subbin M X x ⁻¹' {r | q < crossY M a α r} := rfl
  rw [hset, ← Measure.map_apply (measurable_subbin_x M X x)
    (measurableSet_lt measurable_const (measurable_crossY M a α)), GwReach.law_subbin M X x]
  refine le_min ?_ ?_
  · rw [← measureReal_def]; exact measureReal_le_one
  · have hsub : {r | q < crossY M a α r}
        ⊆ {r : Fin M → ℝ | yev ≤ (1 / M) * ∑ s, (a ^ 2 * r s ^ 2 + 2 * a * α s * r s)} :=
      fun r hr => le_trans hyev (le_of_lt hr)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) ?_
    exact chernoff_cross_uniform_ly M hM α a θ hθ Mbar μt yev hμt hMbar hα

/-- **Shift-averaged miss with the Lee–Yang / GHS cross-term bound (Python mixture form).** -/
theorem shift_averaged_miss_cross_top_ly (M : ℕ) (hM : 0 < M) (X : ℝ × ℝ → Fin M → ℝ) (x : ℝ × ℝ)
    (α : Fin M → ℝ) (a μt : ℝ) (hμt : 0 ≤ μt) (hα : ∑ s, α s ^ 2 ≤ M * μt)
    (miss : (Fin M → ℝ) → ℝ)
    (hmi : Integrable miss (Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1)))
    (g : ℝ → ℝ) (hg : Monotone g) (hmiss : ∀ u, miss u ≤ g (crossY M a α (GwReach.subbin M X x u)))
    (q b : ℕ → ℝ) (hq : Monotone q) (J : ℕ) (hbq : ∀ j < J, g (q j) ≤ b j) (hb : ∀ j < J, b j ≤ b (j + 1))
    (htop : ∀ u, miss u ≤ b J) (θ Mbar yev τ : ℕ → ℝ) (hθ : ∀ j, 0 ≤ θ j)
    (hMbar : ∀ j < J, ∫ e, Real.exp (θ j * a ^ 2 * e ^ 2) * Real.cosh (2 * θ j * a * √μt * e) ∂residLaw ≤ Mbar j)
    (hyev : ∀ j < J, yev j ≤ q j)
    (hτ : ∀ j < J, min 1 (Real.exp (M * (Real.log (Mbar j) - θ j * yev j))) ≤ τ j) :
    ∫ u, miss u ∂(Measure.pi fun _ : Fin M => GwReach.cellUnif volume (Ico (0 : ℝ) 1))
      ≤ b 0 + ∑ j ∈ Finset.range J, (b (j + 1) - b j) * τ j := by
  have i1 : IsProbabilityMeasure (GwReach.cellUnif volume (Ico (0 : ℝ) 1)) :=
    GwReach.cellUnif_Ico_isProb one_pos
  refine layer_cake_values _ _ ((measurable_crossY M a α).comp (measurable_subbin_x M X x)) miss hmi q b hq J
    hb (fun u j hj hQ => le_trans (hmiss u) (le_trans (hg hQ) (hbq j hj))) htop τ ?_
  intro j hj
  exact le_trans (tail_crossY_ly M hM X x α a (θ j) (hθ j) (Mbar j) μt (q j) (yev j) hμt (hMbar j hj) hα
    (hyev j hj)) (hτ j hj)

/-- **Upper Riemann sum for the Lee–Yang equal-split MGF:** since `r ↦ exp(θ a² r²) cosh(2 θ |a| √(μt) r)`
is nondecreasing on `[0, 1/2]`, `SubbinShift.mgf_upper_riemann` directly yields a rigorous upper bound. -/
theorem mgf_cross_ly_upper_riemann (θ a μt : ℝ) (hθ : 0 ≤ θ) (K : ℕ) (hK : 0 < K) :
    ∫ e, Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e) ∂residLaw
      ≤ (1 / K) * ∑ i ∈ Finset.range K,
          Real.exp (θ * a ^ 2 * (((i : ℝ) + 1) / (2 * K)) ^ 2) *
            Real.cosh (2 * θ * |a| * √μt * (((i : ℝ) + 1) / (2 * K))) := by
  let φ : ℝ → ℝ := fun r => θ * a ^ 2 * r ^ 2 + Real.log (Real.cosh (2 * θ * |a| * √μt * r))
  have hφ : MonotoneOn φ (Icc 0 (1 / 2)) := by
    intro r hr r' hr' hrr'
    dsimp [φ]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hrr' 2) (by positivity)
    · refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.2 ?_)
      have h0 : 0 ≤ 2 * θ * |a| * √μt := by positivity
      rw [abs_of_nonneg (mul_nonneg h0 hr.1), abs_of_nonneg (mul_nonneg h0 hr'.1)]
      exact mul_le_mul_of_nonneg_left hrr' h0
  have h := mgf_upper_riemann φ hφ K hK
  have hL : (fun e : ℝ => Real.exp (θ * a ^ 2 * e ^ 2) * Real.cosh (2 * θ * a * √μt * e))
      = fun e => Real.exp (φ |e|) := by
    funext e
    dsimp [φ]
    rw [Real.exp_add, Real.exp_log (Real.cosh_pos _), sq_abs]
    congr 1
    rw [← Real.cosh_abs (2 * θ * a * √μt * e), ← Real.cosh_abs (2 * θ * |a| * √μt * |e|)]
    simp only [abs_mul, abs_abs]
  rw [hL]
  refine le_trans h (le_of_eq ?_)
  refine congrArg (fun t => (1 / (K : ℝ)) * t) (Finset.sum_congr rfl fun i _ => ?_)
  dsimp [φ]
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos _)]

end PruneTree
