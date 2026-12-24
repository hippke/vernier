-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChNumCov
import GwPaper.NvMain

/-!
# Ch: numeric leaf, tail cells `80 ≤ k < 120` of direction 0  [kernel]

`Σ_{k=80}^{119} chPeCell ȳ t s k ≤ 49 / 10 ^ 7` with `ȳ = 11.43372`, `t = chCaq 0 0`, `s = chSp 0`
(value 4.889e-6; U7's arb cell sums agree after the reflection `q ↦ -q`).

## Proof plan
Interval evaluation of 40 cells, each `(Φ̄(q₀) - Φ̄(q₁)) · min 1 (chEmg(cmin, s, ȳ/2))` with `q₀ = -8 + k/10`.
Enclosures of `t` and `s` from `ch_num_enclose` (`s = √(chCa - t²)`, `Real.sqrt_le_sqrt`, `Real.le_sqrt`); `cmin` is a
`min` of two quadratic expressions in `t` (monotone in `t` on each cell: linear). `chEmg` needs upper bounds of
`Φ̄(c/s)`, `exp(-μc + μ²s²/2)`, and `1 - Φ̄(c/s - μs)` (`Φ̄` is antitone: `chPhibar` is a measure of `Ioi`; use the
lower end of the argument interval); the cell probabilities need lower bounds of `Φ̄(q₁)` and upper bounds of `Φ̄(q₀)`.
Gaussian tail and exp enclosures: Nv toolkit (`NvGaussTail`, `NvGaussCdf`, `NvExpIv`; `Nv.Phi` relates to `chPhibar` by
`chPhibar z = 1 - Nv.Phi z`), `decide +kernel` on the integer interval arithmetic with the soundness lemma (GwQ5/Sound
pattern). If one compile exceeds the 6 GB cap, split the cell range into private lemmas proved in separate helper files
named `ChNumPE0a_1`, `ChNumPE0a_2` (and report it).

## Implementation notes
Exact algebraic expressions: `t = chCaq 0 0 = a √5 + b √105`, `s² = A + B √21` (rational `a b A B`), so no monotonicity in
`s` is needed: the whole cell is one `NvExpr` evaluated by the kernel. `Φ̄` is enclosed by the series
`Φ z - 1/2 = φ z · Σ_{k<n} z^{2k+1}/(2k+1)!! ± z^{2n}(1+z²)/(4 (2n+1)!!)` (`pe0a_Phibar_bd`, proved by monotonicity of
`Φ - 1/2 - φ T_n`, `n = 150`), evaluated in nested form `1 + y/3 (1 + y/5 (1 + ...))`. Cells are bounded above using
`min 1 X ≤ X`, `min(c₀,c₁) = c₁` (`t ≥ 0`, `q ≥ 0`) and upper/lower series bounds. Eight `decide +kernel` checks of
five cells each (a single check of 40 cells exceeds the 6 GB cap), then summed.

-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

open GwPaper.Nv (NvExpr)

/-! ## Series for the normal tail: `Φ z - 1/2 = φ z · T_n z + O(|z|^{2n+1}/(2 (2n+1)!!))` -/

/-- `(2n-1)!!` -/
def pe0aDm : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * pe0aDm n

lemma pe0aDm_pos (n : ℕ) : 0 < pe0aDm n := by
  induction n with
  | zero => simp [pe0aDm]
  | succ n ih => simp only [pe0aDm]; positivity

/-- `T_n(z) = Σ_{k<n} z^{2k+1}/(2k+1)!!` -/
def pe0aT (n : ℕ) (z : ℝ) : ℝ := ∑ k ∈ Finset.range n, z ^ (2 * k + 1) / (pe0aDm (k + 1) : ℝ)

lemma pe0a_phi (x : ℝ) : gaussianPDFReal 0 1 x = Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π) :=
  GwPaper.Nv.gaussPdf_eq x

lemma pe0a_phi_deriv (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1
    simp
  have h2 := h1.exp.div_const (Real.sqrt (2 * π))
  have h3 : gaussianPDFReal 0 1 = fun x => Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π) := by
    funext y; rw [pe0a_phi]
  rw [h3]
  convert h2 using 1
  beta_reduce
  ring

lemma pe0a_phi_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 2 / 5 := by
  rw [pe0a_phi]
  have h1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have h2 : (5 : ℝ) / 2 ≤ Real.sqrt (2 * π) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_d2]
  have h3 : (0:ℝ) < Real.sqrt (2 * π) := by linarith
  rw [div_le_iff₀ h3]
  nlinarith [Real.exp_pos (-(x ^ 2 / 2))]

lemma pe0aT_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (pe0aT n) (1 - z ^ (2 * n) / (pe0aDm n : ℝ) + z * pe0aT n z) z := by
  induction n with
  | zero => 
    simp only [pe0aT, Finset.range_zero, Finset.sum_empty]
    simp [pe0aDm]
    exact hasDerivAt_const z (0:ℝ)
  | succ n ih =>
    have hu : HasDerivAt (fun z : ℝ => z ^ (2 * n + 1) / (pe0aDm (n + 1) : ℝ))
        (((2 * n + 1 : ℕ) : ℝ) * z ^ (2 * n) / (pe0aDm (n + 1) : ℝ)) z := by
      have := (hasDerivAt_pow (2 * n + 1) z).div_const (pe0aDm (n + 1) : ℝ)
      simpa using this
    have hT : pe0aT (n + 1) = fun z => pe0aT n z + z ^ (2 * n + 1) / (pe0aDm (n + 1) : ℝ) := by
      funext y; simp [pe0aT, Finset.sum_range_succ]
    rw [hT]
    convert ih.add hu using 1
    have hd : (pe0aDm (n + 1) : ℝ) = (2 * n + 1) * pe0aDm n := by simp [pe0aDm]
    have hpos : (0:ℝ) < pe0aDm n := by exact_mod_cast pe0aDm_pos n
    have : pe0aT (n + 1) z = pe0aT n z + z ^ (2 * n + 1) / (pe0aDm (n + 1) : ℝ) := by
      simp [pe0aT, Finset.sum_range_succ]
    beta_reduce
    rw [hd]
    push_cast
    field_simp
    ring

lemma pe0a_phi_cont : Continuous (gaussianPDFReal 0 1) := by
  have h3 : gaussianPDFReal 0 1 = fun x => Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π) := by
    funext y; rw [pe0a_phi]
  rw [h3]; fun_prop

def pe0aG (n : ℕ) (z : ℝ) : ℝ := gaussianPDFReal 0 1 z * pe0aT n z

lemma pe0aG_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (pe0aG n) (gaussianPDFReal 0 1 z * (1 - z ^ (2 * n) / (pe0aDm n : ℝ))) z := by
  have := (pe0a_phi_deriv z).mul (pe0aT_deriv n z)
  unfold pe0aG
  convert this using 1
  ring

/-- `Φ z - 1/2 = ∫_0^z φ` -/
lemma pe0a_Phi_eq (z : ℝ) : GwPaper.Nv.Phi z = 1 / 2 + ∫ x in (0:ℝ)..z, gaussianPDFReal 0 1 x := by
  rcases le_total 0 z with h | h
  · have := GwPaper.Nv.Phi_sub h
    rw [GwPaper.Nv.Phi_zero] at this
    linarith
  · have := GwPaper.Nv.Phi_sub h
    rw [GwPaper.Nv.Phi_zero, intervalIntegral.integral_symm] at this
    linarith

lemma pe0a_Phi0_deriv (z : ℝ) :
    HasDerivAt (fun z => ∫ x in (0:ℝ)..z, gaussianPDFReal 0 1 x) (gaussianPDFReal 0 1 z) z :=
  intervalIntegral.integral_hasDerivAt_right (pe0a_phi_cont.intervalIntegrable _ _)
    (pe0a_phi_cont.stronglyMeasurableAtFilter _ _) pe0a_phi_cont.continuousAt

lemma pe0a_Phi_bound (n : ℕ) (z : ℝ) :
    |GwPaper.Nv.Phi z - 1 / 2 - pe0aG n z| ≤ |z| ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ)) := by
  have hpos : (0:ℝ) < pe0aDm n := by exact_mod_cast pe0aDm_pos n
  have hd : (pe0aDm (n + 1) : ℝ) = (2 * n + 1) * pe0aDm n := by simp [pe0aDm]
  set Φ0 := fun z => ∫ x in (0:ℝ)..z, gaussianPDFReal 0 1 x with hΦ0
  have hD : Monotone (fun z => Φ0 z - pe0aG n z) := by
    apply monotone_of_deriv_nonneg
    · intro x; exact ((pe0a_Phi0_deriv x).sub (pe0aG_deriv n x)).differentiableAt
    · intro x
      have hx : HasDerivAt (fun z => Φ0 z - pe0aG n z) (gaussianPDFReal 0 1 x -
          gaussianPDFReal 0 1 x * (1 - x ^ (2 * n) / (pe0aDm n : ℝ))) x := (pe0a_Phi0_deriv x).sub (pe0aG_deriv n x)
      rw [hx.deriv]
      have h1 : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
      have : gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x * (1 - x ^ (2 * n) / (pe0aDm n : ℝ))
          = gaussianPDFReal 0 1 x * (x ^ (2 * n) / (pe0aDm n : ℝ)) := by ring
      rw [this]
      have : 0 ≤ gaussianPDFReal 0 1 x := by rw [pe0a_phi]; positivity
      positivity
  have hV : Antitone (fun z => Φ0 z - pe0aG n z - z ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ))) := by
    apply antitone_of_deriv_nonpos
    · intro x
      have hu : HasDerivAt (fun z : ℝ => z ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ)))
          (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) / (2 * (pe0aDm (n + 1) : ℝ))) x := by
        have := (hasDerivAt_pow (2 * n + 1) x).div_const (2 * (pe0aDm (n + 1) : ℝ))
        simpa using this
      exact (((pe0a_Phi0_deriv x).sub (pe0aG_deriv n x)).sub hu).differentiableAt
    · intro x
      have hu : HasDerivAt (fun z : ℝ => z ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ)))
          (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) / (2 * (pe0aDm (n + 1) : ℝ))) x := by
        have := (hasDerivAt_pow (2 * n + 1) x).div_const (2 * (pe0aDm (n + 1) : ℝ))
        simpa using this
      have hx : HasDerivAt (fun z => Φ0 z - pe0aG n z - z ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ)))
          (gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x * (1 - x ^ (2 * n) / (pe0aDm n : ℝ))
          - ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) / (2 * (pe0aDm (n + 1) : ℝ))) x :=
        ((pe0a_Phi0_deriv x).sub (pe0aG_deriv n x)).sub hu
      rw [hx.deriv]
      have h1 : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
      have hphi := pe0a_phi_le x
      have hw : x ^ (2 * n) / (pe0aDm n : ℝ) * (gaussianPDFReal 0 1 x - 1 / 2) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
      have : gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x * (1 - x ^ (2 * n) / (pe0aDm n : ℝ))
          - ((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n) / (2 * (pe0aDm (n + 1) : ℝ))
          = x ^ (2 * n) / (pe0aDm n : ℝ) * (gaussianPDFReal 0 1 x - 1 / 2) := by
        rw [hd]; push_cast; field_simp; ring
      rw [this]; exact hw
  have h0 : Φ0 0 = 0 := by simp [hΦ0]
  have hG0 : pe0aG n 0 = 0 := by simp [pe0aG, pe0aT]
  have hz0 : (0:ℝ) ^ (2 * n + 1) = 0 := zero_pow (by omega)
  have hPhi := pe0a_Phi_eq z
  have e : GwPaper.Nv.Phi z - 1 / 2 - pe0aG n z = Φ0 z - pe0aG n z := by rw [hPhi]; ring
  rw [e]
  have hDz := hD (le_refl (0:ℝ))
  rcases le_total 0 z with h | h
  · have a1 := hD h
    have a2 := hV h
    simp only [h0, hG0, hz0, zero_div, sub_self] at a1 a2
    have : |z| = z := abs_of_nonneg h
    rw [this, abs_le]
    constructor
    · have : 0 ≤ z ^ (2 * n + 1) / (2 * (pe0aDm (n + 1) : ℝ)) := by positivity
      linarith
    · linarith
  · have a1 := hD h
    have a2 := hV h
    simp only [h0, hG0, hz0, zero_div, sub_self] at a1 a2
    have : |z| = -z := abs_of_nonpos h
    rw [this, abs_le]
    have hodd : (-z) ^ (2 * n + 1) = -z ^ (2 * n + 1) := by rw [Odd.neg_pow ⟨n, rfl⟩]
    rw [hodd, neg_div]
    constructor
    · linarith [a2]
    · linarith


private lemma pe0a_phibar_eq (z : ℝ) : chPhibar z = 1 - GwPaper.Nv.Phi z := by
  unfold chPhibar GwPaper.Nv.Phi
  rw [ProbabilityTheory.cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- Error term of the series. -/
def pe0aEr (n : ℕ) (z : ℝ) : ℝ := z ^ (2 * n) * (1 + z ^ 2) / (4 * (pe0aDm (n + 1) : ℝ))

lemma pe0a_Phibar_bd (n : ℕ) (z : ℝ) :
    |chPhibar z - (1 / 2 - pe0aG n z)| ≤ pe0aEr n z := by
  have h := pe0a_Phi_bound n z
  have hdm : (0:ℝ) < pe0aDm (n + 1) := by exact_mod_cast pe0aDm_pos (n + 1)
  have e : chPhibar z - (1 / 2 - pe0aG n z) = -(GwPaper.Nv.Phi z - 1 / 2 - pe0aG n z) := by
    rw [pe0a_phibar_eq]; ring
  rw [e, abs_neg]
  refine h.trans ?_
  unfold pe0aEr
  have h1 : |z| ^ (2 * n + 1) = z ^ (2 * n) * |z| := by
    rw [pow_succ, pow_mul, sq_abs, ← pow_mul]
  have h2 : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  have h3 : 0 ≤ z ^ (2 * n) := by rw [pow_mul]; positivity
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 h3
  nlinarith [mul_pos hdm hdm]

lemma pe0a_Phibar_le (n : ℕ) (z : ℝ) : chPhibar z ≤ 1 / 2 - pe0aG n z + pe0aEr n z := by
  have := (abs_le.1 (pe0a_Phibar_bd n z)).2; linarith

lemma pe0a_Phibar_ge (n : ℕ) (z : ℝ) : 1 / 2 - pe0aG n z - pe0aEr n z ≤ chPhibar z := by
  have := (abs_le.1 (pe0a_Phibar_bd n z)).1; linarith

/-! ## Expressions for the Nv evaluator -/

/-- Nested form `1 + y/(2j+3) (1 + y/(2j+5) (1 + ...))` (`m` levels). -/
def pe0aK (y : NvExpr) : ℕ → ℕ → NvExpr
  | 0, _ => NvExpr.rat 0 1
  | m + 1, j => NvExpr.add (NvExpr.rat 1 1)
      (NvExpr.mul (NvExpr.div y (GwPaper.Nv.natE (2 * j + 3))) (pe0aK y m (j + 1)))

lemma pe0aK_eval (y : NvExpr) (m j : ℕ) :
    (pe0aK y m j).eval = ∑ k ∈ Finset.range m, ∏ i ∈ Finset.range k, (y.eval / (2 * ((j : ℝ) + i) + 3)) := by
  induction m generalizing j with
  | zero => simp [pe0aK, NvExpr.eval]
  | succ m ih =>
    rw [Finset.sum_range_succ', pe0aK]
    simp only [NvExpr.eval, ih, Int.cast_one, Nat.cast_one, div_one, GwPaper.Nv.natE, Finset.prod_range_zero,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_range_succ']
      have hp : ∀ i ∈ Finset.range k, y.eval / (2 * (((j : ℝ) + 1) + (i : ℝ)) + 3) =
          y.eval / (2 * ((j : ℝ) + ((i : ℝ) + 1)) + 3) := by
        intro i _; congr 1; ring
      push_cast
      rw [Finset.prod_congr rfl hp]
      simp only [add_zero]
      ring

lemma pe0a_prod (y : ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range k, (y / (2 * (((0:ℕ) : ℝ) + i) + 3)) = y ^ k / (pe0aDm (k + 1) : ℝ) := by
  induction k with
  | zero => simp [pe0aDm]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hd : (pe0aDm (k + 2) : ℝ) = (2 * ((k + 1 : ℕ) : ℝ) + 1) * pe0aDm (k + 1) := by
      simp [pe0aDm]
    have hpos : (0:ℝ) < pe0aDm (k + 1) := by exact_mod_cast pe0aDm_pos (k + 1)
    rw [hd]
    push_cast
    field_simp
    ring

def pe0aTE (n : ℕ) (x : NvExpr) : NvExpr :=
  NvExpr.mul x (pe0aK (NvExpr.npow x 2) n 0)

lemma pe0aTE_eval (n : ℕ) (x : NvExpr) : (pe0aTE n x).eval = pe0aT n x.eval := by
  unfold pe0aTE pe0aT
  simp only [NvExpr.eval, pe0aK_eval]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pe0a_prod]
  ring

def pe0aGE (n : ℕ) (x : NvExpr) : NvExpr := NvExpr.mul (GwPaper.Nv.gaussPdfE x) (pe0aTE n x)

lemma pe0aGE_eval (n : ℕ) (x : NvExpr) : (pe0aGE n x).eval = pe0aG n x.eval := by
  unfold pe0aGE pe0aG
  simp only [NvExpr.eval, GwPaper.Nv.nv_eval_gaussPdfE, pe0aTE_eval]

/-- `Π_{i<m} y/(2i+1) = y^m/(2m-1)!!` -/
def pe0aPE (y : NvExpr) : ℕ → NvExpr
  | 0 => NvExpr.rat 1 1
  | m + 1 => NvExpr.mul (pe0aPE y m) (NvExpr.div y (GwPaper.Nv.natE (2 * m + 1)))

lemma pe0aPE_eval (y : NvExpr) (m : ℕ) : (pe0aPE y m).eval = y.eval ^ m / (pe0aDm m : ℝ) := by
  induction m with
  | zero => simp [pe0aPE, NvExpr.eval, pe0aDm]
  | succ m ih =>
    have hpos : (0:ℝ) < pe0aDm m := by exact_mod_cast pe0aDm_pos m
    simp only [pe0aPE, NvExpr.eval, ih, GwPaper.Nv.natE, Int.cast_natCast, Nat.cast_one, pe0aDm]
    push_cast
    field_simp
    ring

def pe0aEE (n : ℕ) (x : NvExpr) : NvExpr :=
  NvExpr.mul (NvExpr.div (NvExpr.add (NvExpr.rat 1 1) (NvExpr.npow x 2)) (GwPaper.Nv.natE (4 * (2 * n + 1))))
    (pe0aPE (NvExpr.npow x 2) n)

lemma pe0aEE_eval (n : ℕ) (x : NvExpr) : (pe0aEE n x).eval = pe0aEr n x.eval := by
  have hpos : (0:ℝ) < pe0aDm n := by exact_mod_cast pe0aDm_pos n
  unfold pe0aEE pe0aEr
  simp only [NvExpr.eval, pe0aPE_eval, GwPaper.Nv.natE, Int.cast_natCast, Int.cast_one, Nat.cast_one, div_one]
  have hd : (pe0aDm (n + 1) : ℝ) = (2 * n + 1) * pe0aDm n := by simp [pe0aDm]
  rw [hd, ← pow_mul]
  push_cast
  field_simp

/-- Upper expression for `Φ̄ x`. -/
def pe0aHi (n : ℕ) (x : NvExpr) : NvExpr :=
  NvExpr.add (NvExpr.sub (NvExpr.rat 1 2) (pe0aGE n x)) (pe0aEE n x)

/-- Lower expression for `Φ̄ x`. -/
def pe0aLo (n : ℕ) (x : NvExpr) : NvExpr :=
  NvExpr.sub (NvExpr.sub (NvExpr.rat 1 2) (pe0aGE n x)) (pe0aEE n x)

lemma pe0aHi_ge (n : ℕ) (x : NvExpr) : chPhibar x.eval ≤ (pe0aHi n x).eval := by
  have := pe0a_Phibar_le n x.eval
  simp only [pe0aHi, NvExpr.eval, pe0aGE_eval, pe0aEE_eval]
  norm_num
  linarith

lemma pe0aLo_le (n : ℕ) (x : NvExpr) : (pe0aLo n x).eval ≤ chPhibar x.eval := by
  have := pe0a_Phibar_ge n x.eval
  simp only [pe0aLo, NvExpr.eval, pe0aGE_eval, pe0aEE_eval]
  norm_num
  linarith

/-! ## Cells -/

def pe0aQ0 (k : ℕ) : NvExpr := NvExpr.rat ((k : ℤ) - 80) 10
def pe0aQ1 (k : ℕ) : NvExpr := NvExpr.rat ((k : ℤ) - 79) 10
def pe0aYb : NvExpr := NvExpr.rat 1143372 100000
def pe0aMu : NvExpr := NvExpr.rat 1143372 200000
/-- `c = ȳ - t q₁ - q₁²/ȳ` -/
def pe0aC (tE : NvExpr) (k : ℕ) : NvExpr :=
  NvExpr.sub (NvExpr.sub pe0aYb (NvExpr.mul tE (pe0aQ1 k))) (NvExpr.div (NvExpr.npow (pe0aQ1 k) 2) pe0aYb)
def pe0aCs (tE sE : NvExpr) (k : ℕ) : NvExpr := NvExpr.div (pe0aC tE k) sE
def pe0aW (tE sE : NvExpr) (k : ℕ) : NvExpr :=
  NvExpr.sub (pe0aCs tE sE k) (NvExpr.mul pe0aMu sE)
def pe0aX (tE sE : NvExpr) (k : ℕ) : NvExpr :=
  NvExpr.exp (NvExpr.add (NvExpr.neg (NvExpr.mul pe0aMu (pe0aC tE k)))
    (NvExpr.div (NvExpr.mul (NvExpr.npow pe0aMu 2) (NvExpr.npow sE 2)) (NvExpr.rat 2 1)))

def pe0aCellE (n : ℕ) (tE sE : NvExpr) (k : ℕ) : NvExpr :=
  NvExpr.mul (NvExpr.sub (pe0aHi n (pe0aQ0 k)) (pe0aLo n (pe0aQ1 k)))
    (NvExpr.add (pe0aHi n (pe0aCs tE sE k))
      (NvExpr.mul (pe0aX tE sE k) (NvExpr.sub (NvExpr.rat 1 1) (pe0aLo n (pe0aW tE sE k)))))

lemma pe0a_q0 (k : ℕ) : (pe0aQ0 k).eval = -8 + (k : ℝ) / 10 := by
  simp [pe0aQ0, NvExpr.eval]; ring

lemma pe0a_q1 (k : ℕ) : (pe0aQ1 k).eval = -8 + (k : ℝ) / 10 + 1 / 10 := by
  simp [pe0aQ1, NvExpr.eval]; ring

lemma pe0a_yb : pe0aYb.eval = chYb := by
  simp [pe0aYb, NvExpr.eval, chYb]

lemma pe0a_mu : pe0aMu.eval = chYb / 2 := by
  simp [pe0aMu, NvExpr.eval, chYb]; ring

lemma pe0aPhibar_diff_nonneg {a b : ℝ} (h : a ≤ b) : chPhibar b ≤ chPhibar a := by
  unfold chPhibar
  exact measureReal_mono (Ioi_subset_Ioi h)

lemma pe0a_emg_nonneg (c s μ : ℝ) : 0 ≤ chEmg c s μ := by
  have h1 : 0 ≤ chPhibar (c / s) := measureReal_nonneg
  have h2 : chPhibar (c / s - μ * s) ≤ 1 := measureReal_le_one
  unfold chEmg
  have := Real.exp_pos (-(μ * c) + μ ^ 2 * s ^ 2 / 2)
  have : 0 ≤ Real.exp (-(μ * c) + μ ^ 2 * s ^ 2 / 2) * (1 - chPhibar (c / s - μ * s)) :=
    mul_nonneg this.le (by linarith)
  linarith

lemma pe0a_cell (n k : ℕ) (tE sE : NvExpr) (hk : 80 ≤ k) (ht : 0 ≤ tE.eval) (hs : 0 < sE.eval) :
    chPeCell chYb tE.eval sE.eval k ≤ (pe0aCellE n tE sE k).eval := by
  have hk' : (80 : ℝ) ≤ k := by exact_mod_cast hk
  have hybpos : 0 < chYb := by unfold chYb; norm_num
  have e0 := pe0a_q0 k
  have e1 := pe0a_q1 k
  have hq0nn : 0 ≤ -8 + (k : ℝ) / 10 := by linarith
  have hcell : (pe0aCellE n tE sE k).eval =
      ((pe0aHi n (pe0aQ0 k)).eval - (pe0aLo n (pe0aQ1 k)).eval) *
      ((pe0aHi n (pe0aCs tE sE k)).eval + (pe0aX tE sE k).eval * (1 - (pe0aLo n (pe0aW tE sE k)).eval)) := by
    simp only [pe0aCellE, NvExpr.eval, Int.cast_one, Nat.cast_one, div_one]
  rw [hcell]
  obtain ⟨t, htd⟩ : ∃ t, tE.eval = t := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, sE.eval = s := ⟨_, rfl⟩
  rw [htd] at ht ⊢
  rw [hsd] at hs ⊢
  unfold chPeCell
  dsimp only
  generalize (-8 + (k : ℝ) / 10) = q0 at e0 e1 hq0nn ⊢
  generalize hq1 : q0 + 1 / 10 = q1 at e1 ⊢
  have hq01 : q0 ≤ q1 := by rw [← hq1]; linarith
  have hmin : min (chYb - t * q0 - q0 ^ 2 / chYb) (chYb - t * q1 - q1 ^ 2 / chYb) =
      chYb - t * q1 - q1 ^ 2 / chYb := by
    apply min_eq_right
    have h1 : t * q0 ≤ t * q1 := mul_le_mul_of_nonneg_left hq01 ht
    have h2 : q0 ^ 2 / chYb ≤ q1 ^ 2 / chYb :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hq0nn hq01 2) hybpos.le
    linarith
  rw [hmin]
  generalize hc : chYb - t * q1 - q1 ^ 2 / chYb = c
  have hCe : (pe0aC tE k).eval = c := by
    simp only [pe0aC, NvExpr.eval, e1, pe0a_yb, htd]; exact hc
  have hCs : (pe0aCs tE sE k).eval = c / s := by
    simp only [pe0aCs, NvExpr.eval, hCe, hsd]
  have hWe : (pe0aW tE sE k).eval = c / s - chYb / 2 * s := by
    simp only [pe0aW, NvExpr.eval, hCs, pe0a_mu, hsd]
  have hXe : (pe0aX tE sE k).eval = Real.exp (-(chYb / 2 * c) + (chYb / 2) ^ 2 * s ^ 2 / 2) := by
    simp only [pe0aX, NvExpr.eval, hCe, pe0a_mu, hsd, Int.cast_ofNat, Nat.cast_one, div_one]
  have hP0 := pe0aHi_ge n (pe0aQ0 k)
  have hP1 := pe0aLo_le n (pe0aQ1 k)
  have hA := pe0aHi_ge n (pe0aCs tE sE k)
  have hB := pe0aLo_le n (pe0aW tE sE k)
  rw [e0] at hP0
  rw [e1] at hP1
  rw [hCs] at hA
  rw [hWe] at hB
  have hpd : 0 ≤ chPhibar q0 - chPhibar q1 := by linarith [pe0aPhibar_diff_nonneg hq01]
  have hE0 := pe0a_emg_nonneg c s (chYb / 2)
  have hexp := Real.exp_pos (-(chYb / 2 * c) + (chYb / 2) ^ 2 * s ^ 2 / 2)
  have hEle : chEmg c s (chYb / 2) ≤
      (pe0aHi n (pe0aCs tE sE k)).eval + (pe0aX tE sE k).eval * (1 - (pe0aLo n (pe0aW tE sE k)).eval) := by
    unfold chEmg
    rw [hXe]
    have : Real.exp (-(chYb / 2 * c) + (chYb / 2) ^ 2 * s ^ 2 / 2) * (1 - chPhibar (c / s - chYb / 2 * s)) ≤
        Real.exp (-(chYb / 2 * c) + (chYb / 2) ^ 2 * s ^ 2 / 2) * (1 - (pe0aLo n (pe0aW tE sE k)).eval) :=
      mul_le_mul_of_nonneg_left (by linarith) hexp.le
    linarith
  have hub1 : chPhibar q0 - chPhibar q1 ≤ (pe0aHi n (pe0aQ0 k)).eval - (pe0aLo n (pe0aQ1 k)).eval := by
    linarith
  calc (chPhibar q0 - chPhibar q1) * min 1 (chEmg c s (chYb / 2))
      ≤ (chPhibar q0 - chPhibar q1) * chEmg c s (chYb / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpd
    _ ≤ _ := mul_le_mul hub1 hEle hE0 (by linarith)


/-! ## Covariance expressions (copied from `ChNumCov`) -/

private def pe0a_cB (i : Fin 3) (j : Fin 6) : ℝ :=
  -(∑ a : Fin 3, ∑ b : Fin 3, chRot a i * chRot b i * Real.sqrt (2 * (a : ℝ) + 3) * Real.sqrt (2 * (b : ℝ) + 3) * (chKapR a b j : ℝ))

private lemma pe0a_cAlpha_eq (i : Fin 3) (j : Fin 6) : chAlpha i j = Real.sqrt (2 * (j : ℝ) + 3) * pe0a_cB i j := by
  have h : ∀ a b : Fin 3, chRot a i * chRot b i * chKap a b j = Real.sqrt (2 * (j : ℝ) + 3) *
      (chRot a i * chRot b i * Real.sqrt (2 * (a : ℝ) + 3) * Real.sqrt (2 * (b : ℝ) + 3) * (chKapR a b j : ℝ)) := by
    intro a b
    have ha : (0:ℝ) ≤ 2 * (a : ℝ) + 3 := by positivity
    have hb : (0:ℝ) ≤ 2 * (b : ℝ) + 3 := by positivity
    unfold chKap
    rw [Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha]
    ring
  unfold chAlpha pe0a_cB
  simp_rw [h, ← Finset.mul_sum]
  ring

private lemma pe0a_cCa_eq (i k : Fin 3) : chCa i k = ∑ j : Fin 6, (2 * (j : ℝ) + 3) * pe0a_cB i j * pe0a_cB k j := by
  unfold chCa
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pe0a_cAlpha_eq, pe0a_cAlpha_eq]
  have : (0:ℝ) ≤ 2 * (j : ℝ) + 3 := by positivity
  calc _ = (Real.sqrt (2 * (j:ℝ) + 3) * Real.sqrt (2 * (j:ℝ) + 3)) * pe0a_cB i j * pe0a_cB k j := by ring
    _ = _ := by rw [Real.mul_self_sqrt this]

private lemma pe0a_cCaq_eq (i k : Fin 3) : chCaq i k =
    ∑ a : Fin 3, Real.sqrt (2 * (a : ℝ) + 3) * pe0a_cB i (chI3 a) * chRot a k := by
  unfold chCaq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pe0a_cAlpha_eq]
  have : ((chI3 a : Fin 6) : ℝ) = (a : ℝ) := by simp [chI3]
  rw [this]

private lemma pe0a_hx : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma pe0a_hy : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pe0a_hz : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private lemma pe0a_h105 : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
private lemma pe0a_cs21 : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma pe0a_cs105 : Real.sqrt 105 = Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
private lemma pe0a_h5105 : Real.sqrt 5 * Real.sqrt 105 = 5 * Real.sqrt 21 := by
  rw [← Real.sqrt_mul (by norm_num)]
  rw [show (5:ℝ) * 105 = 5 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma pe0a_cCa00 : chCa 0 0 = ((268052904907219297613056201246444:ℝ)/90635776082481475771154840302055) + ((8052931048505893994216818667808:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [pe0a_cCa_eq, pe0a_cs21]
  simp [Fin.sum_univ_succ, pe0a_cB, chKapR, chRot]
  norm_num
  linear_combination (((4613621290335957476566981476:ℝ)/995997539367928305177525717605)*(Real.sqrt 3)^2 + ((18122776117088018223656959776:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((78809786591766364996875000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((29661715595482163220554850240:ℝ)/1394396555115099627248536004647)*(Real.sqrt 7)^2 + ((13840863871007872429700944428:ℝ)/995997539367928305177525717605)*1) * pe0a_hx + (((119066499657120891375000000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((15931682817382812500000000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((541325675701195031250000000000:ℝ)/15338362106266095899733896051117)*(Real.sqrt 7)^2 + ((316087773862213157490625000000:ℝ)/1394396555115099627248536004647)*1) * pe0a_hy + (((129460279357191481030162713600:ℝ)/15338362106266095899733896051117)*(Real.sqrt 3)*(Real.sqrt 7) + ((2860499323742291941653166464000:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((4615594930434710635865563383360:ℝ)/18127155216496295154230968060411)*1) * pe0a_hz

private lemma pe0a_cCaq00 : chCaq 0 0 = ((29597079967069682275000:ℝ)/66003085127154454239359) * Real.sqrt 5 + ((5978234292407743500000:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [pe0a_cCaq_eq, pe0a_cs105]
  simp [Fin.sum_univ_succ, pe0a_cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((608765651175536775000:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * pe0a_hx + (((1333195214843750000000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * pe0a_hy + (((1449575031166380000000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * pe0a_hz


/-! ## Exact expressions for `t = chCaq 0 0` and `s = chSp 0` -/

def pe0aTexp : NvExpr :=
  NvExpr.add
    (NvExpr.mul (NvExpr.rat 29597079967069682275000 66003085127154454239359) (NvExpr.sqrt (NvExpr.rat 5 1)))
    (NvExpr.mul (NvExpr.rat 5978234292407743500000 66003085127154454239359) (NvExpr.sqrt (NvExpr.rat 105 1)))

def pe0aSexp : NvExpr :=
  NvExpr.sqrt (NvExpr.add (NvExpr.rat 308840887745924328161108096251859358399089716212 283166471009655838718509505066050727872207507265)
    (NvExpr.mul (NvExpr.rat 5695950192056385075776432264248870072970095584 47920479709326372706209300857331661639912039691)
      (NvExpr.sqrt (NvExpr.rat 21 1))))

lemma pe0a_tE : chCaq 0 0 = pe0aTexp.eval := by
  rw [pe0a_cCaq00]
  simp only [pe0aTexp, NvExpr.eval]
  norm_num

lemma pe0a_sE : chSp 0 = pe0aSexp.eval := by
  unfold chSp pe0aSexp
  simp only [NvExpr.eval]
  congr 1
  rw [pe0a_cCa00, pe0a_cCaq00]
  norm_num
  linear_combination (-((29597079967069682275000:ℝ)/66003085127154454239359)^2) * pe0a_hy +
    (-((5978234292407743500000:ℝ)/66003085127154454239359)^2) * pe0a_h105 +
    (-2 * ((29597079967069682275000:ℝ)/66003085127154454239359) * ((5978234292407743500000:ℝ)/66003085127154454239359)) * pe0a_h5105

lemma pe0a_t_nonneg : 0 ≤ pe0aTexp.eval := by
  simp only [pe0aTexp, NvExpr.eval]
  positivity

lemma pe0a_s_pos : 0 < pe0aSexp.eval := by
  simp only [pe0aSexp, NvExpr.eval]
  apply Real.sqrt_pos.mpr
  positivity

lemma pe0a_chunk0 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 80 5).eval ≤ (2 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 80 5)
    (n := 2) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((2:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (2 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk1 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 85 5).eval ≤ (5 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 85 5)
    (n := 5) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((5:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (5 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk2 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 90 5).eval ≤ (472 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 90 5)
    (n := 472) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((472:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (472 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk3 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 95 5).eval ≤ (33003 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 95 5)
    (n := 33003) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((33003:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (33003 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk4 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 100 5).eval ≤ (1168751 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 100 5)
    (n := 1168751) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((1168751:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (1168751 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk5 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 105 5).eval ≤ (18844791 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 105 5)
    (n := 18844791) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((18844791:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (18844791 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk6 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 110 5).eval ≤ (127589733 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 110 5)
    (n := 127589733) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((127589733:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (127589733 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

lemma pe0a_chunk7 :
    (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 115 5).eval ≤ (341679231 : ℝ) / 10 ^ 14 := by
  have h := GwPaper.Nv.nv_le (p := 128) (e := GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) 115 5)
    (n := 341679231) (d := 10 ^ 14) (by decide +kernel)
  have e1 : ((((341679231:ℤ)):ℝ) / ((10 ^ 14 : ℕ) : ℝ)) = (341679231 : ℝ) / 10 ^ 14 := by norm_num
  rw [e1] at h
  exact h

def pe0aBn : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 472
  | 3 => 33003
  | 4 => 1168751
  | 5 => 18844791
  | 6 => 127589733
  | 7 => 341679231
  | _ => 0

lemma pe0a_sum_chunks (F : ℕ → ℝ) (b : ℕ → ℝ) (h : ∀ j, j < 8 → ∑ i ∈ Finset.range 5, F (5 * j + i) ≤ b j) :
    ∑ i ∈ Finset.range 40, F i ≤ ∑ j ∈ Finset.range 8, b j := by
  have key : ∀ m, m ≤ 8 → ∑ i ∈ Finset.range (5 * m), F i ≤ ∑ j ∈ Finset.range m, b j := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 5 * (m + 1) = 5 * m + 5 by ring, Finset.sum_range_add, Finset.sum_range_succ b m]
      exact add_le_add (ih (by omega)) (h m (by omega))
  exact key 8 le_rfl

theorem ch_num_pe_0_80 :
    chPeChunk chYb (chCaq 0 0) (chSp 0) 80 120 ≤ 49 / 10 ^ 7 := by
  rw [pe0a_tE, pe0a_sE]
  unfold chPeChunk
  rw [Finset.sum_Ico_eq_sum_range]
  have hsum : ∑ i ∈ Finset.range (120 - 80), chPeCell chYb pe0aTexp.eval pe0aSexp.eval (80 + i) ≤
      ∑ i ∈ Finset.range 40, (pe0aCellE 150 pe0aTexp pe0aSexp (80 + i)).eval := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact pe0a_cell 150 (80 + i) _ _ (by omega) pe0a_t_nonneg pe0a_s_pos
  refine hsum.trans ?_
  have hch := pe0a_sum_chunks (fun i => (pe0aCellE 150 pe0aTexp pe0aSexp (80 + i)).eval)
    (fun j => ((pe0aBn j : ℕ) : ℝ) / 10 ^ 14) ?_
  · refine hch.trans ?_
    norm_num [Finset.sum_range_succ, pe0aBn]
  · intro j hj
    have e : ∀ j, ∑ i ∈ Finset.range 5, (pe0aCellE 150 pe0aTexp pe0aSexp (80 + (5 * j + i))).eval =
        (GwPaper.Nv.sumFromE (pe0aCellE 150 pe0aTexp pe0aSexp) (80 + 5 * j) 5).eval := by
      intro j
      rw [GwPaper.Nv.nv_eval_sumFromE]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_assoc]
    beta_reduce
    rw [e]
    interval_cases j
    · exact pe0a_chunk0.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk1.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk2.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk3.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk4.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk5.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk6.trans (le_of_eq (by simp [pe0aBn]))
    · exact pe0a_chunk7.trans (le_of_eq (by simp [pe0aBn]))

end GwPaper.Cr
