-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the law of one rotated pair (package)

The pair law `qRot` is a probability vector; on the null it is uniform (`1/4` each; exact for any rounded
constants); for input means `|a₀|, |a₁| ≤ 1/2`, `0 ≤ ρ₀ ≤ 1`, its chi-square against the product law with the ideal
rotated means `m₀ = ρ₀/√2 (c a₀ - s a₁)`, `m₁ = ρ₀/√2 (s a₀ + c a₁)` is at most
`64·4^{-r}(a₀² + a₁²) + 4 (a₀² + a₁²)²` (rounding of the probabilities to `r` bits, and the correlation `O(a₀a₁)`
inside the pair created by the shared identity/swap coin).

Proof plan. Every law of two `±1` variables is `¼(1 + m̃₀ s₀ + m̃₁ s₁ + κ̃ s₀ s₁)` (`sⱼ = sgn vⱼ`). Compute by
`Fintype.sum_prod_type`, `Fintype.sum_bool` and the counts `#{U < τ} = τ` (`τ ≤ 2^r`; as in `yw_simOne_count`):
with `p̃ = τp/2^r`, `ρ̃ = τk/2^r`: `m̃₀ = ρ̃ (p̃ σ_c a₀ - (1-p̃) σ_s a₁)`, `m̃₁ = ρ̃ (p̃ σ_c a₁ + (1-p̃) σ_s a₀)`,
`κ̃ = ρ̃² (2p̃ - 1) a₀ a₁` (`σ_c = sgn c` via `negB`, the fair replacement bits have mean `0`).
Bounds: `|p̃ - |c|/(|c|+|s|)| ≤ 2^{-r}`, `|ρ̃ - ρ₀(|c|+|s|)/√2| ≤ 2^{-r}` (floors; `|c| + |s| ≤ √2` from
`c² + s² = 1`, and `|c| + |s| ≥ 1 > 0`), hence `|m̃ⱼ - mⱼ| ≤ 2^{1-r}(|a₀| + |a₁|)`, `|κ̃| ≤ |a₀a₁|`,
`|m₀ m₁| ≤ (a₀² + a₁²)/4`, `|mⱼ| ≤ 1/2` (Cauchy-Schwarz), so the product law is `≥ 1/16`. Then
`∑ q²/q* - 1 = ∑ (q - q*)²/q* ≤ 16 ∑ (q - q*)² = 4 (α² + β² + γ²)` (orthogonality of `1, s₀, s₁, s₀s₁`),
`α, β` the mean errors, `γ = κ̃ - m₀ m₁`; `α² ≤ 8·4^{-r}(a₀² + a₁²)`, `γ² ≤ (a₀² + a₁²)²`.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw


private lemma ywrp_sum_lt (N τ : ℕ) :
    ∑ K : Fin N, (if K.val < τ then (1 : ℝ) else 0) = (min τ N : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < τ then (1 : ℝ) else 0) N, Finset.sum_boole]
  congr 1
  have : (Finset.range N).filter (fun i => i < τ) = Finset.range (min τ N) := by
    ext i; simp [lt_min_iff, and_comm]
  rw [this]; simp

private lemma ywrp_sum_ite (N τ : ℕ) (A B : ℝ) :
    ∑ K : Fin N, (if K.val < τ then A else B) = (min τ N : ℕ) * A + (N - (min τ N : ℕ)) * B := by
  have h : ∀ K : Fin N, (if K.val < τ then A else B) = B + (if K.val < τ then (1 : ℝ) else 0) * (A - B) := by
    intro K; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ywrp_sum_lt]
  simp; ring

private lemma ywrp_inner (N τ : ℕ) (x y : Bool) :
    ∑ K : Fin N, ∑ f : Bool, (if (if K.val < τ then x else f) = y then (1 : ℝ) else 0)
      = 2 * (min τ N : ℕ) * (if x = y then 1 else 0) + (N - (min τ N : ℕ)) := by
  have h : ∀ K : Fin N, ∑ f : Bool, (if (if K.val < τ then x else f) = y then (1 : ℝ) else 0)
      = if K.val < τ then 2 * (if x = y then (1:ℝ) else 0) else 1 := by
    intro K
    by_cases hK : K.val < τ
    · simp [hK]
    · simp [hK]
  simp_rw [h]
  rw [ywrp_sum_ite]; ring


private lemma ywrp_pair (N τk : ℕ) (x y : Bool) (v : Bool × Bool) :
    ∑ K0 : Fin N, ∑ K1 : Fin N, ∑ f0 : Bool, ∑ f1 : Bool,
      (if ((if K0.val < τk then x else f0), (if K1.val < τk then y else f1)) = v then (1 : ℝ) else 0)
    = (2 * (min τk N : ℕ) * (if x = v.1 then 1 else 0) + (N - (min τk N : ℕ))) *
      (2 * (min τk N : ℕ) * (if y = v.2 then 1 else 0) + (N - (min τk N : ℕ))) := by
  have e : ∀ (K0 K1 : Fin N) (f0 f1 : Bool),
      (if ((if K0.val < τk then x else f0), (if K1.val < τk then y else f1)) = v then (1 : ℝ) else 0)
      = (if (if K0.val < τk then x else f0) = v.1 then (1 : ℝ) else 0) *
        (if (if K1.val < τk then y else f1) = v.2 then (1 : ℝ) else 0) := by
    intro K0 K1 f0 f1
    generalize (if K0.val < τk then x else f0) = a
    generalize (if K1.val < τk then y else f1) = b
    rcases v with ⟨v1, v2⟩
    cases a <;> cases b <;> cases v1 <;> cases v2 <;> simp
  simp_rw [e]
  have h2 : ∀ K0 : Fin N, ∑ K1 : Fin N, ∑ f0 : Bool, ∑ f1 : Bool,
      (if (if K0.val < τk then x else f0) = v.1 then (1 : ℝ) else 0) *
        (if (if K1.val < τk then y else f1) = v.2 then (1 : ℝ) else 0)
      = (∑ f0 : Bool, (if (if K0.val < τk then x else f0) = v.1 then (1 : ℝ) else 0)) *
        ∑ K1 : Fin N, ∑ f1 : Bool, (if (if K1.val < τk then y else f1) = v.2 then (1 : ℝ) else 0) := by
    intro K0
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun f0 _ => ?_)
    simp only [Finset.mul_sum]
  simp_rw [h2]
  rw [← Finset.sum_mul, ywrp_inner, ywrp_inner]


private noncomputable def ywC (N kk : ℕ) (x y : Bool) : ℝ :=
  2 * (kk : ℝ) * (if x = y then 1 else 0) + ((N : ℝ) - (kk : ℝ))

private lemma ywrp_cnt (τp τk r : ℕ) (fc fs : Bool) (u v : Bool × Bool) :
    (∑ w : Fin (2 ^ r) × Fin (2 ^ r) × Fin (2 ^ r) × Bool × Bool,
        if rotOne τp τk fc fs u w = v then (1 : ℝ) else 0)
    = ((min τp (2 ^ r) : ℕ) : ℝ) *
        (ywC (2 ^ r) (min τk (2 ^ r)) (xor u.1 fc) v.1 * ywC (2 ^ r) (min τk (2 ^ r)) (xor u.2 fc) v.2)
      + (((2 ^ r : ℕ) : ℝ) - ((min τp (2 ^ r) : ℕ) : ℝ)) *
        (ywC (2 ^ r) (min τk (2 ^ r)) (xor u.2 (!fs)) v.1 * ywC (2 ^ r) (min τk (2 ^ r)) (xor u.1 fs) v.2) := by
  simp only [Fintype.sum_prod_type]
  have h : ∀ S : Fin (2 ^ r), (∑ K0 : Fin (2 ^ r), ∑ K1 : Fin (2 ^ r), ∑ f0 : Bool, ∑ f1 : Bool,
      if rotOne τp τk fc fs u (S, K0, K1, f0, f1) = v then (1 : ℝ) else 0)
      = if S.val < τp then
        (ywC (2 ^ r) (min τk (2 ^ r)) (xor u.1 fc) v.1 * ywC (2 ^ r) (min τk (2 ^ r)) (xor u.2 fc) v.2)
        else
        (ywC (2 ^ r) (min τk (2 ^ r)) (xor u.2 (!fs)) v.1 * ywC (2 ^ r) (min τk (2 ^ r)) (xor u.1 fs) v.2) := by
    intro S
    by_cases hS : S.val < τp
    · simp only [hS, ite_true]
      refine Eq.trans ?_ (ywrp_pair (2 ^ r) τk (xor u.1 fc) (xor u.2 fc) v)
      simp only [rotOne, hS, ite_true]
    · simp only [hS, ite_false]
      refine Eq.trans ?_ (ywrp_pair (2 ^ r) τk (xor u.2 (!fs)) (xor u.1 fs) v)
      simp only [rotOne, hS, ite_false]
  simp_rw [h]
  rw [ywrp_sum_ite]


private noncomputable def ywsg (b : Bool) : ℝ := if b then -1 else 1

private lemma ywrp_qRot_eq (τp τk r : ℕ) (fc fs : Bool) (a₀ a₁ : ℝ) (v : Bool × Bool) :
    qRot τp τk r fc fs a₀ a₁ v =
      (1 + (((min τk (2 ^ r) : ℕ) : ℝ) / 2 ^ r) *
              ((((min τp (2 ^ r) : ℕ) : ℝ) / 2 ^ r) * ywsg fc * a₀
                - (1 - ((min τp (2 ^ r) : ℕ) : ℝ) / 2 ^ r) * ywsg fs * a₁) * sgn v.1
         + (((min τk (2 ^ r) : ℕ) : ℝ) / 2 ^ r) *
              ((((min τp (2 ^ r) : ℕ) : ℝ) / 2 ^ r) * ywsg fc * a₁
                + (1 - ((min τp (2 ^ r) : ℕ) : ℝ) / 2 ^ r) * ywsg fs * a₀) * sgn v.2
         + (((min τk (2 ^ r) : ℕ) : ℝ) / 2 ^ r) ^ 2 * (2 * (((min τp (2 ^ r) : ℕ) : ℝ) / 2 ^ r) - 1) * a₀ * a₁
              * sgn v.1 * sgn v.2) / 4 := by
  unfold qRot
  simp only [ywrp_cnt]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ywC]
  generalize ((min τp (2 ^ r) : ℕ) : ℝ) = P
  generalize ((min τk (2 ^ r) : ℕ) : ℝ) = Q
  have hN : (2 : ℝ) ^ r ≠ 0 := by positivity
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rcases v with ⟨v1, v2⟩
  cases fc <;> cases fs <;> cases v1 <;> cases v2 <;> simp [sgn, ywsg] <;> field_simp <;> ring


private lemma ywrp_term (q qs : ℝ) (h : 1 / 16 ≤ qs) : q ^ 2 / qs ≤ 2 * q - qs + 16 * (q - qs) ^ 2 := by
  have hq : 0 < qs := by linarith
  have e : q ^ 2 / qs = 2 * q - qs + (q - qs) ^ 2 / qs := by field_simp; ring
  have : (q - qs) ^ 2 / qs ≤ 16 * (q - qs) ^ 2 := by
    rw [div_le_iff₀ hq]; nlinarith [sq_nonneg (q - qs)]
  linarith

private lemma ywrp_chi_sum (M0 M1 K m0 m1 : ℝ) (h0 : |m0| ≤ 1 / 2) (h1 : |m1| ≤ 1 / 2) :
    ∑ v : Bool × Bool, ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4) ^ 2 /
      ((1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)) - 1 ≤
    4 * ((M0 - m0) ^ 2 + (M1 - m1) ^ 2 + (K - m0 * m1) ^ 2) := by
  have hs : ∀ (m : ℝ), |m| ≤ 1 / 2 → ∀ b : Bool, 1 / 4 ≤ (1 + m * sgn b) / 2 := by
    intro m hm b
    have := abs_le.mp hm
    cases b <;> simp only [sgn] <;> simp <;> linarith
  have hq : ∀ v : Bool × Bool, 1 / 16 ≤ (1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2) := by
    intro v; nlinarith [hs m0 h0 v.1, hs m1 h1 v.2]
  have h1' := Finset.sum_le_sum (s := (Finset.univ : Finset (Bool × Bool)))
    (f := fun v : Bool × Bool => ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4) ^ 2 /
      ((1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)))
    (g := fun v : Bool × Bool =>
      2 * ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4)
        - (1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)
        + 16 * ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4
              - (1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)) ^ 2)
    (fun v _ => ywrp_term _ _ (hq v))
  have h2 : ∑ v : Bool × Bool,
      (2 * ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4)
        - (1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)
        + 16 * ((1 + M0 * sgn v.1 + M1 * sgn v.2 + K * sgn v.1 * sgn v.2) / 4
              - (1 + m0 * sgn v.1) / 2 * ((1 + m1 * sgn v.2) / 2)) ^ 2)
      = 1 + 4 * ((M0 - m0) ^ 2 + (M1 - m1) ^ 2 + (K - m0 * m1) ^ 2) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, sgn]
    simp
    ring
  linarith


private lemma ywrp_abs_le_half (m : ℝ) (h : m ^ 2 ≤ 1 / 4) : |m| ≤ 1 / 2 := by
  by_contra hc
  have hc := not_le.mp hc
  have := abs_nonneg m
  nlinarith [sq_abs m]

private lemma ywrp_m_bd (c s ρ₀ a₀ a₁ : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1)
    (h₀ : |a₀| ≤ 1 / 2) (h₁ : |a₁| ≤ 1 / 2) :
    |ρ₀ / Real.sqrt 2 * (c * a₀ - s * a₁)| ≤ 1 / 2 ∧ |ρ₀ / Real.sqrt 2 * (s * a₀ + c * a₁)| ≤ 1 / 2 ∧
    |ρ₀ / Real.sqrt 2 * (c * a₀ - s * a₁) * (ρ₀ / Real.sqrt 2 * (s * a₀ + c * a₁))| ≤ (a₀ ^ 2 + a₁ ^ 2) / 4 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (ρ₀ / Real.sqrt 2) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, hsq]; nlinarith
  have ha0 : a₀ ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp h₀]
  have ha1 : a₁ ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp h₁]
  set t := ρ₀ / Real.sqrt 2 with htdef
  have hxy : (c * a₀ - s * a₁) ^ 2 + (s * a₀ + c * a₁) ^ 2 = a₀ ^ 2 + a₁ ^ 2 := by
    have : (c * a₀ - s * a₁) ^ 2 + (s * a₀ + c * a₁) ^ 2 = (c ^ 2 + s ^ 2) * (a₀ ^ 2 + a₁ ^ 2) := by ring
    rw [this, hcs]; ring
  have hS : 0 ≤ a₀ ^ 2 + a₁ ^ 2 := by positivity
  have hm : (t * (c * a₀ - s * a₁)) ^ 2 + (t * (s * a₀ + c * a₁)) ^ 2 ≤ (a₀ ^ 2 + a₁ ^ 2) / 2 := by
    have : (t * (c * a₀ - s * a₁)) ^ 2 + (t * (s * a₀ + c * a₁)) ^ 2 = t ^ 2 * (a₀ ^ 2 + a₁ ^ 2) := by
      rw [← hxy]; ring
    rw [this]; nlinarith
  refine ⟨ywrp_abs_le_half _ ?_, ywrp_abs_le_half _ ?_, ?_⟩
  · nlinarith [sq_nonneg (t * (s * a₀ + c * a₁))]
  · nlinarith [sq_nonneg (t * (c * a₀ - s * a₁))]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t * (c * a₀ - s * a₁) - t * (s * a₀ + c * a₁)),
      sq_nonneg (t * (c * a₀ - s * a₁) + t * (s * a₀ + c * a₁))]

private lemma ywrp_prod_err (ε x x' y y' : ℝ) (hε : 0 ≤ ε) (hx : x ≤ 1) (hx' : 0 ≤ x') (hy : y ≤ 1)
    (hy' : 0 ≤ y') (hxx : x' ≤ x) (hxx2 : x - x' ≤ ε) (hyy : y' ≤ y) (hyy2 : y - y' ≤ ε) :
    |x' * y' - x * y| ≤ 2 * ε ∧ |x' * (1 - y') - x * (1 - y)| ≤ 2 * ε := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hyy)
  have h2 := mul_nonneg (sub_nonneg.2 hxx) (sub_nonneg.2 (hyy.trans hy))
  have h3 := mul_nonneg hx0 (sub_nonneg.2 hyy)
  have h4 := mul_nonneg (sub_nonneg.2 hxx) hy'
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith


private lemma ywrp_aux (k p : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |k * (2 * p - 1)| ≤ 1 := by
  have h1 := mul_nonneg hk0 hp0
  have h2 := mul_nonneg hk0 (sub_nonneg.2 hp1)
  rw [abs_le]; constructor <;> nlinarith

private lemma ywrp_sq2 (u v X Y ε : ℝ) (hX : X ^ 2 ≤ 4 * ε ^ 2) (hY : Y ^ 2 ≤ 4 * ε ^ 2) :
    (u * X + v * Y) ^ 2 ≤ 2 * u ^ 2 * (4 * ε ^ 2) + 2 * v ^ 2 * (4 * ε ^ 2) := by
  have f1 : u ^ 2 * X ^ 2 ≤ u ^ 2 * (4 * ε ^ 2) := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
  have f2 : v ^ 2 * Y ^ 2 ≤ v ^ 2 * (4 * ε ^ 2) := mul_le_mul_of_nonneg_left hY (sq_nonneg _)
  nlinarith [sq_nonneg (u * X - v * Y)]

private lemma ywrp_a01 (a₀ a₁ : ℝ) : |a₀ * a₁| ≤ (a₀ ^ 2 + a₁ ^ 2) / 2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a₀ - a₁), sq_nonneg (a₀ + a₁)]

private lemma ywrp_gam (kt pt a₀ a₁ mm : ℝ) (hpt0 : 0 ≤ pt) (hpt1 : pt ≤ 1) (hkt0 : 0 ≤ kt) (hkt1 : kt ≤ 1)
    (hmm : |mm| ≤ (a₀ ^ 2 + a₁ ^ 2) / 4) :
    (kt ^ 2 * (2 * pt - 1) * a₀ * a₁ - mm) ^ 2 ≤ (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by
  have hk2 : kt ^ 2 ≤ 1 := by nlinarith
  have hc : |kt ^ 2 * (2 * pt - 1)| ≤ 1 := ywrp_aux (kt ^ 2) pt (sq_nonneg kt) hk2 hpt0 hpt1
  have hK : |kt ^ 2 * (2 * pt - 1) * a₀ * a₁| ≤ (a₀ ^ 2 + a₁ ^ 2) / 2 := by
    have : kt ^ 2 * (2 * pt - 1) * a₀ * a₁ = (kt ^ 2 * (2 * pt - 1)) * (a₀ * a₁) := by ring
    rw [this, abs_mul]
    calc |kt ^ 2 * (2 * pt - 1)| * |a₀ * a₁| ≤ 1 * |a₀ * a₁| :=
          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ (a₀ ^ 2 + a₁ ^ 2) / 2 := by linarith [ywrp_a01 a₀ a₁]
  have hS : 0 ≤ a₀ ^ 2 + a₁ ^ 2 := by positivity
  have h1 := abs_le.mp hK
  have h2 := abs_le.mp hmm
  exact sq_le_sq' (by linarith) (by linarith)

private lemma ywrp_err (pt kt ps rs sc ss ε a₀ a₁ m₀ m₁ : ℝ)
    (hε : 0 ≤ ε) (hsc : sc ^ 2 = 1) (hss : ss ^ 2 = 1)
    (hm0 : m₀ = rs * (ps * sc * a₀ - (1 - ps) * ss * a₁)) (hm1 : m₁ = rs * (ps * sc * a₁ + (1 - ps) * ss * a₀))
    (hpt0 : 0 ≤ pt) (hptps : pt ≤ ps) (hps1 : ps ≤ 1) (hε1 : ps - pt ≤ ε)
    (hkt0 : 0 ≤ kt) (hktrs : kt ≤ rs) (hrs1 : rs ≤ 1) (hε2 : rs - kt ≤ ε)
    (hmm : |m₀ * m₁| ≤ (a₀ ^ 2 + a₁ ^ 2) / 4) :
    (kt * (pt * sc * a₀ - (1 - pt) * ss * a₁) - m₀) ^ 2 + (kt * (pt * sc * a₁ + (1 - pt) * ss * a₀) - m₁) ^ 2
      + (kt ^ 2 * (2 * pt - 1) * a₀ * a₁ - m₀ * m₁) ^ 2 ≤ 16 * ε ^ 2 * (a₀ ^ 2 + a₁ ^ 2) + (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by
  obtain ⟨hX, hY⟩ := ywrp_prod_err ε rs kt ps pt hε hrs1 hkt0 hps1 hpt0 hktrs hε2 hptps hε1
  have hX2 : (kt * pt - rs * ps) ^ 2 ≤ 4 * ε ^ 2 := by
    have := sq_le_sq' (abs_le.mp hX).1 (abs_le.mp hX).2; nlinarith
  have hY2 : (kt * (1 - pt) - rs * (1 - ps)) ^ 2 ≤ 4 * ε ^ 2 := by
    have := sq_le_sq' (abs_le.mp hY).1 (abs_le.mp hY).2; nlinarith
  have hα : kt * (pt * sc * a₀ - (1 - pt) * ss * a₁) - m₀
      = sc * a₀ * (kt * pt - rs * ps) + (-(ss * a₁)) * (kt * (1 - pt) - rs * (1 - ps)) := by
    rw [hm0]; ring
  have hβ : kt * (pt * sc * a₁ + (1 - pt) * ss * a₀) - m₁
      = sc * a₁ * (kt * pt - rs * ps) + (ss * a₀) * (kt * (1 - pt) - rs * (1 - ps)) := by
    rw [hm1]; ring
  have hα2 := ywrp_sq2 (sc * a₀) (-(ss * a₁)) _ _ ε hX2 hY2
  have hβ2 := ywrp_sq2 (sc * a₁) (ss * a₀) _ _ ε hX2 hY2
  have e1 : (sc * a₀) ^ 2 = a₀ ^ 2 := by rw [mul_pow, hsc]; ring
  have e2 : (-(ss * a₁)) ^ 2 = a₁ ^ 2 := by rw [neg_sq, mul_pow, hss]; ring
  have e3 : (sc * a₁) ^ 2 = a₁ ^ 2 := by rw [mul_pow, hsc]; ring
  have e4 : (ss * a₀) ^ 2 = a₀ ^ 2 := by rw [mul_pow, hss]; ring
  rw [e1, e2] at hα2
  rw [e3, e4] at hβ2
  rw [← hα] at hα2
  rw [← hβ] at hβ2
  have hγ := ywrp_gam kt pt a₀ a₁ (m₀ * m₁) hpt0 (hptps.trans hps1) hkt0 (hktrs.trans hrs1) hmm
  linarith


private lemma ywrp_sgn (x : ℝ) : ywsg (negB x) ^ 2 = 1 ∧ ywsg (negB x) * |x| = x := by
  unfold ywsg negB
  by_cases h : x < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

set_option maxHeartbeats 2000000 in
private lemma ywrp_chi_core (c s ρ₀ a₀ a₁ : ℝ) (r : ℕ) (hcs : c ^ 2 + s ^ 2 = 1) (hρ0 : 0 ≤ ρ₀)
    (hρ1 : ρ₀ ≤ 1) (h₀ : |a₀| ≤ 1 / 2) (h₁ : |a₁| ≤ 1 / 2) :
    ∑ v : Bool × Bool,
        qRot ⌊(2 : ℝ) ^ r * (|c| / (|c| + |s|))⌋₊ ⌊(2 : ℝ) ^ r * (ρ₀ * (|c| + |s|) / Real.sqrt 2)⌋₊ r
            (negB c) (negB s) a₀ a₁ v ^ 2 /
          ((1 + ρ₀ / Real.sqrt 2 * (c * a₀ - s * a₁) * sgn v.1) / 2 *
            ((1 + ρ₀ / Real.sqrt 2 * (s * a₀ + c * a₁) * sgn v.2) / 2))
        - 1 ≤ 64 / 4 ^ r * (a₀ ^ 2 + a₁ ^ 2) + 4 * (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by
  obtain ⟨hm0b, hm1b, hmmb⟩ := ywrp_m_bd c s ρ₀ a₀ a₁ hcs hρ0 hρ1 h₀ h₁
  have hN1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hNpos : (0 : ℝ) < 2 ^ r := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hAB : |c| ^ 2 + |s| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact hcs
  have hA0 := abs_nonneg c
  have hB0 := abs_nonneg s
  have hW1 : 1 ≤ |c| + |s| := by nlinarith [mul_nonneg hA0 hB0]
  have hW2 : |c| + |s| ≤ Real.sqrt 2 :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (|c| - |s|)]))
  have hWpos : 0 < |c| + |s| := by linarith
  obtain ⟨ps, hps⟩ : ∃ ps, ps = |c| / (|c| + |s|) := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = ρ₀ * (|c| + |s|) / Real.sqrt 2 := ⟨_, rfl⟩
  rw [← hps, ← hrs]
  have hps0 : 0 ≤ ps := by rw [hps]; positivity
  have hps1 : ps ≤ 1 := by rw [hps, div_le_one hWpos]; linarith
  have hrs0 : 0 ≤ rs := by rw [hrs]; positivity
  have hrs1 : rs ≤ 1 := by
    rw [hrs, div_le_one hs2]; nlinarith [mul_le_mul_of_nonneg_right hρ1 hWpos.le]
  obtain ⟨τp, hτp⟩ : ∃ τp, τp = ⌊(2 : ℝ) ^ r * ps⌋₊ := ⟨_, rfl⟩
  obtain ⟨τk, hτk⟩ : ∃ τk, τk = ⌊(2 : ℝ) ^ r * rs⌋₊ := ⟨_, rfl⟩
  have hτp1 : (τp : ℝ) ≤ 2 ^ r * ps := by rw [hτp]; exact Nat.floor_le (by positivity)
  have hτp2 : (2 : ℝ) ^ r * ps < (τp : ℝ) + 1 := by rw [hτp]; exact Nat.lt_floor_add_one _
  have hτk1 : (τk : ℝ) ≤ 2 ^ r * rs := by rw [hτk]; exact Nat.floor_le (by positivity)
  have hτk2 : (2 : ℝ) ^ r * rs < (τk : ℝ) + 1 := by rw [hτk]; exact Nat.lt_floor_add_one _
  have hτpN : τp ≤ 2 ^ r := by
    rw [hτp]; apply Nat.floor_le_of_le; push_cast; exact mul_le_of_le_one_right hNpos.le hps1
  have hτkN : τk ≤ 2 ^ r := by
    rw [hτk]; apply Nat.floor_le_of_le; push_cast; exact mul_le_of_le_one_right hNpos.le hrs1
  rw [← hτp, ← hτk]
  simp only [ywrp_qRot_eq, min_eq_left hτpN, min_eq_left hτkN]
  obtain ⟨hsc, hcsc⟩ := ywrp_sgn c
  obtain ⟨hss, hsss⟩ := ywrp_sgn s
  have e1 : rs * ps = ρ₀ / Real.sqrt 2 * |c| := by
    rw [hrs, hps]; field_simp
  have e2 : rs * (1 - ps) = ρ₀ / Real.sqrt 2 * |s| := by
    rw [hrs, hps]; field_simp; ring
  have hm0 : ρ₀ / Real.sqrt 2 * (c * a₀ - s * a₁)
      = rs * (ps * ywsg (negB c) * a₀ - (1 - ps) * ywsg (negB s) * a₁) := by
    linear_combination (-(ρ₀ / Real.sqrt 2 * a₀)) * hcsc + (ρ₀ / Real.sqrt 2 * a₁) * hsss
      + (-(a₀ * ywsg (negB c))) * e1 + (a₁ * ywsg (negB s)) * e2
  have hm1 : ρ₀ / Real.sqrt 2 * (s * a₀ + c * a₁)
      = rs * (ps * ywsg (negB c) * a₁ + (1 - ps) * ywsg (negB s) * a₀) := by
    linear_combination (-(ρ₀ / Real.sqrt 2 * a₀)) * hsss + (-(ρ₀ / Real.sqrt 2 * a₁)) * hcsc
      + (-(a₀ * ywsg (negB s))) * e2 + (-(a₁ * ywsg (negB c))) * e1
  refine (ywrp_chi_sum _ _ _ _ _ hm0b hm1b).trans ?_
  have hpt0 : 0 ≤ (τp : ℝ) / 2 ^ r := by positivity
  have hkt0 : 0 ≤ (τk : ℝ) / 2 ^ r := by positivity
  have hptps : (τp : ℝ) / 2 ^ r ≤ ps := by rw [div_le_iff₀ hNpos]; linarith
  have hktrs : (τk : ℝ) / 2 ^ r ≤ rs := by rw [div_le_iff₀ hNpos]; linarith
  have hε1 : ps - (τp : ℝ) / 2 ^ r ≤ 1 / 2 ^ r := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
  have hε2 : rs - (τk : ℝ) / 2 ^ r ≤ 1 / 2 ^ r := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
  have hmm : |ρ₀ / Real.sqrt 2 * (c * a₀ - s * a₁) * (ρ₀ / Real.sqrt 2 * (s * a₀ + c * a₁))|
      ≤ (a₀ ^ 2 + a₁ ^ 2) / 4 := hmmb
  rw [hm0, hm1] at hmm ⊢
  have key := ywrp_err ((τp : ℝ) / 2 ^ r) ((τk : ℝ) / 2 ^ r) ps rs (ywsg (negB c)) (ywsg (negB s))
    (1 / 2 ^ r) a₀ a₁ _ _ (by positivity) hsc hss rfl rfl hpt0 hptps hps1 hε1 hkt0 hktrs hrs1 hε2 hmm
  have h4 : (64 : ℝ) / 4 ^ r = 64 * (1 / 2 ^ r) ^ 2 := by
    rw [div_pow, one_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 r, pow_mul]
    field_simp
  rw [h4]
  linarith [key]

theorem yw_qRot_sum (τp τk r : ℕ) (fc fs : Bool) (a₀ a₁ : ℝ) : ∑ v, qRot τp τk r fc fs a₀ a₁ v = 1 := by
  simp only [ywrp_qRot_eq, Fintype.sum_prod_type, Fintype.sum_bool, sgn]
  norm_num
  ring

theorem yw_qRot_nonneg (τp τk r : ℕ) (fc fs : Bool) {a₀ a₁ : ℝ} (h₀ : |a₀| ≤ 1) (h₁ : |a₁| ≤ 1)
    (v : Bool × Bool) : 0 ≤ qRot τp τk r fc fs a₀ a₁ v := by
  have hp : ∀ (a : ℝ), |a| ≤ 1 → ∀ b : Bool, 0 ≤ (1 + a * sgn b) / 2 := by
    intro a ha b
    have := abs_le.mp ha
    cases b <;> simp only [sgn] <;> simp <;> linarith
  unfold qRot
  refine Finset.sum_nonneg (fun u _ => ?_)
  refine mul_nonneg (mul_nonneg (hp _ h₀ u.1) (hp _ h₁ u.2)) (div_nonneg (Finset.sum_nonneg (fun w _ => ?_)) (by positivity))
  split_ifs <;> norm_num

theorem yw_qRot_null (τp τk r : ℕ) (fc fs : Bool) (v : Bool × Bool) : qRot τp τk r fc fs 0 0 v = 1 / 4 := by
  rw [ywrp_qRot_eq]; simp

theorem yw_qRot_chi (m : ℕ) (δ : ℝ × ℝ × ℝ) {ρ₀ : ℝ} (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ ≤ 1) (r : ℕ) (l : Fin (m ^ 3))
    {a₀ a₁ : ℝ} (h₀ : |a₀| ≤ 1 / 2) (h₁ : |a₁| ≤ 1 / 2) :
    ∑ v : Bool × Bool,
        qRot (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
            (negB (Real.sin (cphaseR m δ l))) a₀ a₁ v ^ 2 /
          ((1 + ρ₀ / Real.sqrt 2 * (Real.cos (cphaseR m δ l) * a₀ - Real.sin (cphaseR m δ l) * a₁) * sgn v.1) / 2 *
            ((1 + ρ₀ / Real.sqrt 2 * (Real.sin (cphaseR m δ l) * a₀ + Real.cos (cphaseR m δ l) * a₁) * sgn v.2) / 2))
        - 1 ≤ 64 / 4 ^ r * (a₀ ^ 2 + a₁ ^ 2) + 4 * (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by
  have := ywrp_chi_core (Real.cos (cphaseR m δ l)) (Real.sin (cphaseR m δ l)) ρ₀ a₀ a₁ r
    (Real.cos_sq_add_sin_sq _) hρ0 hρ1 h₀ h₁
  unfold rotTauP rotTauK
  exact this

end GwPaper.Yw
