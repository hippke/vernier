-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxThinMom
import GwPaper.YwFinProd

/-!
# Yx: thinned copies versus independent copies (chi-square and test bound) (package)

Per coordinate, with `α = a / 2^q`, `|a| ≤ 1/2`, `K ≤ 2^q`: the chi-square of the thinned law
`p(s) = 2^{-K}(1 + α ∑ s_k)` against the independent law `q(s) = ∏_k (1 + α s_k)/2` is at most `2 a⁴ / 4^q`
(checked numerically, worst ratio 0.23). Hence for every test with values in `[0,1]`
the thinned copies and independent copies with means `a/2^q` differ by at most `½ √(exp(2 ∑_j a_j⁴ / 4^q) - 1)`.

Proof plan.
* `yx_thin_chi_coord`: `K |α| ≤ |a| ≤ 1/2` (`K ≤ 2^q`). Lower bound `q(s) ≥ 2^{-K} (1 - |α|)^K ≥ 2^{-K} (1 - K|α|) ≥ 2^{-K}/2`
  (`Finset.prod_le_prod`, `one_add_mul_le_pow` (Bernoulli) with `-|α| ≥ -2`). Both laws sum to `1`
  (`yx_thin_sum_lin`, `yx_thin_sum_prod`, divided by `2^K`), so `∑ p²/q - 1 = ∑ (p - q)²/q`
  (`Finset.sum_sub_distrib`, `div_add_div_same`, `field_simp`; positivity of `q`) `≤ 2 · 2^K ∑ (p - q)²`
  (`div_le_iff₀`, the lower bound) `= 2 · 2^{-K} ∑ (∏(1+α s) - 1 - α ∑ s)² = 2 ((1+α²)^K - 1 - K α²)` (`yx_thin_mom`).
  With `x = K α² ≤ 1/4`: `(1 + α²)^K ≤ exp(K α²)` (`Real.add_one_le_exp`, `Real.exp_natCast_mul`/`pow_le_pow_left`) and
  `exp x ≤ 1 + x + x²` for `|x| ≤ 1` (`Real.abs_exp_sub_one_sub_id_le`), so the bound is `2 x² = 2 K² a⁴ / 16^q ≤ 2 a⁴/4^q`
  (`K² ≤ 4^q`: `pow_le_pow_left`, `(4:ℝ)^q = ((2:ℝ)^q)^2`).
* `yx_thin_tv`: reindex `v : Fin K → CIdx m → Bool` as `CIdx m → (Fin K → Bool)` (`Equiv.piComm`, `Fintype.sum_equiv`);
  then `thinLaw` and `copyLaw` are product laws over `j` with factors `p j`, `q j` as above
  (`copyLaw = ∏_k ∏_j = ∏_j ∏_k`: `Finset.prod_comm`; `prodLaw`). Apply `yw_prod_test_le` (YwFinProd) with
  `ι = CIdx m`, `α = Fin K → Bool`: positivity (`q > 0`), `p ≥ 0` (`1 + α ∑ s ≥ 1 - K|α| ≥ 1/2`), masses `1`; then
  `Real.exp_le_exp`, `Real.sqrt_le_sqrt` and `yx_thin_chi_coord` summed (`Finset.sum_le_sum`, `Finset.sum_div`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra

namespace GwPaper.Yw

private lemma yx_tc_prod_half (K : ℕ) (α : ℝ) (s : Fin K → Bool) :
    ∏ k, (1 + α * sgn (s k)) / 2 = (∏ k, (1 + α * sgn (s k))) / 2 ^ K := by
  rw [Finset.prod_div_distrib]; simp

private lemma yx_tc_lower (K : ℕ) (α : ℝ) (hα : (K : ℝ) * |α| ≤ 1 / 2) (hα1 : |α| ≤ 1 / 2)
    (s : Fin K → Bool) : 1 / 2 ≤ ∏ k, (1 + α * sgn (s k)) := by
  have h1 : ∀ k, 1 - |α| ≤ 1 + α * sgn (s k) := by
    intro k
    have : α * sgn (s k) ≥ -|α| := by
      cases s k <;> simp [sgn] <;> [exact le_abs_self α; exact neg_abs_le α]
    linarith
  have h2 : (1 - |α|) ^ K ≤ ∏ k, (1 + α * sgn (s k)) := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin K))) (fun k _ => by linarith [abs_nonneg α])
      (fun k _ => h1 k)
    simpa using this
  have h3 : 1 + (K : ℝ) * (-|α|) ≤ (1 + (-|α|)) ^ K :=
    one_add_mul_le_pow (by linarith [abs_nonneg α]) K
  have : (1 + (-|α|)) = 1 - |α| := by ring
  rw [this] at h3
  nlinarith

theorem yx_thin_chi_coord (q K : ℕ) (hK : K ≤ 2 ^ q) {a : ℝ} (ha : |a| ≤ 1 / 2) :
    ∑ s : Fin K → Bool, ((1 + a / 2 ^ q * ∑ k, sgn (s k)) / 2 ^ K) ^ 2 / (∏ k, (1 + a / 2 ^ q * sgn (s k)) / 2) - 1 ≤
      2 * a ^ 4 / 4 ^ q := by
  set α : ℝ := a / 2 ^ q with hαdef
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have h2qpos : (0 : ℝ) < 2 ^ q := by linarith
  have hKq : (K : ℝ) ≤ 2 ^ q := by exact_mod_cast hK
  have habs : |α| = |a| / 2 ^ q := by rw [hαdef, abs_div, abs_of_pos h2qpos]
  have hα1 : |α| ≤ 1 / 2 := by
    rw [habs]; calc |a| / 2 ^ q ≤ |a| := div_le_self (abs_nonneg a) h2q
      _ ≤ 1 / 2 := ha
  have hKα : (K : ℝ) * |α| ≤ 1 / 2 := by
    rw [habs]
    calc (K : ℝ) * (|a| / 2 ^ q) = (K / 2 ^ q) * |a| := by ring
      _ ≤ 1 * |a| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg a)
        rw [div_le_one h2qpos]; exact hKq
      _ ≤ 1 / 2 := by linarith
  set Q : (Fin K → Bool) → ℝ := fun s => ∏ k, (1 + α * sgn (s k)) with hQ
  set L : (Fin K → Bool) → ℝ := fun s => 1 + α * ∑ k, sgn (s k) with hL
  have hQpos : ∀ s, 1 / 2 ≤ Q s := fun s => yx_tc_lower K α hKα hα1 s
  have hP : (0 : ℝ) < 2 ^ K := by positivity
  -- termwise bound
  have hterm : ∀ s : Fin K → Bool,
      ((1 + α * ∑ k, sgn (s k)) / 2 ^ K) ^ 2 / (∏ k, (1 + α * sgn (s k)) / 2) ≤
        (2 * (L s - Q s) ^ 2 + (2 * L s - Q s)) / 2 ^ K := by
    intro s
    rw [yx_tc_prod_half]
    have hq := hQpos s
    have hq0 : 0 < Q s := by linarith
    show (L s / 2 ^ K) ^ 2 / (Q s / 2 ^ K) ≤ _
    have e : (L s / 2 ^ K) ^ 2 / (Q s / 2 ^ K) = ((L s - Q s) ^ 2 / Q s + (2 * L s - Q s)) / 2 ^ K := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hP.le
    have : (L s - Q s) ^ 2 / Q s ≤ 2 * (L s - Q s) ^ 2 := by
      rw [div_le_iff₀ hq0]; nlinarith [sq_nonneg (L s - Q s)]
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → Bool))) (fun s _ => hterm s)
  have hLsum : ∑ s : Fin K → Bool, L s = 2 ^ K := yx_thin_sum_lin K α
  have hQsum : ∑ s : Fin K → Bool, Q s = 2 ^ K := yx_thin_sum_prod K α
  have hmom : ∑ s : Fin K → Bool, (Q s - L s) ^ 2 = 2 ^ K * ((1 + α ^ 2) ^ K - 1 - K * α ^ 2) :=
    yx_thin_mom K α
  have hrhs : ∑ s : Fin K → Bool, (2 * (L s - Q s) ^ 2 + (2 * L s - Q s)) / 2 ^ K =
      2 * ((1 + α ^ 2) ^ K - 1 - K * α ^ 2) + 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : ∑ s : Fin K → Bool, (L s - Q s) ^ 2 = ∑ s : Fin K → Bool, (Q s - L s) ^ 2 :=
      Finset.sum_congr rfl (fun s _ => by ring)
    rw [this, hmom, hLsum, hQsum]
    field_simp; ring
  rw [hrhs] at hsum
  -- exponential bound
  have hx : (K : ℝ) * α ^ 2 ≤ 1 / 4 := by
    have hα2 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
    have : (K : ℝ) * α ^ 2 = ((K : ℝ) * |α|) * |α| := by rw [hα2]; ring
    rw [this]
    have h0 := abs_nonneg α
    have : ((K : ℝ) * |α|) * |α| ≤ (1 / 2) * (1 / 2) :=
      mul_le_mul hKα hα1 h0 (by norm_num)
    linarith
  have hx0 : 0 ≤ (K : ℝ) * α ^ 2 := by positivity
  have hpow : (1 + α ^ 2) ^ K ≤ Real.exp ((K : ℝ) * α ^ 2) := by
    have h1 : 1 + α ^ 2 ≤ Real.exp (α ^ 2) := by linarith [Real.add_one_le_exp (α ^ 2)]
    calc (1 + α ^ 2) ^ K ≤ Real.exp (α ^ 2) ^ K := pow_le_pow_left₀ (by positivity) h1 K
      _ = Real.exp ((K : ℝ) * α ^ 2) := by rw [← Real.exp_natCast_mul]
  have hexp : Real.exp ((K : ℝ) * α ^ 2) ≤ 1 + (K : ℝ) * α ^ 2 + ((K : ℝ) * α ^ 2) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := (K : ℝ) * α ^ 2) (by rw [abs_of_nonneg hx0]; linarith)
    have := (abs_le.1 this).2
    linarith
  have hK2 : (K : ℝ) ^ 2 ≤ 4 ^ q := by
    have : ((4 : ℝ)) ^ q = ((2 : ℝ) ^ q) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ (by positivity) hKq 2
  have hfin : 2 * (((K : ℝ) * α ^ 2) ^ 2) ≤ 2 * a ^ 4 / 4 ^ q := by
    have e : 2 * (((K : ℝ) * α ^ 2) ^ 2) = 2 * a ^ 4 * ((K : ℝ) ^ 2 / (4 ^ q * 4 ^ q)) := by
      have : ((4 : ℝ) ^ q * 4 ^ q) = ((2 : ℝ) ^ q) ^ 4 := by
        have h4 : (4 : ℝ) ^ q = ((2 : ℝ) ^ q) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4]; ring
      rw [this, hαdef]; field_simp
    rw [e]
    have h4 : (0 : ℝ) < 4 ^ q := by positivity
    have : (K : ℝ) ^ 2 / (4 ^ q * 4 ^ q) ≤ 1 / 4 ^ q := by
      rw [div_le_div_iff₀ (by positivity) h4]
      nlinarith
    calc 2 * a ^ 4 * ((K : ℝ) ^ 2 / (4 ^ q * 4 ^ q)) ≤ 2 * a ^ 4 * (1 / 4 ^ q) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * a ^ 4 / 4 ^ q := by ring
  have : ∑ s : Fin K → Bool, ((1 + a / 2 ^ q * ∑ k, sgn (s k)) / 2 ^ K) ^ 2 /
      (∏ k, (1 + a / 2 ^ q * sgn (s k)) / 2) ≤ 2 * ((1 + α ^ 2) ^ K - 1 - K * α ^ 2) + 1 := hsum
  nlinarith

theorem yx_thin_tv (m q K : ℕ) (hK : K ≤ 2 ^ q) (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2)
    (f : (Fin K → CIdx m → Bool) → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    |∑ v, thinLaw m q K a v * f v - ∑ v, copyLaw (fun (_ : Fin K) j => a j / 2 ^ q) v * f v| ≤
      1 / 2 * Real.sqrt (Real.exp (2 * ∑ j, a j ^ 4 / 4 ^ q) - 1) := by
  classical
  set p : CIdx m → (Fin K → Bool) → ℝ := fun j s => (1 + a j / 2 ^ q * ∑ k, sgn (s k)) / 2 ^ K with hp
  set qq : CIdx m → (Fin K → Bool) → ℝ := fun j s => ∏ k, (1 + a j / 2 ^ q * sgn (s k)) / 2 with hqq
  set g : (CIdx m → Fin K → Bool) → ℝ := fun x => f (fun k j => x j k) with hg
  have e : ∀ (F : (Fin K → CIdx m → Bool) → ℝ) (G : (CIdx m → Fin K → Bool) → ℝ),
      (∀ v, F v = G (fun j k => v k j)) → ∑ v, F v = ∑ x, G x := by
    intro F G h
    rw [← Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin K) (_ : CIdx m) => Bool)) F (fun x => G x)]
    intro v; rw [h]; rfl
  have h1 : ∑ v, thinLaw m q K a v * f v = ∑ x : CIdx m → Fin K → Bool, (∏ j, p j (x j)) * g x := by
    refine e _ _ (fun v => ?_)
    simp only [thinLaw, hp, hg]
  have h2 : ∑ v, copyLaw (fun (_ : Fin K) j => a j / 2 ^ q) v * f v =
      ∑ x : CIdx m → Fin K → Bool, (∏ j, qq j (x j)) * g x := by
    refine e _ _ (fun v => ?_)
    simp only [copyLaw, prodLaw, hqq, hg]
    rw [Finset.prod_comm]
  rw [h1, h2]
  have hq0 : ∀ j s, 0 < qq j s := by
    intro j s
    simp only [hqq]
    rw [yx_tc_prod_half]
    have hα1 : |a j / 2 ^ q| ≤ 1 / 2 := by
      have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 ^ q)]
      calc |a j| / 2 ^ q ≤ |a j| := div_le_self (abs_nonneg _) h2q
        _ ≤ 1 / 2 := ha j
    have hKα : (K : ℝ) * |a j / 2 ^ q| ≤ 1 / 2 := by
      have h2qpos : (0 : ℝ) < 2 ^ q := by positivity
      have hKq : (K : ℝ) ≤ 2 ^ q := by exact_mod_cast hK
      rw [abs_div, abs_of_pos h2qpos]
      calc (K : ℝ) * (|a j| / 2 ^ q) = (K / 2 ^ q) * |a j| := by ring
        _ ≤ 1 * |a j| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [div_le_one h2qpos]; exact hKq
        _ ≤ 1 / 2 := by linarith [ha j]
    have := yx_tc_lower K _ hKα hα1 s
    positivity
  have hp0 : ∀ j s, 0 ≤ p j s := by
    intro j s
    simp only [hp]
    have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    have h2qpos : (0 : ℝ) < 2 ^ q := by positivity
    have hKq : (K : ℝ) ≤ 2 ^ q := by exact_mod_cast hK
    have hsum : |∑ k, sgn (s k)| ≤ K := by
      calc |∑ k, sgn (s k)| ≤ ∑ k, |sgn (s k)| := Finset.abs_sum_le_sum_abs _ _
        _ = K := by
          have hb : ∀ b : Bool, |sgn b| = 1 := by intro b; cases b <;> simp [sgn]
          simp [hb]
    have : |a j / 2 ^ q * ∑ k, sgn (s k)| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_of_pos h2qpos]
      calc |a j| / 2 ^ q * |∑ k, sgn (s k)| ≤ |a j| / 2 ^ q * K :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (K / 2 ^ q) * |a j| := by ring
        _ ≤ 1 * |a j| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [div_le_one h2qpos]; exact hKq
        _ ≤ 1 / 2 := by linarith [ha j]
    have := (abs_le.1 this).1
    exact div_nonneg (by linarith) (by positivity)
  have hp1 : ∀ j, ∑ s, p j s = 1 := by
    intro j
    simp only [hp]
    rw [← Finset.sum_div, yx_thin_sum_lin]
    exact div_self (by positivity)
  have hq1 : ∀ j, ∑ s, qq j s = 1 := by
    intro j
    simp only [hqq]
    simp_rw [yx_tc_prod_half]
    rw [← Finset.sum_div, yx_thin_sum_prod]
    exact div_self (by positivity)
  refine (yw_prod_test_le p qq hq0 hp0 hp1 hq1 g (fun x => hf _)).trans ?_
  have hchi : ∑ j, (∑ s, p j s ^ 2 / qq j s - 1) ≤ 2 * ∑ j, a j ^ 4 / 4 ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := yx_thin_chi_coord q K hK (ha j)
    simp only [hp, hqq]
    rw [mul_div_assoc] at this
    exact this
  gcongr

end GwPaper.Yw
