-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.JetComp
import GwExponent.Program

/-!
# The local defect of a fifth-order jet is of sixth order

Let `aₗ = φ⁽ˡ⁾(0)/l!` be the Taylor coefficients of the input curve `φ` (one curve per argument, so
values in `Fin m → ℝ` with the sup norm), with `|aₗ j| ≤ zˡ` for `l = 1..5`, and let
`P(ε) = ∑_{l ≤ 5} aₗ εˡ`. Proof plan:
1. `‖P(ε) - P(0)‖ ≤ ∑ zˡ ≤ 5 z < 1/K` for `ε ∈ [0,1]` (`z ≤ 1`), so `G ∘ P` is `C⁶` on `[0,1]`.
2. `P` and `φ` agree to order 5 at 0, so by `iteratedDeriv_comp_eq_of_jet` the Taylor polynomial
   of order 5 of `G ∘ φ` at 0 equals that of `ψ = G ∘ P`; the claim is `|ψ(1) - T₅ψ(1)|`.
3. Taylor with Lagrange remainder (`taylor_mean_remainder_lagrange`): `≤ sup_{[0,1]} |ψ⁽⁶⁾| / 720`.
4. Faà di Bruno bound (`norm_iteratedFDeriv_comp_le`-style, or Mathlib's `FaaDiBruno`):
   `‖P⁽ᵇ⁾(ε)‖ ≤ 600 zᵇ` for `1 ≤ b ≤ 6` (`z ≤ 1`), `‖D^k G‖ ≤ K`, so
   `|ψ⁽⁶⁾| ≤ (number of ordered partitions of 6) · K · 600⁶ z⁶ ≤ 10²⁰ · 720 · K z⁶`.
-/

namespace GwExponent

open Finset

section JetPoly

variable {m : ℕ}

/-- The degree-5 Taylor polynomial `ε ↦ ∑_{l<6} ε^l • w l` with coefficient vectors `w l`. -/
private noncomputable def jetDefPoly (w : ℕ → (Fin m → ℝ)) (ε : ℝ) : Fin m → ℝ :=
  ∑ l ∈ range 6, ε ^ l • w l

private lemma jetDefPoly_contDiff (w : ℕ → (Fin m → ℝ)) (n : ℕ) :
    ContDiff ℝ n (jetDefPoly w) := by
  unfold jetDefPoly
  fun_prop

private lemma jetDefPoly_zero (w : ℕ → (Fin m → ℝ)) : jetDefPoly w 0 = w 0 := by
  simp [jetDefPoly, Finset.sum_range_succ]

private lemma jetDefPoly_one (w : ℕ → (Fin m → ℝ)) : jetDefPoly w 1 = ∑ l ∈ range 6, w l := by
  simp [jetDefPoly]

/-- The `i`-th derivative of the polynomial: the coefficient of `w l` is `l.descFactorial i * x^(l-i)`. -/
private lemma iteratedDeriv_jetDefPoly (w : ℕ → (Fin m → ℝ)) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (jetDefPoly w) x =
      ∑ l ∈ range 6, (((l.descFactorial i : ℕ) : ℝ) * x ^ (l - i)) • w l := by
  have key : iteratedDeriv i (fun ε : ℝ => ∑ l ∈ range 6, ε ^ l • w l) x =
      ∑ l ∈ range 6, iteratedDeriv i (fun ε : ℝ => ε ^ l • w l) x := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [iteratedFDeriv_fun_sum_apply]
    · simp only [sum_apply]
    · intro l _
      fun_prop
  show iteratedDeriv i (fun ε : ℝ => ∑ l ∈ range 6, ε ^ l • w l) x = _
  rw [key]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_smul_const (by fun_prop : ContDiffAt ℝ i (fun ε : ℝ => ε ^ l) x),
    iteratedDeriv_pow]


/-- Coefficient bound: if `‖w l‖ ≤ z^l` for `1 ≤ l ≤ 5`, then for `|x| ≤ 1` and `1 ≤ i ≤ 6` the
`i`-th derivative of the polynomial has norm at most `720 z^i`. -/
private lemma norm_iteratedDeriv_jetDefPoly_le (w : ℕ → (Fin m → ℝ)) {z x : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hx : |x| ≤ 1) (hw : ∀ l, 1 ≤ l → l ≤ 5 → ‖w l‖ ≤ z ^ l) {i : ℕ}
    (hi1 : 1 ≤ i) (hi6 : i ≤ 6) :
    ‖iteratedDeriv i (jetDefPoly w) x‖ ≤ 720 * z ^ i := by
  rw [iteratedDeriv_jetDefPoly]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l ∈ range 6, ‖(((l.descFactorial i : ℕ) : ℝ) * x ^ (l - i)) • w l‖ ≤ 120 * z ^ i := by
    intro l _
    rw [norm_smul]
    by_cases hil : i ≤ l
    · have hl1 : 1 ≤ l := le_trans hi1 hil
      have hl5 : l ≤ 5 := by
        have := Finset.mem_range.1 ‹l ∈ range 6›
        omega
      have hc : l.descFactorial i ≤ 120 := by
        have key : ∀ a < 6, ∀ b < 7, a.descFactorial b ≤ 120 := by decide
        exact key l (by omega) i (by omega)
      have hc' : ((l.descFactorial i : ℕ) : ℝ) ≤ 120 := by exact_mod_cast hc
      have hx' : ‖x ^ (l - i)‖ ≤ 1 := by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) hx
      have hw' : ‖w l‖ ≤ z ^ i := (hw l hl1 hl5).trans (pow_le_pow_of_le_one hz0 hz1 hil)
      have h1 : ‖((l.descFactorial i : ℕ) : ℝ) * x ^ (l - i)‖ ≤ 120 := by
        rw [norm_mul, Real.norm_natCast]
        calc ((l.descFactorial i : ℕ) : ℝ) * ‖x ^ (l - i)‖ ≤ 120 * 1 :=
              mul_le_mul hc' hx' (norm_nonneg _) (by norm_num)
          _ = 120 := by norm_num
      exact mul_le_mul h1 hw' (norm_nonneg _) (by norm_num)
    · have h0 : l.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      simp [h0]
      positivity
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- On `[0, 1]` the polynomial moves away from its value at `0` by at most `5 z`. -/
private lemma norm_jetDefPoly_sub_le (w : ℕ → (Fin m → ℝ)) {z x : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hw : ∀ l, 1 ≤ l → l ≤ 5 → ‖w l‖ ≤ z ^ l) :
    ‖jetDefPoly w x - w 0‖ ≤ 5 * z := by
  unfold jetDefPoly
  rw [Finset.sum_range_succ', pow_zero, one_smul, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l ∈ range 5, ‖x ^ (l + 1) • w (l + 1)‖ ≤ z := by
    intro l hl
    have hl5 : l + 1 ≤ 5 := by
      have := Finset.mem_range.1 hl
      omega
    rw [norm_smul, norm_pow]
    have hxn : ‖x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
    have hxp : ‖x‖ ^ (l + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hxn
    have hwz : ‖w (l + 1)‖ ≤ z :=
      (hw (l + 1) (by omega) hl5).trans (pow_le_of_le_one hz0 hz1 (by omega))
    calc ‖x‖ ^ (l + 1) * ‖w (l + 1)‖ ≤ 1 * z :=
          mul_le_mul hxp hwz (norm_nonneg _) zero_le_one
      _ = z := one_mul z
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp

/-- The `l`-th Taylor coefficient of the polynomial at `0` is `l! • w l` for `l ≤ 5`. -/
private lemma iteratedDeriv_jetDefPoly_zero (w : ℕ → (Fin m → ℝ)) {l : ℕ} (hl : l ≤ 5) :
    iteratedDeriv l (jetDefPoly w) 0 = (Nat.factorial l : ℝ) • w l := by
  rw [iteratedDeriv_jetDefPoly, Finset.sum_eq_single l]
  · simp [Nat.descFactorial_self]
  · intro k hk hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · simp [Nat.descFactorial_eq_zero_iff_lt.2 h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Composition of the first-order shift: adding a constant does not change derivatives of order
at least one. -/
private lemma iteratedFDerivWithin_add_const_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (c : ℝ) (s : Set E) (n : ℕ) (hn : 1 ≤ n) (x : E)
    (hf : ContDiffWithinAt ℝ n f s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    iteratedFDerivWithin ℝ n (fun z => f z + c) s x = iteratedFDerivWithin ℝ n f s x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc : ContDiffWithinAt ℝ (k + 1) (fun _ : E => c) s x := contDiffWithinAt_const
  rw [show (fun z => f z + c) = f + fun _ => c from rfl,
    iteratedFDerivWithin_add_apply hf hc hs hx, iteratedFDerivWithin_succ_const]
  simp

end JetPoly


theorem jet_defect {m : ℕ} (G : (Fin m → ℝ) → ℝ) (φ : ℝ → Fin m → ℝ) {K z : ℝ} (hK : 0 < K)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (h5 : 5 * z * K < 1) (hφ : ContDiffAt ℝ 5 φ 0)
    (hG : ContDiffOn ℝ 6 G (Metric.ball (φ 0) K⁻¹))
    (hGb : ∀ y ∈ Metric.ball (φ 0) K⁻¹, ∀ l, 1 ≤ l → l ≤ 6 → ‖iteratedFDeriv ℝ l G y‖ ≤ K)
    (hcoef : ∀ l, 1 ≤ l → l ≤ 5 → ∀ j, |iteratedDeriv l φ 0 j / (Nat.factorial l : ℝ)| ≤ z ^ l) :
    |G (∑ l ∈ Finset.range 6, (Nat.factorial l : ℝ)⁻¹ • iteratedDeriv l φ 0) -
        ∑ l ∈ Finset.range 6, iteratedDeriv l (G ∘ φ) 0 / (Nat.factorial l : ℝ)| ≤
      jetC * K * z ^ 6 := by
  -- Coefficient vectors `w l = (l!)⁻¹ • φ⁽ˡ⁾(0)` and the polynomial `P ε = ∑_{l<6} ε^l • w l`.
  obtain ⟨w, hw⟩ : ∃ w : ℕ → (Fin m → ℝ), ∀ l, w l = (Nat.factorial l : ℝ)⁻¹ • iteratedDeriv l φ 0 :=
    ⟨_, fun l => rfl⟩
  have hw0 : w 0 = φ 0 := by simp [hw]
  have hwb : ∀ l, 1 ≤ l → l ≤ 5 → ‖w l‖ ≤ z ^ l := by
    intro l h1 h5'
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg hz _)).2 fun j => ?_
    have := hcoef l h1 h5' j
    rw [hw, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← div_eq_inv_mul]
    exact this
  obtain ⟨P, hP⟩ : ∃ P : ℝ → (Fin m → ℝ), P = jetDefPoly w := ⟨_, rfl⟩
  have hPcd : ContDiff ℝ 6 P := by rw [hP]; exact jetDefPoly_contDiff w 6
  have hP0 : P 0 = φ 0 := by rw [hP, jetDefPoly_zero, hw0]
  have hK' : 0 < K⁻¹ := inv_pos.2 hK
  have h5K : 5 * z < K⁻¹ := by
    by_contra hcon
    have hcon' := not_lt.1 hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon' hK.le, mul_inv_cancel₀ hK.ne']
  -- The curve `P` stays in the ball of `G` on `[0, 1]`.
  have hPbox : ∀ x ∈ Set.Icc (0 : ℝ) 1, P x ∈ Metric.ball (φ 0) K⁻¹ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, ← hw0, hP]
    exact (norm_jetDefPoly_sub_le w hz hz1 hx.1 hx.2 hwb).trans_lt h5K
  have hball : Metric.ball (φ 0) K⁻¹ ∈ nhds (φ 0) := Metric.ball_mem_nhds _ hK'
  have hGat : ∀ n : ℕ, n ≤ 6 → ContDiffAt ℝ n G (φ 0) := fun n hn =>
    (hG.contDiffAt hball).of_le (by exact_mod_cast hn)
  -- The Taylor coefficients of `φ` and `P` agree up to order five.
  have hjet : ∀ l ≤ 5, iteratedDeriv l φ 0 = iteratedDeriv l P 0 := by
    intro l hl
    rw [hP, iteratedDeriv_jetDefPoly_zero w hl, hw l, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  have hcomp : ∀ l ≤ 5, iteratedDeriv l (G ∘ φ) 0 = iteratedDeriv l (G ∘ P) 0 :=
    iteratedDeriv_comp_eq_of_jet G φ P 5 (hGat 5 (by norm_num)) hφ
      (hPcd.contDiffAt.of_le (by norm_num)) hjet
  have hψC : ContDiffOn ℝ 6 (G ∘ P) (Set.Icc 0 1) :=
    hG.comp hPcd.contDiffOn (fun x hx => hPbox x hx)
  have hψ0 : ∀ k : ℕ, k ≤ 5 → ContDiffAt ℝ k (G ∘ P) 0 := by
    intro k hk
    have hGk : ContDiffAt ℝ k G (P 0) := by rw [hP0]; exact hGat k (by omega)
    exact ContDiffAt.comp 0 hGk (hPcd.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ 6)))
  -- Bound on the sixth derivative of `G ∘ P` on `[0, 1]` (Faà di Bruno).
  have hbd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin 6 (G ∘ P) (Set.Icc 0 1) y‖ ≤
      720 * K * (720 * z) ^ 6 := by
    intro y hy
    have hPy : P y ∈ Metric.ball (φ 0) K⁻¹ := hPbox y hy
    have hyabs : |y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hGy : ContDiffOn ℝ 6 (fun v => G v - G (P y)) (Metric.ball (φ 0) K⁻¹) :=
      hG.sub contDiffOn_const
    have hFB := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
      (g := fun v => G v - G (P y)) (f := P) (n := 6) (N := 6) (t := Metric.ball (φ 0) K⁻¹)
      (s := Set.Icc 0 1) (x := y) hGy hPcd.contDiffOn (by norm_num)
      Metric.isOpen_ball.uniqueDiffOn (uniqueDiffOn_Icc one_pos)
      (fun x hx => hPbox x hx) hy (C := K) (D := 720 * z) ?_ ?_
    · have hEq : iteratedFDerivWithin ℝ 6 (G ∘ P) (Set.Icc 0 1) y =
          iteratedFDerivWithin ℝ 6 ((fun v => G v - G (P y)) ∘ P) (Set.Icc 0 1) y := by
        have hcd : ContDiffWithinAt ℝ 6 ((fun v => G v - G (P y)) ∘ P) (Set.Icc 0 1) y :=
          (hGy.comp hPcd.contDiffOn (fun x hx => hPbox x hx)).contDiffWithinAt hy
        rw [show G ∘ P = fun t => ((fun v => G v - G (P y)) ∘ P) t + G (P y) from
          funext fun t => by simp]
        exact iteratedFDerivWithin_add_const_eq _ _ _ 6 (by norm_num) y hcd
          (uniqueDiffOn_Icc one_pos) hy
      rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hEq]
      refine hFB.trans (le_of_eq ?_)
      norm_num [Nat.factorial]
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [norm_iteratedFDerivWithin_zero, sub_self, norm_zero]
        exact hK.le
      · have e1 : iteratedFDerivWithin ℝ i (fun v => G v - G (P y)) (Metric.ball (φ 0) K⁻¹) (P y) =
            iteratedFDerivWithin ℝ i G (Metric.ball (φ 0) K⁻¹) (P y) := by
          rw [show (fun v => G v - G (P y)) = fun v => G v + -G (P y) from
            funext fun v => sub_eq_add_neg _ _]
          exact iteratedFDerivWithin_add_const_eq G _ _ i hi1 (P y)
            ((hG.contDiffWithinAt hPy).of_le (by exact_mod_cast hi))
            Metric.isOpen_ball.uniqueDiffOn hPy
        rw [e1, iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hPy]
        exact hGb (P y) hPy i hi1 hi
    · intro i h1 h6
      have hPi : ContDiffAt ℝ i P y := hPcd.contDiffAt.of_le (by exact_mod_cast h6)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc one_pos) hPi hy,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP]
      refine (norm_iteratedDeriv_jetDefPoly_le w hz hz1 hyabs hwb h1 h6).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (pow_nonneg hz _)
  -- Taylor expansion of `G ∘ P` at `0`, evaluated at `1`.
  have hT : ∀ n, n ≤ 5 → taylorWithinEval (G ∘ P) n (Set.Icc 0 1) 0 1 =
      ∑ k ∈ range (n + 1), (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (G ∘ P) 0 := by
    intro n
    induction n with
    | zero => intro _; simp [taylor_within_zero_eval]
    | succ n ih =>
      intro hn
      rw [taylorWithinEval_succ, ih (by omega)]
      conv_rhs => rw [Finset.sum_range_succ]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos) (hψ0 (n + 1) hn)
        (Set.left_mem_Icc.2 zero_le_one), smul_eq_mul, sub_zero, one_pow, mul_one,
        Nat.factorial_succ]
      push_cast
      ring
  have htay := taylor_mean_remainder_bound (f := G ∘ P) (a := 0) (b := 1)
    (C := 720 * K * (720 * z) ^ 6) (n := 5) (x := 1) hψC (by norm_num)
    (fun y hy => hbd y hy)
  -- Assemble.
  have hsum : ∑ l ∈ range 6, (Nat.factorial l : ℝ)⁻¹ • iteratedDeriv l φ 0 = P 1 := by
    rw [hP, jetDefPoly_one]
    exact Finset.sum_congr rfl fun l _ => (hw l).symm
  have hrhs : ∑ l ∈ range 6, iteratedDeriv l (G ∘ φ) 0 / (Nat.factorial l : ℝ) =
      taylorWithinEval (G ∘ P) 5 (Set.Icc 0 1) 0 1 := by
    rw [hT 5 le_rfl]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl5 : l ≤ 5 := by
      have := Finset.mem_range.1 hl
      omega
    rw [hcomp l hl5, div_eq_inv_mul]
  rw [hsum, hrhs, show G (P 1) = (G ∘ P) 1 from rfl, ← Real.norm_eq_abs]
  refine htay.trans ?_
  have hnum : 720 * K * (720 * z) ^ 6 * (1 - 0) ^ (5 + 1) / (Nat.factorial 5 : ℝ) =
      (6 * 720 ^ 6) * (K * z ^ 6) := by
    norm_num [Nat.factorial]
    ring
  rw [hnum]
  have hKz : 0 ≤ K * z ^ 6 := by positivity
  have h6 : (6 * 720 ^ 6 : ℝ) ≤ 10 ^ 20 := by norm_num
  unfold jetC
  nlinarith [mul_le_mul_of_nonneg_right h6 hKz]

end GwExponent
