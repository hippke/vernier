-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDefs

/-!
# Size forms of FACTORS Thm 3.1 and Thm 3.2 (k = 2) (package `ProdSize`)

Pure real inequalities. Per factor, (3.0) reads `γ_t ≤ b_t √(s_t + 1)` (`b_t = B_t √(Λ_t / N_t)` in the notes).
(a) `prod_size`: if `G ≤ ∏_t γ_t` with `G ≥ 0` then `G² ≤ ∏_t b_t² (s_t + 1)` (Thm 3.1, first line).
(b) `prod_size_amgm`: if moreover `M₀ b_t² ≤ 1` for all `t` (`M₀ = min_t N_t/(B_t² Λ_t)`), `M₀ ≥ 0`, then
    `k (G²)^{1/k} M₀ ≤ ∑_t (s_t + 1)` (Thm 3.1, second line: `∑ s_t + k ≥ k (c/K^{k-1})^{2/k} min_t …`).
(c) `sumprod_size`: if `c ≤ K N ∑_r γ_{a_r} γ_{b_r}` with `γ_{a_r} ≤ b √(s_{a_r} + 1)`, `γ_{b_r} ≤ b √(s_{b_r} + 1)`,
    `K, N ≥ 0`, then `2 c ≤ K N b² ∑_r (s_{a_r} + s_{b_r} + 2)` (Thm 3.2 size form `S + 2R ≥ 2 c N_min/(K N B² Λ)`).
Source: FACTORS.md Thm 3.1 and Thm 3.2 (proofs: AM-GM). Sizes `s_t ≥ 0` are reals here (circuit sizes cast).

Proof plan.
1. `prod_size`: `0 ≤ γ_t ≤ b_t √(s_t+1)`, `Finset.prod_le_prod`; square (`pow_le_pow_left₀`, `Finset.prod_pow`,
   `mul_pow`, `Real.sq_sqrt`).
2. `prod_size_amgm`: from 1, `G² M₀^k ≤ ∏ b_t² M₀ (s_t+1) ≤ ∏ (s_t+1)`. AM-GM
   (`Real.geom_mean_le_arith_mean_weighted`, weights `1/k`): `(∏ (s_t+1))^{1/k} ≤ (1/k) ∑ (s_t+1)`.
   `(G² M₀^k)^{1/k} = (G²)^{1/k} M₀` (`Real.mul_rpow`, `← Real.rpow_natCast`, `← Real.rpow_mul`).
3. `sumprod_size`: termwise `γ_a γ_b ≤ b² √((s_a+1)(s_b+1)) ≤ b² (s_a + s_b + 2)/2` (`Real.sqrt_mul_self`,
   AM-GM `√(xy) ≤ (x+y)/2`: `Real.add_pow_le_pow_mul_pow_of_sq_le_sq` or `two_mul_le_add_sq` on square roots);
   sum, multiply by `K N ≥ 0`.
-/

open Finset

namespace GwExponent.Algebra

variable {κ : Type*}

theorem prod_size (s : Finset κ) (γ b sz : κ → ℝ) (hγ : ∀ t ∈ s, 0 ≤ γ t) (hsz : ∀ t ∈ s, 0 ≤ sz t)
    (hb : ∀ t ∈ s, γ t ≤ b t * Real.sqrt (sz t + 1)) {G : ℝ} (hG0 : 0 ≤ G) (hG : G ≤ ∏ t ∈ s, γ t) :
    G ^ 2 ≤ ∏ t ∈ s, (b t ^ 2 * (sz t + 1)) := by
  -- per factor: γ_t² ≤ b_t² (sz_t + 1), by squaring `γ_t ≤ b_t √(sz_t + 1)`
  have h1 : ∀ t ∈ s, γ t ^ 2 ≤ b t ^ 2 * (sz t + 1) := by
    intro t ht
    have hsq : (b t * Real.sqrt (sz t + 1)) ^ 2 = b t ^ 2 * (sz t + 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith [hsz t ht])]
    rw [← hsq]
    exact pow_le_pow_left₀ (hγ t ht) (hb t ht) 2
  calc G ^ 2 ≤ (∏ t ∈ s, γ t) ^ 2 := pow_le_pow_left₀ hG0 hG 2
    _ = ∏ t ∈ s, γ t ^ 2 := (Finset.prod_pow s 2 γ).symm
    _ ≤ ∏ t ∈ s, (b t ^ 2 * (sz t + 1)) :=
        Finset.prod_le_prod₀ (fun t _ => sq_nonneg _) h1

theorem prod_size_amgm (s : Finset κ) (hs : s.Nonempty) (γ b sz : κ → ℝ) (hγ : ∀ t ∈ s, 0 ≤ γ t)
    (hsz : ∀ t ∈ s, 0 ≤ sz t) (hb : ∀ t ∈ s, γ t ≤ b t * Real.sqrt (sz t + 1)) {G M0 : ℝ} (hG0 : 0 ≤ G)
    (hG : G ≤ ∏ t ∈ s, γ t) (hM0 : 0 ≤ M0) (hMb : ∀ t ∈ s, M0 * b t ^ 2 ≤ 1) :
    (s.card : ℝ) * (G ^ 2) ^ (1 / (s.card : ℝ)) * M0 ≤ ∑ t ∈ s, (sz t + 1) := by
  set n : ℕ := s.card with hn_def
  have hn : 0 < n := hs.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : ∀ t ∈ s, 0 ≤ sz t + 1 := fun t ht => by linarith [hsz t ht]
  -- Step 1: G² M0ⁿ ≤ ∏ (sz t + 1)
  have hprod : G ^ 2 * M0 ^ n ≤ ∏ t ∈ s, (sz t + 1) := by
    have hsq := prod_size s γ b sz hγ hsz hb hG0 hG
    have hM0n : M0 ^ n = ∏ _t ∈ s, M0 := by rw [Finset.prod_const]
    rw [hM0n]
    calc G ^ 2 * ∏ _t ∈ s, M0 ≤ (∏ t ∈ s, (b t ^ 2 * (sz t + 1))) * ∏ _t ∈ s, M0 :=
          mul_le_mul_of_nonneg_right hsq (Finset.prod_nonneg fun _ _ => hM0)
      _ = ∏ t ∈ s, (M0 * b t ^ 2) * (sz t + 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ => by ring
      _ ≤ ∏ t ∈ s, (sz t + 1) := by
          refine Finset.prod_le_prod₀ (fun t ht => mul_nonneg (mul_nonneg hM0 (sq_nonneg _)) (hz t ht))
            (fun t ht => mul_le_of_le_one_left (hz t ht) (hMb t ht))
  -- Step 2: (G²)^{1/n} M0 = (G² M0ⁿ)^{1/n}
  have hG2 : 0 ≤ G ^ 2 := sq_nonneg G
  have hrewrite : (G ^ 2) ^ (1 / (n : ℝ)) * M0 = (G ^ 2 * M0 ^ n) ^ (1 / (n : ℝ)) := by
    rw [Real.mul_rpow hG2 (pow_nonneg hM0 n), ← Real.rpow_natCast M0 n, ← Real.rpow_mul hM0]
    congr 2
    field_simp
    simp
  -- Step 3: monotonicity of x ↦ x^{1/n}
  have hmono : (G ^ 2 * M0 ^ n) ^ (1 / (n : ℝ)) ≤ (∏ t ∈ s, (sz t + 1)) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (mul_nonneg hG2 (pow_nonneg hM0 n)) hprod (by positivity)
  -- Step 4: AM-GM with weights 1/n
  have hamgm : (∏ t ∈ s, (sz t + 1)) ^ (1 / (n : ℝ)) ≤ ∑ t ∈ s, (1 / (n : ℝ)) * (sz t + 1) := by
    rw [← Real.finsetProd_rpow s (fun t => sz t + 1) hz]
    refine Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (n : ℝ)) (fun t => sz t + 1)
      (fun _ _ => by positivity) ?_ hz
    rw [Finset.sum_const, nsmul_eq_mul, hn_def]
    field_simp
  -- Step 5: combine
  have hsum : ∑ t ∈ s, (1 / (n : ℝ)) * (sz t + 1) = (1 / (n : ℝ)) * ∑ t ∈ s, (sz t + 1) :=
    (Finset.mul_sum s _ _).symm
  have key : (G ^ 2) ^ (1 / (n : ℝ)) * M0 ≤ (1 / (n : ℝ)) * ∑ t ∈ s, (sz t + 1) := by
    rw [hrewrite]
    linarith
  calc (n : ℝ) * (G ^ 2) ^ (1 / (n : ℝ)) * M0
      = (n : ℝ) * ((G ^ 2) ^ (1 / (n : ℝ)) * M0) := by ring
    _ ≤ (n : ℝ) * ((1 / (n : ℝ)) * ∑ t ∈ s, (sz t + 1)) :=
        mul_le_mul_of_nonneg_left key hnR.le
    _ = ∑ t ∈ s, (sz t + 1) := by field_simp

theorem sumprod_size {R : ℕ} (γa γb sa sb : Fin R → ℝ) (hγa : ∀ r, 0 ≤ γa r) (hγb : ∀ r, 0 ≤ γb r)
    (hsa : ∀ r, 0 ≤ sa r) (hsb : ∀ r, 0 ≤ sb r) {b c K N : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hba : ∀ r, γa r ≤ b * Real.sqrt (sa r + 1)) (hbb : ∀ r, γb r ≤ b * Real.sqrt (sb r + 1))
    (hc : c ≤ K * N * ∑ r, γa r * γb r) :
    2 * c ≤ K * N * b ^ 2 * ∑ r, (sa r + sb r + 2) := by
  -- termwise: 2 γ_a γ_b ≤ b² (s_a + s_b + 2)
  have key : ∀ r, 2 * (γa r * γb r) ≤ b ^ 2 * (sa r + sb r + 2) := by
    intro r
    have hx : Real.sqrt (sa r + 1) ^ 2 = sa r + 1 := Real.sq_sqrt (by linarith [hsa r])
    have hy : Real.sqrt (sb r + 1) ^ 2 = sb r + 1 := Real.sq_sqrt (by linarith [hsb r])
    have hxy : 2 * (Real.sqrt (sa r + 1) * Real.sqrt (sb r + 1)) ≤ (sa r + 1) + (sb r + 1) := by
      nlinarith [sq_nonneg (Real.sqrt (sa r + 1) - Real.sqrt (sb r + 1))]
    have hprod : γa r * γb r ≤ (b * Real.sqrt (sa r + 1)) * (b * Real.sqrt (sb r + 1)) :=
      mul_le_mul (hba r) (hbb r) (hγb r) (le_trans (hγa r) (hba r))
    calc 2 * (γa r * γb r) ≤ 2 * ((b * Real.sqrt (sa r + 1)) * (b * Real.sqrt (sb r + 1))) := by
          linarith
      _ = b ^ 2 * (2 * (Real.sqrt (sa r + 1) * Real.sqrt (sb r + 1))) := by ring
      _ ≤ b ^ 2 * ((sa r + 1) + (sb r + 1)) := mul_le_mul_of_nonneg_left hxy (sq_nonneg b)
      _ = b ^ 2 * (sa r + sb r + 2) := by ring
  have hsum : 2 * ∑ r, γa r * γb r ≤ b ^ 2 * ∑ r, (sa r + sb r + 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => key r
  calc 2 * c ≤ 2 * (K * N * ∑ r, γa r * γb r) := by linarith
    _ = K * N * (2 * ∑ r, γa r * γb r) := by ring
    _ ≤ K * N * (b ^ 2 * ∑ r, (sa r + sb r + 2)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hK hN)
    _ = K * N * b ^ 2 * ∑ r, (sa r + sb r + 2) := by ring

end GwExponent.Algebra
