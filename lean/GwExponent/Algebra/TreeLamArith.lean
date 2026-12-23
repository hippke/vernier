-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeEps

/-!
# Arithmetic of the λ-induction (package `TreeLamArith`, TREE Thm B proof)

`λ = ε^{1/j}`, `μ* = λ^b / (2 b j N_s H)`, `τ = treeTau b jhi N_s H ε`, for `8 ≤ j ≤ jhi`, `b ≥ 8`, `N_s, H ≥ 1`,
`0 < ε ≤ 1`:
* `lam_pos`, `lam_le_one`, `lam_pow_j : λ^j = ε`, `lam_pow_ge : ε^{m/8} ≤ λ^m`;
* `sqrt_treeTau : √τ = ε^{(3b+16)/8} / (2 b jhi N_s H²)`;
* `leaf_ok : √τ H ≤ μ* λ^k` for `k < k_L = 2b + 16`;
* `case1_ok : 14 √τ H ≤ λ^{b+6}`;
* `case2_count : ∑_{f<b} |[8, k-f-8]| ≤ b k`;
* `mustar_le_one : μ* ≤ 1`, `case2_ok : b j N_s H μ*² λ^{k-b+1} ≤ μ* λ^k / 2` (for `k ≥ b`).

Proof plan. `Real.rpow_pos_of_pos`, `Real.rpow_le_one`, `Real.rpow_natCast`, `← Real.rpow_mul` (`(1/j)·j = 1`);
`lam_pow_ge`: `λ^m = ε^{m/j}` and `Real.rpow_le_rpow_of_exponent_ge` (base `≤ 1`, `m/j ≤ m/8`).
`sqrt_treeTau`: `Real.sqrt_sq` (the base is `≥ 0`). `leaf_ok`: `λ^{b+k} ≥ λ^{3b+16} ≥ ε^{(3b+16)/8}`
(`pow_le_pow_of_le_one`), `2 b j N_s H ≤ 2 b jhi N_s H`, `div_le_div`. `case1_ok`: `14/(2 b jhi N_s H) ≤ 1`
(`b, jhi ≥ 8`), `ε^{(3b+16)/8} ≤ ε^{(b+6)/8} ≤ λ^{b+6}`. `case2_count`: `Nat.card_Icc`, `sum_le_card_nsmul`.
`case2_ok`: unfold `μ*`, `pow_add`, `field_simp`, `λ ≤ 1`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of the form `2 b j N_s H` with `b, j ≥ 1` and `N_s, H ≥ 1` is at least `1`. -/
private theorem den_one {b j : ℕ} (hb : 1 ≤ b) (hj : 1 ≤ j) {Ns H : ℝ} (hNs : 1 ≤ Ns) (hH : 1 ≤ H) :
    (1 : ℝ) ≤ 2 * b * j * Ns * H := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (1 : ℝ) ≤ b * j := by nlinarith
  have h2 : (1 : ℝ) ≤ Ns * H := by nlinarith
  nlinarith

/-- For `8 ≤ b`, `8 ≤ jhi`, `N_s, H ≥ 1`: the denominator `2 b jhi N_s H` is at least `14`. -/
private theorem den_ge_fourteen {b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi) {Ns H : ℝ} (hNs : 1 ≤ Ns)
    (hH : 1 ≤ H) : (14 : ℝ) ≤ 2 * b * jhi * Ns * H := by
  have hb' : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hj' : (8 : ℝ) ≤ jhi := by exact_mod_cast hj
  have h1 : (64 : ℝ) ≤ b * jhi := by nlinarith
  have h2 : (1 : ℝ) ≤ Ns * H := by nlinarith
  nlinarith

/-- The denominator is monotone in the window top: `2 b j N_s H ≤ 2 b jhi N_s H` for `j ≤ jhi`. -/
private theorem den_mono {b j jhi : ℕ} (hjj : j ≤ jhi) {Ns H : ℝ} (hNs : 0 ≤ Ns) (hH : 0 ≤ H) :
    2 * (b : ℝ) * j * Ns * H ≤ 2 * b * jhi * Ns * H := by
  have hj : (j : ℝ) ≤ jhi := by exact_mod_cast hjj
  have hb : (0 : ℝ) ≤ 2 * b := mul_nonneg (by norm_num) (Nat.cast_nonneg b)
  have h1 : (2 * (b : ℝ) * Ns) * j ≤ (2 * (b : ℝ) * Ns) * jhi :=
    mul_le_mul_of_nonneg_left hj (mul_nonneg hb hNs)
  have h2 : (2 * (b : ℝ) * Ns) * j * H ≤ (2 * (b : ℝ) * Ns) * jhi * H :=
    mul_le_mul_of_nonneg_right h1 hH
  calc 2 * (b : ℝ) * j * Ns * H = (2 * (b : ℝ) * Ns) * j * H := by ring
    _ ≤ (2 * (b : ℝ) * Ns) * jhi * H := h2
    _ = 2 * b * jhi * Ns * H := by ring

/-- `λ = ε^{1/j} > 0`. -/
theorem lam_pos {eps : ℝ} (he : 0 < eps) (j : ℕ) : 0 < eps ^ ((1 : ℝ) / j) := by
  exact Real.rpow_pos_of_pos he _

/-- `λ = ε^{1/j} ≤ 1`. -/
theorem lam_le_one {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1) (j : ℕ) : eps ^ ((1 : ℝ) / j) ≤ 1 := by
  exact Real.rpow_le_one he0.le he1 (by positivity)

/-- `λ^j = ε` for `j ≥ 1`. -/
theorem lam_pow_j {eps : ℝ} (he : 0 < eps) {j : ℕ} (hj : 1 ≤ j) : (eps ^ ((1 : ℝ) / j)) ^ j = eps := by
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, one_div, inv_mul_cancel₀ hj', Real.rpow_one]

/-- `ε^{m/8} ≤ λ^m` for `j ≥ 8`: the exponent `m/j` is at most `m/8` and `ε ≤ 1`. -/
theorem lam_pow_ge {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1) {j : ℕ} (hj : 8 ≤ j) (m : ℕ) :
    eps ^ ((m : ℝ) / 8) ≤ (eps ^ ((1 : ℝ) / j)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul he0.le]
  apply Real.rpow_le_rpow_of_exponent_ge he0 he1
  have hj8 : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (1 / (j : ℝ)) * m = (m : ℝ) / j := by ring
    _ ≤ (m : ℝ) / 8 := div_le_div_of_nonneg_left hm (by norm_num) hj8

/-- `√τ = ε^{(3b+16)/8} / (2 b jhi N_s H²)`. -/
theorem sqrt_treeTau {b jhi : ℕ} {Ns H eps : ℝ} (hb : 1 ≤ b) (hj : 1 ≤ jhi) (hNs : 0 < Ns) (hH : 0 < H)
    (he : 0 < eps) :
    Real.sqrt (treeTau b jhi Ns H eps) =
      eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) / (2 * b * jhi * Ns * H ^ 2) := by
  unfold treeTau
  apply Real.sqrt_sq
  have hb0 : (0 : ℝ) ≤ 2 * b := mul_nonneg (by norm_num) (Nat.cast_nonneg b)
  have hj0 : (0 : ℝ) ≤ jhi := Nat.cast_nonneg jhi
  have hD : (0 : ℝ) ≤ 2 * b * jhi * Ns * H ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hb0 hj0) hNs.le) (sq_nonneg H)
  exact div_nonneg (Real.rpow_nonneg he.le _) hD

/-- Leaf bound: `√τ H ≤ μ* λ^k` for `k < k_L`. -/
theorem leaf_ok {b j jhi k : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ j) (hjj : j ≤ jhi) (hk : k < kLeaf b)
    {Ns H eps : ℝ} (hNs : 1 ≤ Ns) (hH : 1 ≤ H) (he0 : 0 < eps) (he1 : eps ≤ 1) :
    Real.sqrt (treeTau b jhi Ns H eps) * H ≤
      (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) * (eps ^ ((1 : ℝ) / j)) ^ k := by
  have hk' : k < 2 * b + 16 := hk
  rw [sqrt_treeTau (by omega) (by omega) (by linarith) (by linarith) he0]
  have hL0 : 0 ≤ eps ^ ((1 : ℝ) / j) := (lam_pos he0 j).le
  have hL1 : eps ^ ((1 : ℝ) / j) ≤ 1 := lam_le_one he0 he1 j
  have hm : eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) ≤ (eps ^ ((1 : ℝ) / j)) ^ (3 * b + 16) :=
    lam_pow_ge he0 he1 hj (3 * b + 16)
  have hpow : (eps ^ ((1 : ℝ) / j)) ^ (3 * b + 16) ≤ (eps ^ ((1 : ℝ) / j)) ^ (b + k) :=
    pow_le_pow_of_le_one hL0 hL1 (by omega)
  have hsplit : (eps ^ ((1 : ℝ) / j)) ^ (b + k) = (eps ^ ((1 : ℝ) / j)) ^ b * (eps ^ ((1 : ℝ) / j)) ^ k :=
    pow_add _ _ _
  rw [hsplit] at hpow
  have hA0 : 0 ≤ eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) := Real.rpow_nonneg he0.le _
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hjhi0 : (0 : ℝ) < jhi := by exact_mod_cast (by omega : 0 < jhi)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hNs0 : (0 : ℝ) < Ns := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hDj : (0 : ℝ) < 2 * b * j * Ns * H := by positivity
  have hDjhi : (0 : ℝ) < 2 * b * jhi * Ns * H := by positivity
  have hmono := den_mono (b := b) hjj hNs0.le hH0.le
  calc eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) / (2 * b * jhi * Ns * H ^ 2) * H
      = eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) / (2 * b * jhi * Ns * H) := by
        field_simp
    _ ≤ (eps ^ ((1 : ℝ) / j)) ^ b * (eps ^ ((1 : ℝ) / j)) ^ k / (2 * b * j * Ns * H) :=
        div_le_div₀ (by positivity) (hm.trans hpow) hDj hmono
    _ = (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) * (eps ^ ((1 : ℝ) / j)) ^ k := by ring

/-- Case 1 bound: `14 √τ H ≤ λ^{b+6}`. -/
theorem case1_ok {b j jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ j) (hjj : j ≤ jhi)
    {Ns H eps : ℝ} (hNs : 1 ≤ Ns) (hH : 1 ≤ H) (he0 : 0 < eps) (he1 : eps ≤ 1) :
    14 * Real.sqrt (treeTau b jhi Ns H eps) * H ≤ (eps ^ ((1 : ℝ) / j)) ^ (b + 6) := by
  have hjhi : 8 ≤ jhi := by omega
  rw [sqrt_treeTau (by omega) (by omega) (by linarith) (by linarith) he0]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA0 : 0 ≤ eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) := Real.rpow_nonneg he0.le _
  have hA : eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) ≤ eps ^ (((b + 6 : ℕ) : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_ge he0 he1 (by push_cast; linarith)
  have hB : eps ^ (((b + 6 : ℕ) : ℝ) / 8) ≤ (eps ^ ((1 : ℝ) / j)) ^ (b + 6) :=
    lam_pow_ge he0 he1 hj (b + 6)
  have hden := den_ge_fourteen hb hjhi hNs hH
  have hc : 14 / (2 * b * jhi * Ns * H) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have key : 14 * (eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) / (2 * b * jhi * Ns * H ^ 2)) * H =
      (14 / (2 * b * jhi * Ns * H)) * eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) := by
    have hNs0 : (0 : ℝ) < Ns := by linarith
    have hH0 : (0 : ℝ) < H := by linarith
    have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hjhi' : (0 : ℝ) < jhi := by exact_mod_cast (by omega : 0 < jhi)
    field_simp
  rw [key]
  calc (14 / (2 * b * jhi * Ns * H)) * eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8)
      ≤ 1 * eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) := mul_le_mul_of_nonneg_right hc hA0
    _ = eps ^ (((3 * b + 16 : ℕ) : ℝ) / 8) := one_mul _
    _ ≤ eps ^ (((b + 6 : ℕ) : ℝ) / 8) := hA
    _ ≤ (eps ^ ((1 : ℝ) / j)) ^ (b + 6) := hB

/-- Counting: `∑_{f<b} |[8, k-f-8]| ≤ b k`. -/
theorem case2_count (b k : ℕ) : ∑ f ∈ range b, (Icc 8 (k - f - 8)).card ≤ b * k := by
  calc ∑ f ∈ range b, (Icc 8 (k - f - 8)).card ≤ ∑ f ∈ range b, k :=
        Finset.sum_le_sum fun f _ => by rw [Nat.card_Icc]; omega
    _ = b * k := by simp

/-- `μ* = λ^b / (2 b j N_s H) ≤ 1`. -/
theorem mustar_le_one {b j : ℕ} (hb : 1 ≤ b) (hj : 1 ≤ j) {Ns H eps : ℝ} (hNs : 1 ≤ Ns) (hH : 1 ≤ H)
    (he0 : 0 < eps) (he1 : eps ≤ 1) :
    (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) ≤ 1 := by
  have hL0 : 0 ≤ eps ^ ((1 : ℝ) / j) := (lam_pos he0 j).le
  have hL1 : eps ^ ((1 : ℝ) / j) ≤ 1 := lam_le_one he0 he1 j
  have hden := den_one hb hj hNs hH
  have hpowle : (eps ^ ((1 : ℝ) / j)) ^ b ≤ 1 := pow_le_one₀ hL0 hL1
  rw [div_le_one (by linarith)]
  linarith

/-- Case 2 bound: `b j N_s H μ*² λ^{k-b+1} ≤ μ* λ^k / 2` for `k ≥ b`. -/
theorem case2_ok {b j k : ℕ} (hb : 1 ≤ b) (hj : 1 ≤ j) (hbk : b ≤ k) {Ns H eps : ℝ} (hNs : 1 ≤ Ns)
    (hH : 1 ≤ H) (he0 : 0 < eps) (he1 : eps ≤ 1) :
    (b * j : ℝ) * Ns * H * ((eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H)) ^ 2 *
        (eps ^ ((1 : ℝ) / j)) ^ (k - b + 1) ≤
      (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) * (eps ^ ((1 : ℝ) / j)) ^ k / 2 := by
  have hL0 : 0 ≤ eps ^ ((1 : ℝ) / j) := (lam_pos he0 j).le
  have hL1 : eps ^ ((1 : ℝ) / j) ≤ 1 := lam_le_one he0 he1 j
  have hden := den_one hb hj hNs hH
  have hD : (0 : ℝ) < 2 * b * j * Ns * H := by linarith
  have key : (b * j : ℝ) * Ns * H * ((eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H)) ^ 2 *
        (eps ^ ((1 : ℝ) / j)) ^ (k - b + 1) =
      (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) *
        ((eps ^ ((1 : ℝ) / j)) ^ b * (eps ^ ((1 : ℝ) / j)) ^ (k - b + 1)) / 2 := by
    field_simp
  have hpow : (eps ^ ((1 : ℝ) / j)) ^ b * (eps ^ ((1 : ℝ) / j)) ^ (k - b + 1) =
      (eps ^ ((1 : ℝ) / j)) ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hk : (eps ^ ((1 : ℝ) / j)) ^ (k + 1) ≤ (eps ^ ((1 : ℝ) / j)) ^ k :=
    pow_le_pow_of_le_one hL0 hL1 (Nat.le_succ k)
  rw [key, hpow]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_left hk (div_nonneg (pow_nonneg hL0 _) hD.le)

end GwExponent.Algebra
