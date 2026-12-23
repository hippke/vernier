-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeLamArith

/-!
# The λ-induction of Thm B (package `TreeLambda`)

Pure real recursion. If `Φ ≥ 0` satisfies the leaf bound `Φ_k ≤ √τ H` (`8 ≤ k < k_L`) and the split recursion
`Φ_k ≤ ∑_{f∈[b,b+6]} √τ H Φ_{k-f} + ∑_{f<b} ∑_{k1∈[8,k-f-8]} N_s H Φ_{k1} Φ_{k-f-k1}` (`k_L ≤ k ≤ j`) with
`τ = treeTau b jhi N_s H ε`, then `Φ_j ≤ ε` for `8 ≤ j ≤ jhi`.

Proof plan (TREE Thm B). Claim `Φ_k ≤ μ* λ^k` for `8 ≤ k ≤ j` by strong induction (`Nat.strong_induction_on`):
leaves by `leaf_ok`; for `k ≥ k_L`: case-1 children `k - f ∈ [8, k)` (`k - f ≥ b + 10`), each term
`≤ √τ H μ* λ^{k-b-6}` (`λ ≤ 1`, `pow_le_pow_of_le_one`), 7 terms, `case1_ok` gives `≤ μ* λ^k / 2`; case-2 children
`k1, k - f - k1 ∈ [8, k)`, each term `≤ N_s H μ*² λ^{k-f} ≤ N_s H μ*² λ^{k-b+1}`, at most `b k ≤ b j` terms
(`case2_count`), `case2_ok`. Conclude `Φ_j ≤ μ* λ^j ≤ λ^j = ε` (`mustar_le_one`, `lam_pow_j`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strong induction for the claim `Φ_k ≤ μ* λ^k` (`8 ≤ k ≤ j`), with `s = √τ`, `λ = lam`, `μ* = mu` abstract.
Leaves use `hleaf`/`hleafC`; the split step uses `hc1` (case 1: 7 terms) and `hc2` (case 2: counted terms). -/
private lemma treeLambda_claim {b j : ℕ} (hb : 8 ≤ b) (hj8 : 8 ≤ j) {Ns H s lam mu : ℝ}
    (hNs0 : 0 ≤ Ns) (hH0 : 0 ≤ H) (hs0 : 0 ≤ s) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu)
    (Φ : ℕ → ℝ) (hΦ0 : ∀ k, 0 ≤ Φ k)
    (hleaf : ∀ k, 8 ≤ k → k < kLeaf b → Φ k ≤ s * H)
    (hleafC : ∀ k, k < kLeaf b → s * H ≤ mu * lam ^ k)
    (hc1 : 14 * s * H ≤ lam ^ (b + 6))
    (hc2 : ∀ k, b ≤ k → k ≤ j → (b : ℝ) * j * Ns * H * mu ^ 2 * lam ^ (k - b + 1) ≤ mu * lam ^ k / 2)
    (hstep : ∀ k, kLeaf b ≤ k → k ≤ j →
      Φ k ≤ ∑ f ∈ Icc b (b + 6), s * H * Φ (k - f) +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (Φ k1 * Φ (k - f - k1))) :
    ∀ k, 8 ≤ k → k ≤ j → Φ k ≤ mu * lam ^ k := by
  have hsH0 : 0 ≤ s * H := mul_nonneg hs0 hH0
  have hD0 : ∀ k : ℕ, 0 ≤ Ns * H * (mu ^ 2 * lam ^ (k - b + 1)) := fun k =>
    mul_nonneg (mul_nonneg hNs0 hH0) (mul_nonneg (sq_nonneg mu) (pow_nonneg hlam0 _))
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk8 hkj
  by_cases hkL : k < kLeaf b
  · exact (hleaf k hk8 hkL).trans (hleafC k hkL)
  · have hkL' : kLeaf b ≤ k := not_lt.mp hkL
    have hk2b : 2 * b + 16 ≤ k := by unfold kLeaf at hkL'; omega
    -- case 1: the seven children k - f, f ∈ [b, b+6]
    have hS1 : ∑ f ∈ Icc b (b + 6), s * H * Φ (k - f) ≤ 7 * (s * H * mu * lam ^ (k - b - 6)) := by
      have hterm : ∀ f ∈ Icc b (b + 6), s * H * Φ (k - f) ≤ s * H * mu * lam ^ (k - b - 6) := by
        intro f hf
        rw [mem_Icc] at hf
        obtain ⟨hf1, hf2⟩ := hf
        have h1 := ih (k - f) (by omega) (by omega) (by omega)
        have h2 : lam ^ (k - f) ≤ lam ^ (k - b - 6) := pow_le_pow_of_le_one hlam0 hlam1 (by omega)
        calc s * H * Φ (k - f) ≤ s * H * (mu * lam ^ (k - f)) := mul_le_mul_of_nonneg_left h1 hsH0
          _ ≤ s * H * (mu * lam ^ (k - b - 6)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hmu0) hsH0
          _ = s * H * mu * lam ^ (k - b - 6) := by ring
      calc ∑ f ∈ Icc b (b + 6), s * H * Φ (k - f)
          ≤ ∑ f ∈ Icc b (b + 6), s * H * mu * lam ^ (k - b - 6) := Finset.sum_le_sum hterm
        _ = 7 * (s * H * mu * lam ^ (k - b - 6)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show b + 6 + 1 - b = 7 by omega]
          push_cast
          ring
    have hS1' : 7 * (s * H * mu * lam ^ (k - b - 6)) ≤ mu * lam ^ k / 2 := by
      have hX : 0 ≤ mu * lam ^ (k - b - 6) := mul_nonneg hmu0 (pow_nonneg hlam0 _)
      have h := mul_le_mul_of_nonneg_right hc1 hX
      have hpow : lam ^ (b + 6) * lam ^ (k - b - 6) = lam ^ k := by
        rw [← pow_add]; congr 1; omega
      have e : lam ^ (b + 6) * (mu * lam ^ (k - b - 6)) = mu * lam ^ k := by
        rw [← hpow]; ring
      rw [e] at h
      linarith
    -- case 2: the double sum over f < b and k1 ∈ [8, k - f - 8]
    have hS2 : ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (Φ k1 * Φ (k - f - k1))
        ≤ mu * lam ^ k / 2 := by
      have hterm : ∀ f ∈ range b, ∀ k1 ∈ Icc 8 (k - f - 8),
          Ns * H * (Φ k1 * Φ (k - f - k1)) ≤ Ns * H * (mu ^ 2 * lam ^ (k - b + 1)) := by
        intro f hf k1 hk1
        rw [mem_range] at hf
        rw [mem_Icc] at hk1
        obtain ⟨hk1a, hk1b⟩ := hk1
        have hA := ih k1 (by omega) hk1a (by omega)
        have hB := ih (k - f - k1) (by omega) (by omega) (by omega)
        have hprod : Φ k1 * Φ (k - f - k1) ≤ mu * lam ^ k1 * (mu * lam ^ (k - f - k1)) :=
          mul_le_mul hA hB (hΦ0 _) (mul_nonneg hmu0 (pow_nonneg hlam0 _))
        have hexp : lam ^ k1 * lam ^ (k - f - k1) = lam ^ (k - f) := by
          rw [← pow_add]; congr 1; omega
        have hpow : lam ^ (k - f) ≤ lam ^ (k - b + 1) :=
          pow_le_pow_of_le_one hlam0 hlam1 (by omega)
        have hmu2 : mu * lam ^ k1 * (mu * lam ^ (k - f - k1)) = mu ^ 2 * lam ^ (k - f) := by
          rw [← hexp]; ring
        have hsq : Φ k1 * Φ (k - f - k1) ≤ mu ^ 2 * lam ^ (k - b + 1) :=
          calc Φ k1 * Φ (k - f - k1) ≤ mu * lam ^ k1 * (mu * lam ^ (k - f - k1)) := hprod
            _ = mu ^ 2 * lam ^ (k - f) := hmu2
            _ ≤ mu ^ 2 * lam ^ (k - b + 1) := mul_le_mul_of_nonneg_left hpow (sq_nonneg mu)
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hNs0 hH0)
      have hcount : ((∑ f ∈ range b, (Icc 8 (k - f - 8)).card : ℕ) : ℝ) ≤ (b : ℝ) * k := by
        exact_mod_cast case2_count b k
      calc ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (Φ k1 * Φ (k - f - k1))
          ≤ ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (mu ^ 2 * lam ^ (k - b + 1)) :=
            Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun k1 hk1 => hterm f hf k1 hk1
        _ = ∑ f ∈ range b, ((Icc 8 (k - f - 8)).card : ℝ) * (Ns * H * (mu ^ 2 * lam ^ (k - b + 1))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ = ((∑ f ∈ range b, (Icc 8 (k - f - 8)).card : ℕ) : ℝ) * (Ns * H * (mu ^ 2 * lam ^ (k - b + 1))) := by
            rw [Nat.cast_sum, Finset.sum_mul]
        _ ≤ (b : ℝ) * k * (Ns * H * (mu ^ 2 * lam ^ (k - b + 1))) :=
            mul_le_mul_of_nonneg_right hcount (hD0 k)
        _ ≤ (b : ℝ) * j * (Ns * H * (mu ^ 2 * lam ^ (k - b + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (hD0 k)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) (Nat.cast_nonneg b)
        _ = (b : ℝ) * j * Ns * H * mu ^ 2 * lam ^ (k - b + 1) := by ring
        _ ≤ mu * lam ^ k / 2 := hc2 k (by omega) hkj
    calc Φ k ≤ ∑ f ∈ Icc b (b + 6), s * H * Φ (k - f) +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (Φ k1 * Φ (k - f - k1)) := hstep k hkL' hkj
      _ ≤ 7 * (s * H * mu * lam ^ (k - b - 6)) + mu * lam ^ k / 2 := add_le_add hS1 hS2
      _ ≤ mu * lam ^ k / 2 + mu * lam ^ k / 2 := by linarith
      _ = mu * lam ^ k := by ring

theorem lambda_induction {b jhi j : ℕ} (hb : 8 ≤ b) (hj8 : 8 ≤ j) (hjj : j ≤ jhi) {Ns H eps : ℝ}
    (hNs : 1 ≤ Ns) (hH : 1 ≤ H) (he0 : 0 < eps) (he1 : eps ≤ 1) (Φ : ℕ → ℝ) (hΦ0 : ∀ k, 0 ≤ Φ k)
    (hleaf : ∀ k, 8 ≤ k → k < kLeaf b → Φ k ≤ Real.sqrt (treeTau b jhi Ns H eps) * H)
    (hstep : ∀ k, kLeaf b ≤ k → k ≤ j →
      Φ k ≤ ∑ f ∈ Icc b (b + 6), Real.sqrt (treeTau b jhi Ns H eps) * H * Φ (k - f) +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8), Ns * H * (Φ k1 * Φ (k - f - k1))) :
    Φ j ≤ eps := by
  have hb1 : 1 ≤ b := by omega
  have hj1 : 1 ≤ j := by omega
  have hNs0 : 0 ≤ Ns := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hlam0 : 0 ≤ eps ^ ((1 : ℝ) / j) := (lam_pos he0 j).le
  have hlam1 : eps ^ ((1 : ℝ) / j) ≤ 1 := lam_le_one he0 he1 j
  have hmu0 : 0 ≤ (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) := by
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hNs' : (0 : ℝ) < Ns := by linarith
    have hH' : (0 : ℝ) < H := by linarith
    exact div_nonneg (pow_nonneg hlam0 _)
      (mul_pos (mul_pos (mul_pos (mul_pos two_pos hb') hj') hNs') hH').le
  have key := treeLambda_claim (Ns := Ns) (H := H) (s := Real.sqrt (treeTau b jhi Ns H eps))
    (lam := eps ^ ((1 : ℝ) / j)) (mu := (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H))
    hb hj8 hNs0 hH0 (Real.sqrt_nonneg _) hlam0 hlam1 hmu0 Φ hΦ0 hleaf
    (fun k hk => leaf_ok hb hj8 hjj hk hNs hH he0 he1)
    (case1_ok hb hj8 hjj hNs hH he0 he1)
    (fun k hbk hkj => case2_ok hb1 hj1 hbk hNs hH he0 he1) hstep
  have hjpow := lam_pow_j he0 hj1
  calc Φ j ≤ (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) * (eps ^ ((1 : ℝ) / j)) ^ j :=
        key j hj8 le_rfl
    _ = (eps ^ ((1 : ℝ) / j)) ^ b / (2 * b * j * Ns * H) * eps := by rw [hjpow]
    _ ≤ 1 * eps := mul_le_mul_of_nonneg_right (mustar_le_one hb1 hj1 hNs hH he0 he1) he0.le
    _ = eps := one_mul eps

end GwExponent.Algebra
