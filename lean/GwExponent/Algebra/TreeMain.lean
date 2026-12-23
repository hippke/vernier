-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeChirp
import GwExponent.Algebra.TreeParams

/-!
# Thm B / Cor B: headline (package `TreeMain`)

For every `a > 0` (in particular every `a > 1/2`, the detectable regime), `A ≥ 0`, `c > 0`, `ε > 0` there is `N0` such
that for all `m ≥ N0` (`n = m³`, `L = log n`, `h = L^a`, chirp labels): every circuit with multilinear output (H1),
`σ > 0`, `(c, K)`-spread (`K > 0`), with Fourier tails (L8) below degree 8 and (U) above `jhi` of at most `cσ/8` each,
for any `8 ≤ jhi ≤ L^A` (TREE's `jhi = e² h² + L` is `≤ L^{2a+1}` for large `L`), and satisfying (S) with constant
`N_s ≥ 1` on its full gate spans, has `n^{2 - ε} < K N_s⁴ s`. No degree window, no (W), no `J_crit`, no norm
hypothesis on chain or tree terms: the only cancellation hypothesis is (S).

Proof plan. `N0` from `tree_params`; `H := hPow a m ^ 31` (`H ≥ 1`; `h^f ≤ h^{31} ≤ H √(f!)` for `f < 32` since
`h ≥ 1`, `pow_le_pow_right₀`, `Real.one_le_sqrt`… `√(f!) ≥ 1`); `tree_size_bound_chirp8`; chain with `tree_params`
(`H⁴ = h^{124}`, `pow_mul`): `m⁶ ε^{10} < K s N_s⁴ ε^{10} n^ε`, cancel `ε^{10} > 0`; then `n^{2-ε} = m⁶ / n^ε`
(`Real.rpow_sub`, `Real.rpow_two`, as SpineMain), `div_lt_iff₀`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tree_lower_asymp {a A c ε : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (K Ns : ℝ) (jhi : ℕ),
      8 ≤ jhi → (jhi : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ A → 0 < K → 1 ≤ Ns →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤
        c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      TreeS C 8 jhi Ns →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * Ns ^ 4 * C.size := by
  obtain ⟨N0, hN0⟩ := tree_params (a := a) (A := A) (c := c) (ε := ε) ha hA hc hε
  refine ⟨N0, fun m hm C K Ns jhi hj hjhi hK hNs hML hσ hsp hL hU hTS => ?_⟩
  obtain ⟨hm1, hhpow, hpar⟩ := hN0 m hm
  have hpar' := hpar jhi hj hjhi
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hn : (0 : ℝ) < ((m : ℝ) ^ 3) := pow_pos (by linarith) 3
  -- `H = h ^ 31` covers every factorial moment `h ^ f`, `f < 32`
  have hH1 : 1 ≤ hPow a m ^ 31 := one_le_pow₀ hhpow
  have hHf : ∀ f, f < 32 → hPow a m ^ f ≤ hPow a m ^ 31 * Real.sqrt (f.factorial : ℝ) := by
    intro f hf
    have h1 : hPow a m ^ f ≤ hPow a m ^ 31 := pow_le_pow_right₀ hhpow (by omega)
    have h2 : (1 : ℝ) ≤ Real.sqrt (f.factorial : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.factorial_pos f)
    calc hPow a m ^ f ≤ hPow a m ^ 31 := h1
      _ = hPow a m ^ 31 * 1 := (mul_one _).symm
      _ ≤ hPow a m ^ 31 * Real.sqrt (f.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
  have hT := tree_size_bound_chirp8 m hm1 (by linarith : 0 < hPow a m) hc hK C hML hσ hsp hj hNs hH1
    hHf hL hU hTS
  have hH4 : (hPow a m ^ 31) ^ 4 = hPow a m ^ 124 := by rw [← pow_mul]
  have hTeps : 0 < treeEps c jhi := treeEps_pos hc hj
  have hT10 : 0 < treeEps c jhi ^ 10 := pow_pos hTeps 10
  have hX : 0 ≤ K * (C.size : ℝ) * Ns ^ 4 :=
    mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _)
  have key : (m : ℝ) ^ 6 * treeEps c jhi ^ 10 <
      (K * (C.size : ℝ) * Ns ^ 4) * (treeEps c jhi ^ 10 * ((m : ℝ) ^ 3) ^ ε) := by
    calc (m : ℝ) ^ 6 * treeEps c jhi ^ 10
        < 4 * 729 * 256 * (Cbox8 : ℝ) * K * C.size * Ns ^ 4 * (hPow a m ^ 31) ^ 4 *
            (jhi : ℝ) ^ 2 * (7 * jhi + 32) := hT
      _ = (K * (C.size : ℝ) * Ns ^ 4) *
            (4 * 729 * 256 * (Cbox8 : ℝ) * hPow a m ^ 124 * (jhi : ℝ) ^ 2 * (7 * jhi + 32)) := by
          rw [hH4]; ring
      _ ≤ (K * (C.size : ℝ) * Ns ^ 4) * (treeEps c jhi ^ 10 * ((m : ℝ) ^ 3) ^ ε) :=
          mul_le_mul_of_nonneg_left hpar' hX
  -- cancel `treeEps ^ 10 > 0`: `m⁶ < K s N_s⁴ · n^ε`
  have h2 : (m : ℝ) ^ 6 < K * (C.size : ℝ) * Ns ^ 4 * ((m : ℝ) ^ 3) ^ ε := by
    refine lt_of_mul_lt_mul_right ?_ hT10.le
    calc (m : ℝ) ^ 6 * treeEps c jhi ^ 10
        < (K * (C.size : ℝ) * Ns ^ 4) * (treeEps c jhi ^ 10 * ((m : ℝ) ^ 3) ^ ε) := key
      _ = (K * (C.size : ℝ) * Ns ^ 4 * ((m : ℝ) ^ 3) ^ ε) * treeEps c jhi ^ 10 := by ring
  -- `n^{2-ε} = m⁶ / n^ε`
  have hεpos : (0 : ℝ) < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn ε
  rw [Real.rpow_sub hn, div_lt_iff₀ hεpos, Real.rpow_two]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < K * (C.size : ℝ) * Ns ^ 4 * ((m : ℝ) ^ 3) ^ ε := h2
    _ = (K * Ns ^ 4 * C.size) * ((m : ℝ) ^ 3) ^ ε := by ring

end GwExponent.Algebra
