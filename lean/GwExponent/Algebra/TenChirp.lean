-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenThmS
import GwExponent.Algebra.Unconditional

/-!
# Theorem S for the chirp, no hypothesis on the chirp (package `TenChirp`)

`tensor_sum_lower` with `μ = chirpMean m h`, `Kf k = 729 Cbox8 h^{16k}/m⁶` (`chirp_frame_uncond` at length `8k ≥ 8`):
  `9/(16K) · log(1 + (c/(4 N0))²)⁸ ≤ q · J⁹ · d⁸ · k0¹⁵ · (729 Cbox8/m⁶) · ∑_{k=1}^{k0} (h^{2k}/k!)⁸`,
`q = |T|`, `N = m⁶ = n²` labels. With `d, J ≤ polylog`, `k0 = O(1)`, `h = (log n)^a`:
`q ≥ n² / (K (log n)^{O(a)} N0¹⁶)` (the asymptotic reading is not formalised; the statement is finite).
Source: DETQ.md sect. 1, Thm S, chirp line.

Proof plan. Apply `tensor_sum_lower` with `Kf k = 729 * Cbox8 * h ^ (2 * (8 * k)) / m ^ 6`:
`hF k hk := chirp_frame_uncond m hm h (8 * k) (by omega using (mem_Icc.1 hk).1)`; `hK0`: `positivity`-style
(`h ^ (2 * _) = (h ^ _) ^ 2 ≥ 0` via `pow_mul`, `sq_nonneg`; `Cbox8 ≥ 0` as a cast; `m ^ 6 > 0`).
Then rewrite `f8Const d k0 Kf` into the closed form: unfold `f8Const`, `Finset.mul_sum`, termwise
`h ^ (2 * (8 * k)) / (k!)⁸ = (h ^ (2 * k) / k!)⁸` (`div_pow`, `← pow_mul`, `ring_nf`), `ring`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {κ : Type*} [DecidableEq κ] {π : Type*} [DecidableEq π]

theorem tensor_sum_lower_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {k0 d J : ℕ} (hJ1 : 1 ≤ J)
    (T : Finset π) (s : π → Finset κ) (C : π → κ → Finset (CIdx m))
    (hdisj : ∀ t ∈ T, ((s t : Finset κ) : Set κ).PairwiseDisjoint (C t))
    (R : π → κ → ℕ) (v : (t : π) → (r : κ) → Fin (R t r) → (CIdx m → Bool) → ℝ)
    (hv : ∀ t ∈ T, ∀ r ∈ s t, OrthRow (C t r) k0 (v t r)) (hR : ∀ t ∈ T, ∀ r ∈ s t, R t r ≤ d)
    (hJ : ∀ t ∈ T, (s t).card ≤ J)
    (Φ : π → (CIdx m → Bool) → ℝ) (hΦ : ∀ t ∈ T, Φ t ∈ tenSpan (s t) (fun r => rowSpace (v t r)))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (J : ℝ) ^ 9 * ((d : ℝ) ^ 8 * (k0 : ℝ) ^ 15 * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
        ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8) := by
  -- The chirp power `h ^ (2 * (8 * k))` is the eighth power of `h ^ (2 * k)`.
  have hpow : ∀ k : ℕ, h ^ (2 * (8 * k)) = (h ^ (2 * k)) ^ 8 := fun k => by
    rw [← pow_mul]
    ring_nf
  have key := tensor_sum_lower (chirpMean m h) (k0 := k0) (d := d) (J := J)
    (Kf := fun k => 729 * (Cbox8 : ℝ) * h ^ (2 * (8 * k)) / (m : ℝ) ^ 6)
    (fun k hk => chirp_frame_uncond m hm h (8 * k) (by have := (mem_Icc.1 hk).1; omega))
    (fun k _ => by
      rw [hpow k]
      have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        positivity
      positivity)
    hJ1 T s C hdisj R v hv hR hJ Φ hΦ p hp hc hN0 hσ hroot hsp
  -- The sum defining `f8Const` equals the closed form (termwise `(a / b)^8`).
  have hsum : ∑ k ∈ Icc 1 k0, 729 * (Cbox8 : ℝ) * h ^ (2 * (8 * k)) / (m : ℝ) ^ 6 /
      (k.factorial : ℝ) ^ 8 =
      (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) * ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, hpow k]
    ring
  have hEq : f8Const d k0 (fun k => 729 * (Cbox8 : ℝ) * h ^ (2 * (8 * k)) / (m : ℝ) ^ 6) =
      (d : ℝ) ^ 8 * (k0 : ℝ) ^ 15 * ((729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
        ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8) := by
    simp only [f8Const]
    rw [← hsum]
  refine key.trans_eq ?_
  rw [hEq]
  ring

end GwExponent.Algebra
