-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenEqual
import GwExponent.Algebra.TenDetChirp
import GwExponent.Algebra.TenNonvac

/-!
# Part Ten: headline theorems (tensor pieces cannot help a detector)

Source: `DETQ.md` sect. 1 and 6.
* `ten_thmT` (DETQ Thm T, exact sign model, no hypothesis on any circuit): a tensor piece `Φ ∈ Ŵ_1 ⊗ ⋯ ⊗ Ŵ_j` on
  disjoint colour classes has `(E_y Φ - E₀ Φ)² ≤ Var₀ Φ (∏_r (1 + e_r) - 1)`, `e_r` any row response bound.
* `ten_thmT_attained` (Thm T (c)): equality for `Ψ = ∏_r g_r`, `g_r` the row representers (`e_r = E₀ g_r² - 1`).
* `ten_lemmaF8` (Lemma F8): label mass of `{e_W ≥ s0} ≤ f8Const R k0 Kf / s0⁸`.
* `ten_thmS_chirp` (Thm S for the chirp): `9/(16K) log(1 + (c/4N0)²)⁸ ≤ q J⁹ d⁸ k0¹⁵ (729 Cbox8/m⁶) ∑_k (h^{2k}/k!)⁸`.
* `ten_det_chirp` (determinant corollary, `d = J = j`); its premise is satisfiable (`ten_det_nonvacuous`, TenNonvac).
Proofs: direct applications (no new mathematics in this file).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [DecidableEq κ] {Θ : Type*} [Fintype Θ]
  [DecidableEq Θ]

theorem ten_thmT (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (e : κ → ℝ) (he0 : ∀ r ∈ s, 0 ≤ e r) (hrow : ∀ r ∈ s, RowBound (W r) y (e r))
    {Φ : (ι → Bool) → ℝ} (hΦ : Φ ∈ tenSpan s W) :
    (mlExt Φ y - mlExt Φ 0) ^ 2 ≤ nullVar Φ * (∏ r ∈ s, (1 + e r) - 1) :=
  tensor_chi2 s C hdisj W hdep hone y e he0 hrow hΦ

theorem ten_thmT_attained (s : Finset κ) (C : κ → Finset ι) (hdisj : (s : Set κ).PairwiseDisjoint C)
    (W : κ → Submodule ℝ ((ι → Bool) → ℝ)) (hdep : RowDep s C W) (hone : ConstIn s W) (y : ι → ℝ)
    (g : κ → (ι → Bool) → ℝ) (hg : ∀ r ∈ s, g r ∈ W r)
    (hrep : ∀ r ∈ s, ∀ ψ ∈ W r, mlExt ψ y = mlExt (fun x => g r x * ψ x) 0) :
    (fun x => ∏ r ∈ s, g r x) ∈ tenSpan s W ∧
      (mlExt (fun x => ∏ r ∈ s, g r x) y - mlExt (fun x => ∏ r ∈ s, g r x) 0) ^ 2 =
        nullVar (fun x => ∏ r ∈ s, g r x) *
          (∏ r ∈ s, (1 + (mlExt (fun x => g r x ^ 2) 0 - 1)) - 1) :=
  ten_rep_equal s C hdisj W hdep hone y g hg hrep

theorem ten_lemmaF8 (μ : Θ → ι → ℝ) {k0 : ℕ} {Kf : ℕ → ℝ}
    (hF : ∀ k ∈ Icc 1 k0, FrameBound μ (8 * k) (Kf k)) (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k)
    {R : ℕ} {v : Fin R → (ι → Bool) → ℝ} (hv : NullOrthonormal v) (hc : ∀ i, mlExt (v i) 0 = 0)
    (hdeg : ∀ i, DegLe k0 (v i)) {s0 : ℝ} (hs0 : 0 < s0) :
    lmass (univ.filter (fun θ => s0 ≤ alphaSq μ v θ)) ≤ f8Const R k0 Kf / s0 ^ 8 :=
  ten_f8_mass μ hF hK0 hv hc hdeg hs0

end Generic

section Chirp

variable {κ : Type*} [DecidableEq κ] {π : Type*} [DecidableEq π]

theorem ten_thmS_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {k0 d J : ℕ} (hJ1 : 1 ≤ J)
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
        ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8) :=
  tensor_sum_lower_chirp m hm h hJ1 T s C hdisj R v hv hR hJ Φ hΦ p hp hc hN0 hσ hroot hsp

theorem ten_det_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {j k0 : ℕ} (hj : 1 ≤ j) (T : Finset π)
    (F : π → Fin j → Fin j → (CIdx m → Bool) → ℝ) (C : π → Fin j → Finset (CIdx m))
    (hdisj : ∀ t ∈ T, ((univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint (C t))
    (hdep : ∀ t ∈ T, ∀ r c, DepOn (C t r) (F t r c)) (hdeg : ∀ t ∈ T, ∀ r c, DegLe k0 (F t r c))
    (p : (CIdx m → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, detFun (F t) x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (detFun (F t))) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread (chirpMean m h) p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (j : ℝ) ^ 17 * (k0 : ℝ) ^ 15 * (729 * (Cbox8 : ℝ) / (m : ℝ) ^ 6) *
        ∑ k ∈ Icc 1 k0, (h ^ (2 * k) / (k.factorial : ℝ)) ^ 8 :=
  det_sum_lower_chirp m hm h hj T F C hdisj hdep hdeg p hp hc hN0 hσ hroot hsp

end Chirp

end GwExponent.Algebra
