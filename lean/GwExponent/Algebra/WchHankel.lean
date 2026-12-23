-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.WchChirp

/-!
# Chirp: statistics of a small Hankel or Toeplitz matrix are not spread (package `WchHankel`)

Source: `TOEPLITZ.md` sect. 7 (first bullet: "det H(x) of size d reads 2d - 1 letters.
So it is dead ... for d <= n ln(1 + c²)/(2 h²)").

Statements (`m ≥ 1`, `0 < c`, positive null variance, `(c, K)`-spread for `chirpMean m h`, any `K`):
* `wch_chirp_spread_window`: a statistic `x ↦ Φ (k ↦ (x(τ k, 0), x(τ k, 1)))` of the complex samples at `N` times
  `τ : Fin N → Fin (m³)` (`τ` need not be injective) satisfies `ln(1 + c²) ≤ N h²/m³`.
* `wch_chirp_hankel`: a statistic of a `d × d` matrix whose entry `(i, j)` is the complex sample at the time
  `τ (idx i j)`, `idx : Fin d → Fin d → Fin (2d - 1)`, satisfies `ln(1 + c²) ≤ (2d - 1) h²/m³`.
  Hankel: `idx i j = i + j`; Toeplitz: `idx i j = i + (d - 1 - j)`; `τ k = a + k` for a window starting at `a`.
  **Headline:** any statistic (determinant, traces of powers, eigenvalues, ...) of a `d × d` Hankel or Toeplitz
  matrix of the data reads `2d - 1` samples, so it cannot be a `(c, K)`-spread detector unless
  `d ≥ (1 + n ln(1 + c²)/h²)/2 > n ln(1 + c²)/(2 h²)`, `n = m³`.

Proof plan.
1. `wch_chirp_spread_window`: `S := Finset.univ.image τ`, `W := S ×ˢ Finset.univ` (letters at those times).
   `hWS : ∀ i ∈ W, i.1 ∈ S` (`Finset.mem_product`). `DepOn W f`: for `x, x'` agreeing on `W`, `congrArg Φ`,
   `funext k`, `Prod.ext` with `hx (τ k, 0) (by simp [W, S])` and `hx (τ k, 1) (by simp [W, S])`.
   Apply `wch_chirp_spread_times m hm h hWS hdep hσ hc hsp`, then `S.card ≤ N`
   (`Finset.card_image_le.trans (by simp)`; `Finset.card_univ`, `Fintype.card_fin`) and monotonicity in the card
   (`div_le_div_of_nonneg_right`, `mul_le_mul_of_nonneg_right`, `sq_nonneg`, `Nat.cast_le`).
2. `wch_chirp_hankel`: `wch_chirp_spread_window` with `N = 2d - 1`, `Φ' v = Φ (fun i j => v (idx i j))`
   (the detector is definitionally the same: `exact` or `show` then `exact`), and `((2d - 1 : ℕ) : ℝ) = 2d - 1`
   from `hd : 1 ≤ d` (`Nat.cast_sub (by omega)`, `push_cast`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- A statistic of the complex samples at `N` times is not spread unless `N h²/m³ ≥ ln(1 + c²)`. -/
theorem wch_chirp_spread_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {N : ℕ} (τ : Fin N → Fin (m ^ 3))
    (Φ : (Fin N → Bool × Bool) → ℝ)
    (hσ : 0 < nullVar (fun x : CIdx m → Bool => Φ (fun k => (x (τ k, 0), x (τ k, 1)))))
    {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x : CIdx m → Bool => Φ (fun k => (x (τ k, 0), x (τ k, 1)))) c K) :
    Real.log (1 + c ^ 2) ≤ (N : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by
  classical
  set S : Finset (Fin (m ^ 3)) := Finset.univ.image τ with hSdef
  set W : Finset (CIdx m) := S ×ˢ Finset.univ with hWdef
  have hWS : ∀ i ∈ W, i.1 ∈ S := fun i hi => (Finset.mem_product.mp hi).1
  have hdep : DepOn W (fun x : CIdx m → Bool => Φ (fun k => (x (τ k, 0), x (τ k, 1)))) := by
    intro x x' hx
    have hmem : ∀ k : Fin N, ∀ q : Fin 2, (τ k, q) ∈ W := fun k q =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem τ (Finset.mem_univ k), Finset.mem_univ _⟩
    have h0 : ∀ k : Fin N, x (τ k, 0) = x' (τ k, 0) := fun k => hx (τ k, 0) (hmem k 0)
    have h1 : ∀ k : Fin N, x (τ k, 1) = x' (τ k, 1) := fun k => hx (τ k, 1) (hmem k 1)
    dsimp only
    congr 1
    funext k
    rw [h0 k, h1 k]
  have key := wch_chirp_spread_times m hm h (S := S) (W := W) hWS hdep hσ hc hsp
  have hcard : S.card ≤ N := Finset.card_image_le.trans (by simp)
  have hcardR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  calc Real.log (1 + c ^ 2) ≤ (S.card : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := key
    _ ≤ (N : ℝ) * h ^ 2 / (m : ℝ) ^ 3 := by gcongr

/-- Hankel/Toeplitz headline: a statistic of a `d × d` matrix of samples at `2d - 1` times is not spread
unless `(2d - 1) h²/m³ ≥ ln(1 + c²)`. -/
theorem wch_chirp_hankel (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {d : ℕ} (hd : 1 ≤ d) (τ : Fin (2 * d - 1) → Fin (m ^ 3))
    (idx : Fin d → Fin d → Fin (2 * d - 1)) (Φ : (Fin d → Fin d → Bool × Bool) → ℝ)
    (hσ : 0 < nullVar (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))))
    {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) c K) :
    Real.log (1 + c ^ 2) ≤ (2 * (d : ℝ) - 1) * h ^ 2 / (m : ℝ) ^ 3 := by
  have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have key := wch_chirp_spread_window m hm h (N := 2 * d - 1) τ
    (fun v => Φ (fun i j => v (idx i j))) hσ hc hsp
  rw [hcast] at key
  exact key

end GwExponent.Algebra
