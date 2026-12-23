-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwChirp

/-!
# Noise-unstable Hankel/Toeplitz statistics (package `LwHankel`)

Statements (`m ≥ 1`, `r > 0`, `c > 0`, `Var₀ F > 0`, `Stab_r F ≤ s Var₀ F`, `F` `(c, K)`-spread for `chirpMean m h`):
* `lw_chirp_hankel` (complex samples, as `wch_chirp_hankel`): `F x = Φ(z)` with `z_{ij}` the complex sample
  `(x(τ(idx i j), 0), x(τ(idx i j), 1))`, `idx : Fin d → Fin d → Fin (2d-1)` (Hankel `i + j`, Toeplitz, any placement),
  `τ : Fin (2d-1) → Fin n`. Then `c² ≤ s (exp((2d - 1) h²/(r m³)) - 1)`.
* `lw_chirp_hankel_real` (real letters, the notes' version): `F x = Φ(x ∘ ℓ ∘ idx)` with letters
  `ℓ : Fin (2d-1) → CIdx m` whose times lie in `S`. Then `c² ≤ s (exp(|S| h²/(r m³)) - 1)`.
  For `2d - 1` consecutive interleaved real letters `|S| ≤ d` (the notes' `t² ≤ h² d/n`).

Source: SIGNDET.md sect. 2 (Thm H setting, remark "every contiguous square block"), TOEPLITZ sect. 7.

Proof plan.
1. `lw_chirp_hankel`: copy the window construction of `wch_chirp_spread_window` (`WchHankel`):
   `S := univ.image τ`, `W := S ×ˢ univ`, `hWS` from `Finset.mem_product`, `DepOn` by `congr 1; funext i j; rw [h0, h1]`
   where `h0 : x (τ k, 0) = x' (τ k, 0)` from `hx` and membership. Apply `lw_chirp_spread_times` (with
   `f := fun x => Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))`, which is the statement's function).
   Then `S.card ≤ 2d - 1` (`Finset.card_image_le.trans (by simp)`), cast `((2d-1 : ℕ) : ℝ) = 2d - 1`
   (`Nat.cast_sub (by omega)`, `push_cast`, `ring`), and monotonicity `s (exp a - 1) ≤ s (exp b - 1)` for `a ≤ b`,
   which needs `0 ≤ s`: from `0 ≤ noiseStab ≤ s σ²`, `σ² > 0` (`lw_noiseStab_nonneg`, `nonneg_of_mul_nonneg_left`
   or `by_contra` + `nlinarith`). Exponent monotone: `div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right _ (sq_nonneg h)) (by positivity)`.
2. `lw_chirp_hankel_real`: `W := univ.image ℓ`; `hWS` from `Finset.mem_image` and `hS`; `DepOn` by
   `congr 1; funext i j; exact hx _ (Finset.mem_image_of_mem ℓ (Finset.mem_univ _))`; apply `lw_chirp_spread_times`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lw_chirp_hankel (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {d : ℕ} (hd : 1 ≤ d) (τ : Fin (2 * d - 1) → Fin (m ^ 3))
    (idx : Fin d → Fin d → Fin (2 * d - 1)) (Φ : (Fin d → Fin d → Bool × Bool) → ℝ)
    (hσ : 0 < nullVar (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))))
    {r s : ℝ} (hr : 0 < r)
    (hstab : noiseStab (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) r ≤
        s * nullVar (fun x : CIdx m → Bool =>
          Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))))
    {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) c K) :
    c ^ 2 ≤ s * (Real.exp ((2 * (d : ℝ) - 1) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
  classical
  have hWS : ∀ i ∈ (univ.image τ) ×ˢ (univ : Finset (Fin 2)), i.1 ∈ univ.image τ :=
    fun i hi => (Finset.mem_product.mp hi).1
  have hdep : DepOn ((univ.image τ) ×ˢ (univ : Finset (Fin 2)))
      (fun x : CIdx m → Bool => Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) := by
    intro x x' hx
    have hmem : ∀ i j : Fin d, ∀ q : Fin 2, (τ (idx i j), q) ∈
        (univ.image τ) ×ˢ (univ : Finset (Fin 2)) := fun i j q =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem τ (Finset.mem_univ _), Finset.mem_univ _⟩
    have h0 : ∀ i j : Fin d, x (τ (idx i j), 0) = x' (τ (idx i j), 0) := fun i j =>
      hx _ (hmem i j 0)
    have h1 : ∀ i j : Fin d, x (τ (idx i j), 1) = x' (τ (idx i j), 1) := fun i j =>
      hx _ (hmem i j 1)
    dsimp only
    congr 1
    funext i j
    rw [h0 i j, h1 i j]
  have hcard : (univ.image τ).card ≤ 2 * d - 1 := Finset.card_image_le.trans (by simp)
  have hcastR : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcardR : ((univ.image τ).card : ℝ) ≤ 2 * (d : ℝ) - 1 := by
    rw [← hcastR]
    exact_mod_cast hcard
  have hs : 0 ≤ s := by
    have hnn := lw_noiseStab_nonneg (fun x : CIdx m → Bool =>
      Φ (fun i j => (x (τ (idx i j), 0), x (τ (idx i j), 1)))) hr.le
    by_contra hneg
    have hneg' : s < 0 := not_le.mp hneg
    nlinarith
  have key := lw_chirp_spread_times m hm h hWS hdep hσ hr hstab hc hsp
  have hexp : ((univ.image τ).card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3) ≤
      (2 * (d : ℝ) - 1) * h ^ 2 / (r * (m : ℝ) ^ 3) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg hr.le (by positivity))
    exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg h)
  calc c ^ 2 ≤ s * (Real.exp (((univ.image τ).card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := key
    _ ≤ s * (Real.exp ((2 * (d : ℝ) - 1) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
        apply mul_le_mul_of_nonneg_left _ hs
        linarith [Real.exp_le_exp.2 hexp]

theorem lw_chirp_hankel_real (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {d : ℕ} (ℓ : Fin (2 * d - 1) → CIdx m)
    {S : Finset (Fin (m ^ 3))} (hS : ∀ k, (ℓ k).1 ∈ S)
    (idx : Fin d → Fin d → Fin (2 * d - 1)) (Φ : (Fin d → Fin d → Bool) → ℝ)
    (hσ : 0 < nullVar (fun x : CIdx m → Bool => Φ (fun i j => x (ℓ (idx i j)))))
    {r s : ℝ} (hr : 0 < r)
    (hstab : noiseStab (fun x : CIdx m → Bool => Φ (fun i j => x (ℓ (idx i j)))) r ≤
      s * nullVar (fun x : CIdx m → Bool => Φ (fun i j => x (ℓ (idx i j)))))
    {c K : ℝ} (hc : 0 < c)
    (hsp : IsSpread (chirpMean m h) (fun x : CIdx m → Bool => Φ (fun i j => x (ℓ (idx i j)))) c K) :
    c ^ 2 ≤ s * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
  have hWS : ∀ i ∈ univ.image ℓ, i.1 ∈ S := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hS k
  have hdep : DepOn (univ.image ℓ) (fun x : CIdx m → Bool => Φ (fun i j => x (ℓ (idx i j)))) := by
    intro x x' hx
    dsimp only
    congr 1
    funext i j
    exact hx _ (Finset.mem_image_of_mem ℓ (Finset.mem_univ _))
  exact lw_chirp_spread_times m hm h hWS hdep hσ hr hstab hc hsp

end GwExponent.Algebra
