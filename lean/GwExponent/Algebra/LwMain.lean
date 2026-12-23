-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LwHankel
import GwExponent.Algebra.LwThmH

/-!
# Part `Lw`: noise-stability response bound for arbitrary cube functions (headline theorems)

Source: `SIGNDET.md` sect. 2 (Prop LW (b), Thm H) and sect. 5 items 3, 7.

1. `lw_main_product` (Prop LW, product form; generic, pointwise, any real mean vector `y`, any `r > 0`): if `f` depends
   only on `W`, then `(E_y f - E₀ f)² ≤ Stab_r(f) (∏_{i∈W} (1 + yᵢ²/r) - 1)`, `Stab_r f = ∑_{S≠∅} r^{|S|} f̂(S)²`.
2. `lw_main_exp` (Prop LW (b)): `(E_y f - E₀ f)² ≤ Stab_r(f) (exp(t²/r) - 1)`, `t² = ∑_{i∈W} yᵢ²`.
3. `lw_main_chirp_spread` (chirp, no hypothesis on the chirp): a `(c, K)`-spread `f` with `Var₀ f > 0`, reading letters at
   the times `S`, with `Stab_r f ≤ s Var₀ f`, has `c² ≤ s (exp(|S| h²/(r n)) - 1)`, `n = m³`.
4. `lw_main_hankel`: the same for any statistic of a `d × d` Hankel/Toeplitz matrix of complex samples: `|S| → 2d - 1`.
5. `lw_main_thmH` (Thm H, from the named hypothesis `NoiseStabDecay` for a family): under
   `4 a h² ≤ c₁ n` and `2 a h² ln(C₁/τ²) ≤ c₁ n ln(1 + τ²)`, every family member `F d` (`d ≥ 1`, at most `a d` times)
   has `ΔF(θ)² ≤ τ² Var₀ F d` at every label; `lw_main_thmH_not_spread`: no member with `Var₀ > 0` is `(c, K)`-spread
   for `c > τ`.

Proof plan: each is `exact` of the package theorem (`lw_shift_sq_le_prod`, `lw_shift_sq_le_exp`, `lw_chirp_spread_times`,
`lw_chirp_hankel`, `lw_thmH_family`, `lw_thmH_not_spread`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem lw_main_product {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Finset ι} {f : (ι → Bool) → ℝ}
    (hW : DepOn W f) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ noiseStab f r * (∏ i ∈ W, (1 + y i ^ 2 / r) - 1) := by
  exact lw_shift_sq_le_prod hW y hr

theorem lw_main_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Finset ι} {f : (ι → Bool) → ℝ}
    (hW : DepOn W f) (y : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ noiseStab f r * (Real.exp ((∑ i ∈ W, y i ^ 2) / r) - 1) := by
  exact lw_shift_sq_le_exp hW y hr

theorem lw_main_chirp_spread (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f) {r s : ℝ} (hr : 0 < r) (hstab : noiseStab f r ≤ s * nullVar f)
    {c K : ℝ} (hc : 0 < c) (hsp : IsSpread (chirpMean m h) f c K) :
    c ^ 2 ≤ s * (Real.exp ((S.card : ℝ) * h ^ 2 / (r * (m : ℝ) ^ 3)) - 1) := by
  exact lw_chirp_spread_times m hm h hWS hW hσ hr hstab hc hsp

theorem lw_main_hankel (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {d : ℕ} (hd : 1 ≤ d) (τ : Fin (2 * d - 1) → Fin (m ^ 3))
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
  exact lw_chirp_hankel m hm h hd τ idx Φ hσ hr hstab hc hsp

theorem lw_main_thmH (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (F : ℕ → (CIdx m → Bool) → ℝ)
    (Wd : ℕ → Finset (CIdx m)) (Sd : ℕ → Finset (Fin (m ^ 3)))
    {a C₁ c₁ τ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hfam : ∀ d : ℕ, 1 ≤ d → (∀ i ∈ Wd d, i.1 ∈ Sd d) ∧ DepOn (Wd d) (F d) ∧
      ((Sd d).card : ℝ) ≤ a * d ∧ NoiseStabDecay (F d) C₁ c₁ d)
    (hn1 : 4 * a * h ^ 2 ≤ c₁ * (m : ℝ) ^ 3)
    (hn2 : 2 * a * h ^ 2 * Real.log (C₁ / τ ^ 2) ≤ c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2)) :
    ∀ d : ℕ, 1 ≤ d → ∀ θ : Label m, shift (chirpMean m h) (F d) θ ^ 2 ≤ τ ^ 2 * nullVar (F d) := by
  exact lw_thmH_family m hm h F Wd Sd ha hC₁ hc₁ hτ hfam hn1 hn2

theorem lw_main_thmH_not_spread (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {S : Finset (Fin (m ^ 3))}
    {W : Finset (CIdx m)} (hWS : ∀ i ∈ W, i.1 ∈ S) {f : (CIdx m → Bool) → ℝ} (hW : DepOn W f)
    (hσ : 0 < nullVar f)
    {d : ℕ} {a C₁ c₁ τ : ℝ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hτ : 0 < τ)
    (hS : (S.card : ℝ) ≤ a * d) (hNS : NoiseStabDecay f C₁ c₁ d)
    (hn1 : 4 * a * h ^ 2 ≤ c₁ * (m : ℝ) ^ 3)
    (hn2 : 2 * a * h ^ 2 * Real.log (C₁ / τ ^ 2) ≤ c₁ * (m : ℝ) ^ 3 * Real.log (1 + τ ^ 2))
    {c K : ℝ} (hτc : τ < c) :
    ¬ IsSpread (chirpMean m h) f c K := by
  exact lw_thmH_not_spread m hm h hWS hW hσ ha hC₁ hc₁ hτ hS hNS hn1 hn2 hτc

end GwExponent.Algebra
