-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TenPieceOff
import GwExponent.Algebra.TenSpreadMass
import GwExponent.Algebra.TenF8
import GwExponent.Algebra.TenOrthRow

/-!
# DETQ Theorem S: sums of tensor pieces (package `TenThmS`)

Pieces `t ∈ T`. Piece `t` has rows `s t` (at most `J` of them, `J ≥ 1`), pairwise disjoint classes `C t r`, and on each
row an orthonormal centred family `v t r` of `R t r ≤ d` functions of `x_{C t r}` of degree `≤ k0` (`OrthRow`); `Φ t` is
any element of `tenSpan (s t) (rowSpace (v t ·))` (row spaces `span(1, v_{t,r,1}, …)`). Colourings of different pieces are
arbitrary (may be incompatible), pieces may share letters and row functions. Let `p = ∑_t Φ t` be `(c, K)`-spread,
`c > 0`, `Var₀ p > 0`, `∑_t sd₀(Φ t) ≤ N0 sd₀(p)`, `N0 > 0`, and `FrameBound μ (8k) (Kf k)`, `Kf k ≥ 0` (`1 ≤ k ≤ k0`).
Then
  `9/(16K) · log(1 + (c/(4 N0))²)⁸ ≤ |T| · J⁹ · f8Const d k0 Kf`,
i.e. `q = |T| ≥ 9 log(1 + c²/(16 N0²))⁸ / (16 K J⁹ d⁸ k0¹⁵ ∑_k Kf k/(k!)⁸)`.
(The notes: `q ≥ N log(1 + c²/(16 N0²))⁸ / (4 K C_0 J⁹ d⁸ k_0¹⁶ H⁸)`; ours has `9/16` for `1/4` and the sum for
`k0 · max`.)
Source: DETQ.md sect. 1, Thm S and proof.

Proof plan. Put `τ = c/(4 N0) > 0`, `L = log(1 + τ²) > 0` (`Real.log_pos`), `s0 = L / J > 0`, and
`E = T.biUnion (fun t => (s t).biUnion (fun r => univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ)))`.
1. Off `E`: for `t ∈ T`, every `r ∈ s t` has `alphaSq μ (v t r) θ < s0` (`Finset.mem_biUnion`, `Finset.mem_filter`,
   `not_le`). Apply `ten_piece_off_shift` with `W r = rowSpace (v t r)`, `e r = alphaSq μ (v t r) θ` (nonneg by
   `alphaSq_nonneg'`, row bound by `rowBound_alphaSq` using `(hv t ht r hr).1` and the centring in `.2`),
   `RowDep` by `rowSpace_depOn`, `ConstIn` by `one_mem_rowSpace`. This gives `shift² ≤ τ² Var₀ Φ_t`.
2. `ten_spread_mass` gives `9/(16K) ≤ lmass E`.
3. `lmass E ≤ ∑_t ∑_{r ∈ s t} lmass{s0 ≤ alphaSq} ≤ ∑_t ∑_r f8Const (R t r) k0 Kf / s0⁸ ≤ |T| · J · f8Const d k0 Kf / s0⁸`
   (`lev_lmass_biUnion_le` twice, `ten_f8_mass`, `f8Const_mono`, `Finset.sum_le_card_nsmul` / `Finset.card_le`,
   `hJ`; `f8Const d k0 Kf ≥ 0`).
4. `1/s0⁸ = J⁸/L⁸` (`div_pow`), so `9/(16K) ≤ |T| J⁹ f8Const / L⁸`; multiply by `L⁸ > 0` (`le_div_iff₀`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
  {κ : Type*} [DecidableEq κ] {π : Type*} [DecidableEq π]

/-- `f8Const` is nonnegative when the coefficients `Kf k` (`1 ≤ k ≤ k0`) are nonnegative. -/
private theorem f8Const_nonneg (d k0 : ℕ) {Kf : ℕ → ℝ} (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k) :
    0 ≤ f8Const d k0 Kf := by
  unfold f8Const
  refine mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg d) 8) (pow_nonneg (Nat.cast_nonneg k0) 15)) ?_
  exact Finset.sum_nonneg fun k hk => div_nonneg (hK0 k hk) (pow_nonneg (Nat.cast_nonneg _) 8)

theorem tensor_sum_lower (μ : Θ → ι → ℝ) {k0 d J : ℕ} {Kf : ℕ → ℝ}
    (hF : ∀ k ∈ Icc 1 k0, FrameBound μ (8 * k) (Kf k)) (hK0 : ∀ k ∈ Icc 1 k0, 0 ≤ Kf k) (hJ1 : 1 ≤ J)
    (T : Finset π) (s : π → Finset κ) (C : π → κ → Finset ι)
    (hdisj : ∀ t ∈ T, ((s t : Finset κ) : Set κ).PairwiseDisjoint (C t))
    (R : π → κ → ℕ) (v : (t : π) → (r : κ) → Fin (R t r) → (ι → Bool) → ℝ)
    (hv : ∀ t ∈ T, ∀ r ∈ s t, OrthRow (C t r) k0 (v t r)) (hR : ∀ t ∈ T, ∀ r ∈ s t, R t r ≤ d)
    (hJ : ∀ t ∈ T, (s t).card ≤ J)
    (Φ : π → (ι → Bool) → ℝ) (hΦ : ∀ t ∈ T, Φ t ∈ tenSpan (s t) (fun r => rowSpace (v t r)))
    (p : (ι → Bool) → ℝ) (hp : ∀ x, p x = ∑ t ∈ T, Φ t x)
    {c K N0 : ℝ} (hc : 0 < c) (hN0 : 0 < N0) (hσ : 0 < nullVar p)
    (hroot : ∑ t ∈ T, Real.sqrt (nullVar (Φ t)) ≤ N0 * Real.sqrt (nullVar p))
    (hsp : IsSpread μ p c K) :
    9 / (16 * K) * Real.log (1 + (c / (4 * N0)) ^ 2) ^ 8 ≤
      (T.card : ℝ) * (J : ℝ) ^ 9 * f8Const d k0 Kf := by
  -- Notation: τ = c/(4 N0), L = log(1 + τ²) > 0, s0 = L/J > 0.
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (1 + (c / (4 * N0)) ^ 2) := ⟨_, rfl⟩
  have hτ : 0 < c / (4 * N0) := div_pos hc (by linarith)
  have hL : 0 < L := by
    rw [hLdef]
    have h2 : 0 < (c / (4 * N0)) ^ 2 := by positivity
    exact Real.log_pos (by linarith)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  obtain ⟨s0, hs0def⟩ : ∃ s0 : ℝ, s0 = L / J := ⟨_, rfl⟩
  have hs0 : 0 < s0 := by rw [hs0def]; exact div_pos hL hJpos
  -- The exceptional set: labels where some row constant reaches `s0`.
  obtain ⟨E, hEdef⟩ : ∃ E : Finset Θ, E = T.biUnion (fun t => (s t).biUnion
      (fun r => univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ))) := ⟨_, rfl⟩
  -- Off E every piece is weak (Cor T.1 with the row constants below `s0`).
  have hoff : ∀ θ, θ ∉ E → ∀ t ∈ T, shift μ (Φ t) θ ^ 2 ≤ (c / (4 * N0)) ^ 2 * nullVar (Φ t) := by
    intro θ hθ t ht
    have hsmall : ∀ r ∈ s t, alphaSq μ (v t r) θ ≤ Real.log (1 + (c / (4 * N0)) ^ 2) / J := by
      intro r hr
      have hlt : alphaSq μ (v t r) θ < s0 := by
        by_contra hge
        rw [not_lt] at hge
        apply hθ
        rw [hEdef]
        exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_biUnion.2
          ⟨r, hr, Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩⟩⟩
      rw [hs0def, hLdef] at hlt
      exact hlt.le
    have hdep : RowDep (s t) (C t) (fun r => rowSpace (v t r)) := by
      intro r hr φ hφ
      exact rowSpace_depOn (fun i => ((hv t ht r hr).2 i).1) hφ
    exact ten_piece_off_shift μ θ (s t) (C t) (hdisj t ht) (fun r => rowSpace (v t r)) hdep
      (fun r _ => one_mem_rowSpace (v t r)) (fun r => alphaSq μ (v t r) θ)
      (fun r _ => alphaSq_nonneg' μ (v t r) θ)
      (fun r hr => rowBound_alphaSq μ (hv t ht r hr).1 (fun i => ((hv t ht r hr).2 i).2.1) θ)
      (hJ t ht) hsmall (hΦ t ht)
  -- Spread mass: the exceptional set is heavy.
  have hmass := ten_spread_mass μ T Φ p hp hc hN0 hσ hroot hsp E hoff
  have hE1 : lmass E ≤ ∑ t ∈ T, lmass ((s t).biUnion
      (fun r => univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ))) := by
    rw [hEdef]
    exact lev_lmass_biUnion_le T _
  -- Each piece contributes at most `J` row masses, each at most `f8Const d k0 Kf / s0⁸`.
  have hF0 : 0 ≤ f8Const d k0 Kf := f8Const_nonneg d k0 hK0
  have hX0 : 0 ≤ f8Const d k0 Kf / s0 ^ 8 := div_nonneg hF0 (pow_nonneg hs0.le 8)
  have hpiece : ∀ t ∈ T, lmass ((s t).biUnion
      (fun r => univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ))) ≤ (J : ℝ) * (f8Const d k0 Kf / s0 ^ 8) := by
    intro t ht
    refine (lev_lmass_biUnion_le (s t) _).trans ?_
    calc ∑ r ∈ s t, lmass (univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ))
        ≤ ∑ _r ∈ s t, f8Const d k0 Kf / s0 ^ 8 := by
          refine Finset.sum_le_sum fun r hr => ?_
          refine (ten_f8_mass μ hF hK0 (hv t ht r hr).1 (fun i => ((hv t ht r hr).2 i).2.1)
            (fun i => ((hv t ht r hr).2 i).2.2) hs0).trans ?_
          exact div_le_div_of_nonneg_right (f8Const_mono hK0 (hR t ht r hr)) (pow_nonneg hs0.le 8)
      _ = ((s t).card : ℝ) * (f8Const d k0 Kf / s0 ^ 8) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (f8Const d k0 Kf / s0 ^ 8) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ t ht) hX0
  have hsum : ∑ t ∈ T, lmass ((s t).biUnion
      (fun r => univ.filter (fun θ => s0 ≤ alphaSq μ (v t r) θ)))
      ≤ ∑ _t ∈ T, (J : ℝ) * (f8Const d k0 Kf / s0 ^ 8) := Finset.sum_le_sum hpiece
  have hconst : ∑ _t ∈ T, (J : ℝ) * (f8Const d k0 Kf / s0 ^ 8)
      = (T.card : ℝ) * ((J : ℝ) * (f8Const d k0 Kf / s0 ^ 8)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have key : 9 / (16 * K) ≤ (T.card : ℝ) * ((J : ℝ) * (f8Const d k0 Kf / s0 ^ 8)) := by
    rw [← hconst]
    exact hmass.trans (hE1.trans hsum)
  -- Clear the denominators: `J · s0⁻⁸ · L⁸ = J⁹`.
  have hid : (J : ℝ) * (f8Const d k0 Kf / s0 ^ 8) * L ^ 8 = (J : ℝ) ^ 9 * f8Const d k0 Kf := by
    rw [hs0def, div_pow]
    field_simp
  rw [← hLdef]
  calc 9 / (16 * K) * L ^ 8
      ≤ ((T.card : ℝ) * ((J : ℝ) * (f8Const d k0 Kf / s0 ^ 8))) * L ^ 8 :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = (T.card : ℝ) * ((J : ℝ) * (f8Const d k0 Kf / s0 ^ 8) * L ^ 8) := by ring
    _ = (T.card : ℝ) * ((J : ℝ) ^ 9 * f8Const d k0 Kf) := by rw [hid]
    _ = (T.card : ℝ) * (J : ℝ) ^ 9 * f8Const d k0 Kf := by ring

end GwExponent.Algebra
