-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.GaussDefs

/-!
# Real to complex, Cauchy-Schwarz over channels (package `GaussChannel`)

Source: GE.md Thm 2.1 Step 1 and (iii). For one source `(κ, a, λ)` with `0 ≤ κ ≤ κmax`, `∑_c |a_c|² ≤ 1`, and a real
vector `u`, with `w_{c,k} = cplxOf u c k`:
`(∑_{j : k(j) ∈ K} s_j u_j)² ≤ β² ∑_c |∑_{k∈K} conj(w_{c,k}) v_k(λ)|²`; per coordinate `s_j² ≤ β²`; per time
`∑_{c,r} s_{(c,k,r)}² ≤ β²`; in total `∑_j s_j² ≤ Nt β²`.

Proof plan.
* `sig_pair`: `∑_{r : Fin 2} s_{(c,k,r)} u_{(c,k,r)} = Re(conj(w_{c,k}) z_{c,k})` (`Fin.sum_univ_two`, `Complex.mul_re`,
  `Complex.conj_re`, `Complex.conj_im`, unfold `gSig`, `cplxOf`).
* `channel_bound`: regroup the sum over `GIdx = Fin cch × Fin Nt × Fin 2` (`Fintype.sum_prod_type`, `Finset.sum_filter`)
  as `Re X`, `X = (√κ/(D√B)) ∑_c a_c Y_c`, `Y_c = ∑_{k∈K} conj(w_{c,k}) v_k`; `(Re X)² ≤ ‖X‖²` (`Complex.sq_abs_sub_sq_re`
  or `Complex.re_sq_le_normSq`); `‖∑_c a_c Y_c‖² ≤ (∑‖a_c‖²)(∑‖Y_c‖²)` (Cauchy-Schwarz: `inner_mul_le_norm_mul_norm`
  in `EuclideanSpace ℂ (Fin cch)` or `Finset.sum_mul_sq_le_sq_mul_sq` on norms after `norm_sum_le`);
  `(√κ/(D√B))² = κ/(D²B) ≤ κmax/(D²B)` (`Real.sq_sqrt`).
* `gSig_sq_le`, `gSig_time_le`, `gSig_total_le`: `|v_k| = 1` (`eC`: `Complex.norm_exp_ofReal_mul_I`), `‖a_c‖² ≤ 1`,
  `re² + im² = ‖z‖²` (`Complex.sq_norm`, `Complex.normSq_apply`), sum over times (`Finset.card_fin`).
-/

open Finset

namespace GwExponent.Algebra

variable {cch Nt : ℕ}

/-- `e(x)` has modulus one. -/
private lemma norm_eC_one (x : ℝ) : ‖eC x‖ = 1 := by
  have h : eC x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    unfold eC; congr 1; push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

/-- The phasor `v_k(λ) = e(λ·p(t_k) + φ_k)` has modulus one. -/
private lemma norm_gPhasor_one (t φ : ℝ) (lam : ℝ × ℝ × ℝ) : ‖gPhasor t φ lam‖ = 1 :=
  norm_eC_one _

/-- The squared scale `(√κ / (D √B))²` is at most `β² = κmax / (D² B)`. -/
private lemma sq_scale_le {B D κ κmax : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ0 : 0 ≤ κ) (hκ : κ ≤ κmax) :
    (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 ≤ gaussBetaSq κmax D B := by
  unfold gaussBetaSq
  rw [div_pow, mul_pow, Real.sq_sqrt hκ0, Real.sq_sqrt hB.le]
  exact div_le_div_of_nonneg_right hκ (mul_pos (pow_pos hD 2) hB).le

/-- The two real coordinates of block `(c, k)` pair against `u` to `Re(conj(w_{c,k}) z_{c,k})`,
with `z_{c,k} = s a_c v_k` and `s = √κ / (D √B)`. -/
private lemma pair_re (t φ : Fin Nt → ℝ) (B D κ : ℝ) (a : Fin cch → ℂ) (lam : ℝ × ℝ × ℝ)
    (u : GIdx cch Nt → ℝ) (c : Fin cch) (k : Fin Nt) :
    ∑ r : Fin 2, gSig t φ B D κ a lam (c, k, r) * u (c, k, r) =
      (starRingEnd ℂ (cplxOf u c k) *
        (((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) * a c * gPhasor (t k) (φ k) lam)).re := by
  simp [Fin.sum_univ_two, gSig, gSigC, cplxOf, Complex.mul_re]
  ring

/-- The two real coordinates of block `(c, k)` have squares summing to `s² |a_c|²`. -/
private lemma pair_sq (t φ : Fin Nt → ℝ) (B D κ : ℝ) (a : Fin cch → ℂ) (lam : ℝ × ℝ × ℝ)
    (c : Fin cch) (k : Fin Nt) :
    ∑ r : Fin 2, gSig t φ B D κ a lam (c, k, r) ^ 2 =
      (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 * ‖a c‖ ^ 2 := by
  have hz : ‖((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) * a c * gPhasor (t k) (φ k) lam‖ ^ 2
      = (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 * ‖a c‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_gPhasor_one, Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow,
      sq_abs]
  have hre : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hz, ← hre]
  simp [Fin.sum_univ_two, gSig, gSigC]

/-- Cauchy-Schwarz over channels: `‖∑_c a_c Y_c‖² ≤ (∑_c |a_c|²) (∑_c ‖Y_c‖²)`, hence
`≤ ∑_c ‖Y_c‖²` when `∑_c |a_c|² ≤ 1`. -/
private lemma norm_sum_mul_sq_le (a : Fin cch → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) (Y : Fin cch → ℂ) :
    ‖∑ c, a c * Y c‖ ^ 2 ≤ ∑ c, ‖Y c‖ ^ 2 := by
  have h1 : ‖∑ c, a c * Y c‖ ≤ ∑ c, ‖a c‖ * ‖Y c‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => le_of_eq (norm_mul _ _))
  have h2 : (∑ c, ‖a c‖ * ‖Y c‖) ^ 2 ≤ (∑ c, ‖a c‖ ^ 2) * ∑ c, ‖Y c‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hQ : 0 ≤ ∑ c, ‖Y c‖ ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h3 : (∑ c, ‖a c‖ ^ 2) * ∑ c, ‖Y c‖ ^ 2 ≤ ∑ c, ‖Y c‖ ^ 2 :=
    mul_le_of_le_one_left hQ ha
  calc ‖∑ c, a c * Y c‖ ^ 2 ≤ (∑ c, ‖a c‖ * ‖Y c‖) ^ 2 := by gcongr
    _ ≤ _ := h2.trans h3


theorem channel_bound (t φ : Fin Nt → ℝ) {B D κ κmax : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κmax) (a : Fin cch → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) (lam : ℝ × ℝ × ℝ)
    (K : Finset (Fin Nt)) (u : GIdx cch Nt → ℝ) :
    (∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), gSig t φ B D κ a lam j * u j) ^ 2 ≤
      gaussBetaSq κmax D B *
        ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 := by
  -- the real pairing is the real part of `X = s ∑_c a_c Y_c`
  have hL : ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 ∈ K), gSig t φ B D κ a lam j * u j =
      (∑ c, ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) *
        (((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) * a c * gPhasor (t k) (φ k) lam)).re := by
    simp only [Complex.re_sum]
    have hK : ∀ g : Fin Nt → ℝ, ∑ k ∈ K, g k = ∑ k, if k ∈ K then g k else 0 := by
      intro g
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, hK]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ K
    · simp only [hk, ↓reduceIte]
      rw [← pair_re]
    · simp [hk]
  have hX : (∑ c, ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) *
      (((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) * a c * gPhasor (t k) (φ k) lam)) =
      ((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hL, hX]
  have hn : (((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
      ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam).re ^ 2 ≤
      ‖((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)
  have hn2 : ‖((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
      ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 =
      (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 *
        ‖∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hA := norm_sum_mul_sq_le a ha (fun c => ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam)
  have hQ : 0 ≤ ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 :=
    Finset.sum_nonneg fun c _ => sq_nonneg _
  calc (((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
      ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam).re ^ 2
      ≤ ‖((Real.sqrt κ / (D * Real.sqrt B) : ℝ) : ℂ) *
        ∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 := hn
    _ = (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 *
        ‖∑ c, a c * ∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 := hn2
    _ ≤ (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 *
        ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hA (sq_nonneg _)
    _ ≤ gaussBetaSq κmax D B *
        ∑ c, ‖∑ k ∈ K, starRingEnd ℂ (cplxOf u c k) * gPhasor (t k) (φ k) lam‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (sq_scale_le hB hD hκ0 hκ) hQ

theorem gSig_sq_le (t φ : Fin Nt → ℝ) {B D κ κmax : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κmax) (a : Fin cch → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) (lam : ℝ × ℝ × ℝ) (j : GIdx cch Nt) :
    gSig t φ B D κ a lam j ^ 2 ≤ gaussBetaSq κmax D B := by
  obtain ⟨c, k, r⟩ := j
  have h1 : gSig t φ B D κ a lam (c, k, r) ^ 2 ≤
      ∑ r' : Fin 2, gSig t φ B D κ a lam (c, k, r') ^ 2 :=
    Finset.single_le_sum (f := fun r' : Fin 2 => gSig t φ B D κ a lam (c, k, r') ^ 2)
      (fun r' _ => sq_nonneg _) (Finset.mem_univ r)
  have h2 : ‖a c‖ ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun c' => ‖a c'‖ ^ 2) (fun c' _ => sq_nonneg _)
      (Finset.mem_univ c)) ha
  rw [pair_sq] at h1
  exact h1.trans ((mul_le_of_le_one_right (sq_nonneg _) h2).trans (sq_scale_le hB hD hκ0 hκ))

theorem gSig_time_le (t φ : Fin Nt → ℝ) {B D κ κmax : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κmax) (a : Fin cch → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) (lam : ℝ × ℝ × ℝ) (k : Fin Nt) :
    ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 = k), gSig t φ B D κ a lam j ^ 2 ≤
      gaussBetaSq κmax D B := by
  have hsum : ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 = k), gSig t φ B D κ a lam j ^ 2 =
      ∑ c, ∑ r : Fin 2, gSig t φ B D κ a lam (c, k, r) ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  rw [hsum]
  calc ∑ c, ∑ r : Fin 2, gSig t φ B D κ a lam (c, k, r) ^ 2
      = ∑ c, (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 * ‖a c‖ ^ 2 :=
        Finset.sum_congr rfl fun c _ => pair_sq t φ B D κ a lam c k
    _ = (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 * ∑ c, ‖a c‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt κ / (D * Real.sqrt B)) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) ha
    _ ≤ gaussBetaSq κmax D B := sq_scale_le hB hD hκ0 hκ

theorem gSig_total_le (t φ : Fin Nt → ℝ) {B D κ κmax : ℝ} (hB : 0 < B) (hD : 0 < D) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κmax) (a : Fin cch → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) (lam : ℝ × ℝ × ℝ) :
    ∑ j, gSig t φ B D κ a lam j ^ 2 ≤ Nt * gaussBetaSq κmax D B := by
  calc ∑ j, gSig t φ B D κ a lam j ^ 2
      = ∑ k : Fin Nt, ∑ j ∈ univ.filter (fun j : GIdx cch Nt => j.2.1 = k), gSig t φ B D κ a lam j ^ 2 :=
        (Finset.sum_fiberwise univ (fun j : GIdx cch Nt => j.2.1) _).symm
    _ ≤ ∑ _k : Fin Nt, gaussBetaSq κmax D B :=
        Finset.sum_le_sum fun k _ => gSig_time_le t φ hB hD hκ0 hκ a ha lam k
    _ = Nt * gaussBetaSq κmax D B := by simp

end GwExponent.Algebra
