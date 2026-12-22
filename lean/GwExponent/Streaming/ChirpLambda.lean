-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.LargeSieve

/-!
# The truncated chirp ensemble has small second-moment operator norm

With the central times `|t| < w` switched off, `E_θ ⟨μ_θ, a⟩² ≤ 300 (h²/n) w⁻² ‖a‖²`.

Proof. `⟨μ_θ, a⟩ = (h/√n) Re ∑_l c_l e^{i φ_l}` with `c_l = a_{l,0} - i a_{l,1}` over retained
times. For fixed `(i, j)` absorb `e^{2πi(i t + j t²)/16}` into `c_l`; the remaining phase is
`2π k y_l`, `y_l = t_l³/16 ∈ [-1/128, 1/128]`. Retained grid times satisfy
`|t_l³ - t_{l'}³| = |t_l - t_{l'}| (t_l² + t_l t_{l'} + t_{l'}²) ≥ w²/n` (same sign: `≥ t_l²`; opposite
signs: `≥ (t_l² + t_{l'}²)/2`), so `δ = w²/(16 n)`. Apply `large_sieve` with `n = m³` frequencies
`k`: the average over `k` is at most `(4 + 256/w²) ‖c‖² ≤ 257 w⁻² ‖a‖²` (`w ≤ 1/2`); average over
`(i, j)` and use `(Re z)² ≤ |z|²`. Indices are reindexed from `{l : |t_l| ≥ w}` to `Fin L`.
-/

open Finset

namespace GwExponent.Streaming

/-! ### Geometry of the retained sample times -/

/-- Indices of the retained sample times, `|t_l| ≥ w` (the others are switched off). -/
private noncomputable def chirpRet (m : ℕ) (w : ℝ) : Finset (Fin (m ^ 3)) :=
  univ.filter (fun l => ¬ |ctime m l| < w)

/-- Sample times lie in `[-1/2, 1/2]`. -/
private lemma chirp_ctime_abs_le {m : ℕ} (hm : 0 < m) (l : Fin (m ^ 3)) : |ctime m l| ≤ 1 / 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hl : ((l : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by
    have h1 : (l : ℕ) + 1 ≤ m ^ 3 := l.isLt
    exact_mod_cast h1
  have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := by positivity
  rw [abs_le]
  unfold ctime
  constructor
  · have : 0 ≤ (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 := by positivity
    linarith
  · have : (((l : ℕ) : ℝ) + 1 / 2) / (m : ℝ) ^ 3 ≤ 1 := by
      rw [div_le_one hn]; linarith
    linarith

/-- Distinct sample times differ by at least `1/n`, `n = m³`. -/
private lemma chirp_ctime_gap {m : ℕ} (hm : 0 < m) {l l' : Fin (m ^ 3)} (hne : l ≠ l') :
    1 / (m : ℝ) ^ 3 ≤ |ctime m l - ctime m l'| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hv : ((l : ℕ) : ℝ) ≠ ((l' : ℕ) : ℝ) := by
    intro h; exact hne (Fin.ext (by exact_mod_cast h))
  have h1 : (1 : ℝ) ≤ |((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)| := by
    have hv' : (l : ℕ) ≠ (l' : ℕ) := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hv' with h | h
    · have : ((l : ℕ) : ℝ) + 1 ≤ ((l' : ℕ) : ℝ) := by exact_mod_cast h
      rcases abs_cases (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    · have : ((l' : ℕ) : ℝ) + 1 ≤ ((l : ℕ) : ℝ) := by exact_mod_cast h
      rcases abs_cases (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hid : ctime m l - ctime m l' = (((l : ℕ) : ℝ) - ((l' : ℕ) : ℝ)) / (m : ℝ) ^ 3 := by
    unfold ctime; ring
  rw [hid, abs_div, abs_of_pos hn]
  gcongr

/-- On `|t|, |s| ≥ w`: `w² ≤ t² + t s + s²`. -/
private lemma chirp_quad_ge {t s w : ℝ} (hw : 0 ≤ w) (ht : w ≤ |t|) (hs : w ≤ |s|) :
    w ^ 2 ≤ t ^ 2 + t * s + s ^ 2 := by
  have h1 : w ^ 2 ≤ t ^ 2 := by
    have := mul_self_le_mul_self hw ht; nlinarith [sq_abs t]
  have h2 : w ^ 2 ≤ s ^ 2 := by
    have := mul_self_le_mul_self hw hs; nlinarith [sq_abs s]
  nlinarith [sq_nonneg (t + s)]

/-- Retained times are `w²/(16 n)`-separated after the cube map `t ↦ t³/16`. -/
private lemma chirp_cube_sep {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 ≤ w) {l l' : Fin (m ^ 3)}
    (hne : l ≠ l') (hl : w ≤ |ctime m l|) (hl' : w ≤ |ctime m l'|) :
    w ^ 2 / (16 * (m : ℝ) ^ 3) ≤ |ctime m l ^ 3 / 16 - ctime m l' ^ 3 / 16| := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hid : ctime m l ^ 3 / 16 - ctime m l' ^ 3 / 16 =
      (ctime m l - ctime m l') * (ctime m l ^ 2 + ctime m l * ctime m l' + ctime m l' ^ 2) / 16 := by
    ring
  have hq := chirp_quad_ge hw hl hl'
  have hq0 : 0 ≤ ctime m l ^ 2 + ctime m l * ctime m l' + ctime m l' ^ 2 :=
    le_trans (sq_nonneg w) hq
  have hd := chirp_ctime_gap hm hne
  rw [div_le_iff₀ hn] at hd
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_mul,
    abs_of_nonneg hq0]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := mul_le_mul_of_nonneg_right hd hq0
  nlinarith

/-! ### Trigonometric and complex bookkeeping -/

/-- Real part of a rotated coefficient `(a₀ - i a₁) e^{iφ}`. -/
private lemma chirp_re_term (a0 a1 φ : ℝ) :
    ((a0 - a1 * Complex.I) * Complex.exp (φ * Complex.I)).re = a0 * Real.cos φ + a1 * Real.sin φ := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The truncated-mean inner product as a real part of a complex sum over retained times. -/
private lemma chirp_trunc_sum (m : ℕ) (h w : ℝ) (θ : Label m) (a : CIdx m → ℝ) :
    ∑ j, truncMean m h w θ j * a j =
      h / Real.sqrt ((m : ℝ) ^ 3) * ∑ l ∈ chirpRet m w,
        (a (l, 0) * Real.cos (cphase m θ l) + a (l, 1) * Real.sin (cphase m θ l)) := by
  rw [Fintype.sum_prod_type, chirpRet, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Fin.sum_univ_two]
  by_cases hc : |ctime m l| < w
  · simp [truncMean, hc]
  · simp [truncMean, chirpMean, hc]
    ring

/-- The squared real part is at most the squared modulus. -/
private lemma chirp_re_sq_le (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [mul_self_nonneg z.im]

/-! ### Large sieve restricted to a finite index set -/

/-- The large sieve for the sub-family `S` of separated points (reindexing `S` by `Fin S.card`). -/
private lemma chirp_sieve {N : ℕ} (S : Finset (Fin N)) (y : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ l, |y l| ≤ 1 / 4) (hsep : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → δ ≤ |y l - y l'|) (n : ℕ)
    (c : Fin N → ℂ) :
    ∑ k : Fin n, ‖∑ l ∈ S, c l * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y l : ℝ))‖ ^ 2
      ≤ (4 * n + 16 / δ) * ∑ l ∈ S, ‖c l‖ ^ 2 := by
  have hmem : ∀ r, S.orderEmbOfFin rfl r ∈ S := fun r => Finset.orderEmbOfFin_mem S rfl r
  have hinj : Function.Injective (S.orderEmbOfFin rfl) := (S.orderEmbOfFin rfl).injective
  have hmap := Finset.map_orderEmbOfFin_univ S (rfl : S.card = S.card)
  have hsum : ∀ g : Fin N → ℂ, ∑ r : Fin S.card, g (S.orderEmbOfFin rfl r) = ∑ l ∈ S, g l := by
    intro g
    conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
    rfl
  have hsumR : ∀ g : Fin N → ℝ, ∑ r : Fin S.card, g (S.orderEmbOfFin rfl r) = ∑ l ∈ S, g l := by
    intro g
    conv_rhs => rw [← hmap]
    rw [Finset.sum_map]
    rfl
  have key : ∑ k : Fin n, ‖∑ r : Fin S.card,
        c (S.orderEmbOfFin rfl r) * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y (S.orderEmbOfFin rfl r) : ℝ))‖ ^ 2
      ≤ (4 * n + 16 / δ) * ∑ r : Fin S.card, ‖c (S.orderEmbOfFin rfl r)‖ ^ 2 :=
    large_sieve (fun r => y (S.orderEmbOfFin rfl r)) hδ (fun r => hy _)
      (fun r r' hne => hsep _ (hmem r) _ (hmem r') (fun h => hne (hinj h))) n (fun r => c (S.orderEmbOfFin rfl r))
  have hk : ∀ k : Fin n, (∑ l ∈ S, c l * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y l : ℝ)))
      = ∑ r : Fin S.card, c (S.orderEmbOfFin rfl r) * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y (S.orderEmbOfFin rfl r) : ℝ)) :=
    fun k => (hsum (fun l => c l * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y l : ℝ)))).symm
  have hc : ∑ l ∈ S, ‖c l‖ ^ 2 = ∑ r : Fin S.card, ‖c (S.orderEmbOfFin rfl r)‖ ^ 2 :=
    (hsumR (fun l => ‖c l‖ ^ 2)).symm
  simp only [hk]
  rw [hc]
  exact key

theorem chirp_lambda (m : ℕ) (hm : 1 ≤ m) (h : ℝ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 2)
    (a : CIdx m → ℝ) :
    (∑ θ, (∑ j, truncMean m h w θ j * a j) ^ 2) / Fintype.card (Label m) ≤
      300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 * ∑ j, a j ^ 2 := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  -- complex coefficients and the complex sums `Z θ` over the retained times
  let c : Fin (m ^ 3) → ℂ := fun l => ((a (l, 0) : ℝ) : ℂ) - ((a (l, 1) : ℝ) : ℂ) * Complex.I
  let Z : Label m → ℂ := fun θ =>
    ∑ l ∈ chirpRet m w, c l * Complex.exp (((cphase m θ l : ℝ) : ℂ) * Complex.I)
  have hZre : ∀ θ, (Z θ).re = ∑ l ∈ chirpRet m w,
      (a (l, 0) * Real.cos (cphase m θ l) + a (l, 1) * Real.sin (cphase m θ l)) := by
    intro θ
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun l _ => chirp_re_term _ _ _)
  have hT : ∀ θ, (∑ j, truncMean m h w θ j * a j) ^ 2 = h ^ 2 / (m : ℝ) ^ 3 * (Z θ).re ^ 2 := by
    intro θ
    rw [chirp_trunc_sum, hZre, mul_pow, div_pow, Real.sq_sqrt hn.le]
  have hsumT : ∑ θ, (∑ j, truncMean m h w θ j * a j) ^ 2 ≤
      h ^ 2 / (m : ℝ) ^ 3 * ∑ θ, ‖Z θ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun θ _ => ?_)
    rw [hT θ]
    exact mul_le_mul_of_nonneg_left (chirp_re_sq_le _) (by positivity)
  -- for fixed `(i, j)` the large sieve over the frequencies `k`
  have hsieve : ∀ (i : Fin m) (j : Fin (m ^ 2)),
      ∑ k : Fin (m ^ 3), ‖Z (i, j, k)‖ ^ 2 ≤
        (4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ l ∈ chirpRet m w, ‖c l‖ ^ 2 := by
    intro i j
    let g : Fin (m ^ 3) → ℂ := fun l => c l * Complex.exp
      (((2 * Real.pi * (((i : ℕ) : ℝ) * ctime m l + ((j : ℕ) : ℝ) * ctime m l ^ 2) / 16 : ℝ) : ℂ)
        * Complex.I)
    have hδ : 0 < w ^ 2 / (16 * (m : ℝ) ^ 3) := by positivity
    have hy : ∀ l : Fin (m ^ 3), |ctime m l ^ 3 / 16| ≤ 1 / 4 := by
      intro l
      have h1 := chirp_ctime_abs_le hm0 l
      have ha := abs_nonneg (ctime m l)
      have h2 : |ctime m l| ^ 3 ≤ 1 / 8 := by
        nlinarith [mul_nonneg ha ha, mul_le_mul h1 h1 ha (by norm_num)]
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num)]
      nlinarith
    have hsep : ∀ l ∈ chirpRet m w, ∀ l' ∈ chirpRet m w, l ≠ l' →
        w ^ 2 / (16 * (m : ℝ) ^ 3) ≤ |ctime m l ^ 3 / 16 - ctime m l' ^ 3 / 16| := by
      intro l hl l' hl' hne
      simp only [chirpRet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl hl'
      exact chirp_cube_sep hm0 hw.le hne hl hl'
    have hS := chirp_sieve (chirpRet m w) (fun l => ctime m l ^ 3 / 16) hδ hy hsep
      (m ^ 3) g
    have hgn : ∀ l, ‖g l‖ = ‖c l‖ := by
      intro l
      simp only [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hZk : ∀ k : Fin (m ^ 3), Z (i, j, k) = ∑ l ∈ chirpRet m w,
        g l * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * (ctime m l ^ 3 / 16) : ℝ)) := by
      intro k
      refine Finset.sum_congr rfl (fun l _ => ?_)
      have hexp : Complex.exp (((cphase m (i, j, k) l : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (((i : ℕ) : ℝ) * ctime m l + ((j : ℕ) : ℝ) * ctime m l ^ 2) / 16 : ℝ) : ℂ)
            * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * (ctime m l ^ 3 / 16) : ℝ)) := by
        rw [← Complex.exp_add]
        congr 1
        unfold cphase
        push_cast
        ring
      show c l * Complex.exp (((cphase m (i, j, k) l : ℝ) : ℂ) * Complex.I) = _
      rw [hexp]
      simp only [g]
      ring
    have hk : ∑ k : Fin (m ^ 3), ‖Z (i, j, k)‖ ^ 2 = ∑ k : Fin (m ^ 3),
        ‖∑ l ∈ chirpRet m w, g l * Complex.exp
          (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * (ctime m l ^ 3 / 16) : ℝ))‖ ^ 2 :=
      Finset.sum_congr rfl (fun k _ => by rw [hZk k])
    have hcast : (16 : ℝ) / (w ^ 2 / (16 * (m : ℝ) ^ 3)) = 256 * (m : ℝ) ^ 3 / w ^ 2 := by
      field_simp
      ring
    rw [hk]
    refine hS.trans (le_of_eq ?_)
    simp only [hgn]
    rw [hcast]
    push_cast
    ring
  -- sum over all labels
  have hcA : ∑ l ∈ chirpRet m w, ‖c l‖ ^ 2 ≤ ∑ j, a j ^ 2 := by
    have hc2 : ∀ l, ‖c l‖ ^ 2 = a (l, 0) ^ 2 + a (l, 1) ^ 2 := by
      intro l
      simp only [c]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [hc2]
    calc ∑ l ∈ chirpRet m w, (a (l, 0) ^ 2 + a (l, 1) ^ 2)
        ≤ ∑ l : Fin (m ^ 3), (a (l, 0) ^ 2 + a (l, 1) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = ∑ j, a j ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp [Fin.sum_univ_two]
  have hB : 0 ≤ 4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2 := by positivity
  have hall : ∑ θ, ‖Z θ‖ ^ 2 ≤
      (m : ℝ) * (m : ℝ) ^ 2 * ((4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ j, a j ^ 2) := by
    calc ∑ θ, ‖Z θ‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin (m ^ 2), ∑ k : Fin (m ^ 3), ‖Z (i, j, k)‖ ^ 2 := by
          simp only [Fintype.sum_prod_type]
      _ ≤ ∑ i : Fin m, ∑ j : Fin (m ^ 2),
            (4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ l ∈ chirpRet m w, ‖c l‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsieve i j))
      _ = (m : ℝ) * (m : ℝ) ^ 2 * ((4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) *
            ∑ l ∈ chirpRet m w, ‖c l‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ 2 * ((4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ j, a j ^ 2) := by
          have hm2 : (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcA hB) hm2
  -- the constant
  have hA : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hmain : ∑ θ, (∑ j, truncMean m h w θ j * a j) ^ 2 ≤
      h ^ 2 / (m : ℝ) ^ 3 * ((m : ℝ) * (m : ℝ) ^ 2 *
        ((4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ j, a j ^ 2)) :=
    hsumT.trans (mul_le_mul_of_nonneg_left hall (by positivity))
  have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith
  have h4 : 256 / w ^ 2 + 4 ≤ 300 / w ^ 2 := by
    rw [show (300 : ℝ) / w ^ 2 = 256 / w ^ 2 + 44 / w ^ 2 by ring]
    have : (4 : ℝ) ≤ 44 / w ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hBle : 4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2 ≤ 300 * (m : ℝ) ^ 3 / w ^ 2 := by
    calc 4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2 = (m : ℝ) ^ 3 * (256 / w ^ 2 + 4) := by ring
      _ ≤ (m : ℝ) ^ 3 * (300 / w ^ 2) := mul_le_mul_of_nonneg_left h4 hn.le
      _ = 300 * (m : ℝ) ^ 3 / w ^ 2 := by ring
  have hcard : ((Fintype.card (Label m) : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) ^ 2 * (m : ℝ) ^ 3 := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, div_le_iff₀ (by positivity)]
  calc ∑ θ, (∑ j, truncMean m h w θ j * a j) ^ 2
      ≤ h ^ 2 / (m : ℝ) ^ 3 * ((m : ℝ) * (m : ℝ) ^ 2 *
        ((4 * (m : ℝ) ^ 3 + 256 * (m : ℝ) ^ 3 / w ^ 2) * ∑ j, a j ^ 2)) := hmain
    _ ≤ h ^ 2 / (m : ℝ) ^ 3 * ((m : ℝ) * (m : ℝ) ^ 2 *
        ((300 * (m : ℝ) ^ 3 / w ^ 2) * ∑ j, a j ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hBle hA
    _ = (300 * (h ^ 2 / (m : ℝ) ^ 3) / w ^ 2 * ∑ j, a j ^ 2) *
          ((m : ℝ) * (m : ℝ) ^ 2 * (m : ℝ) ^ 3) := by ring

end GwExponent.Streaming
