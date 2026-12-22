-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Streaming.Defs

/-!
# A large-sieve inequality for separated real frequencies

For points `y_l ∈ [-1/4, 1/4]` pairwise separated by `δ`:
`∑_{k<n} |∑_l c_l e^{2πi k y_l}|² ≤ (4n + 16/δ) ∑_l |c_l|²`.

Proof. Write `e(x) = exp(2πi x)`, `S(m) = ∑_l c_l e(m y_l)` for real `m`, and
`Γ(u) = |∑_{j<2n} e(j u)|²`.

1. Diagonal extraction: `n ∑_{k<n} |S(k)|² ≤ ∑_{j,j'<2n} |S(j - j')|²`, since the pairs
   `(k + j', j')` with `k, j' < n` are distinct pairs in `[0, 2n)²`.
2. Expanding the right side gives `∑_{l,l'} c_l c̄_{l'} Γ(y_l - y_{l'})`. Using
   `|c_l c̄_{l'}| ≤ (|c_l|² + |c_{l'}|²)/2` and `Γ(-u) = Γ(u)`, it is at most
   `∑_l |c_l|² R_l` with `R_l = ∑_{l'} Γ(y_l - y_{l'})`.
3. `Γ(0) = 4n²`, and `Γ(u) ≤ 1/(4u²)` for `0 < |u| ≤ 1/2` (geometric sum bound). Split the
   other points by the side of `y_l`. On each side the map `l' ↦ ⌊|y_l - y_{l'}|/δ⌋` is injective
   by separation, so the side sum is at most `∑_{k≥1} min(4n², 1/(4δ²k²)) ≤ 3n/δ`
   (`tail_sum_le`: the first `⌊b/a⌋` terms are `≤ a²`, the rest telescope).
4. Hence `R_l ≤ 4n² + 6n/δ`, so `n ∑_{k<n} |S(k)|² ≤ (4n² + 6n/δ) ∑_l |c_l|²`, which gives the claim.
-/

open Finset

namespace GwExponent.Streaming

namespace LargeSieveAux

/-- `e(x) = exp(2πi x)` for real `x`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_nat_mul (j : ℕ) (x : ℝ) : ee ((j : ℝ) * x) = ee x ^ j := by
  unfold ee; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma ee_conj (x : ℝ) : starRingEnd ℂ (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma ee_neg (x : ℝ) : ee (-x) = starRingEnd ℂ (ee x) := (ee_conj x).symm

lemma norm_geom_sum_le (M : ℕ) (u : ℝ) : ‖∑ j ∈ range M, ee ((j : ℝ) * u)‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

/-- Geometric-sum bound: `|∑_{j<M} e(j u)|² ≤ 1/(4u²)` for `0 < u ≤ 1/2`. -/
lemma norm_geom_sum_sq_le (M : ℕ) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    ‖∑ j ∈ range M, ee ((j : ℝ) * u)‖ ^ 2 ≤ 1 / (4 * u ^ 2) := by
  set z : ℂ := ee u with hz
  have hsum : ∑ j ∈ range M, ee ((j : ℝ) * u) = ∑ j ∈ range M, z ^ j :=
    sum_congr rfl fun j _ => ee_nat_mul j u
  have hzw : z = Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) := by
    rw [hz]; unfold ee; congr 1; push_cast; ring
  have hw : 4 * u ≤ ‖z - 1‖ := by
    rw [hzw, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    have hs : 2 * u ≤ Real.sin (Real.pi * u) := by
      have h := Real.mul_le_sin (x := Real.pi * u) (by positivity)
        (by nlinarith [Real.pi_pos])
      have e : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
      linarith
    have hpos : 0 < Real.sin (Real.pi * u) := by linarith
    have : (2 * Real.pi * u) / 2 = Real.pi * u := by ring
    rw [this, abs_of_nonneg (by linarith)]
    linarith
  have hgeom : (∑ j ∈ range M, z ^ j) * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have hnorm : ‖z ^ M - 1‖ ≤ 2 := by
    have h1 : ‖z ^ M‖ = 1 := by rw [norm_pow, hz, norm_ee, one_pow]
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, norm_one]; norm_num
  have hS : ‖∑ j ∈ range M, z ^ j‖ * (4 * u) ≤ 2 := by
    have : ‖∑ j ∈ range M, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnorm
    have hn : 0 ≤ ‖∑ j ∈ range M, z ^ j‖ := norm_nonneg _
    nlinarith
  rw [hsum, le_div_iff₀ (by positivity)]
  have hn : 0 ≤ ‖∑ j ∈ range M, z ^ j‖ := norm_nonneg _
  nlinarith [mul_le_mul hS hS (by positivity) (by norm_num)]


/-- Telescoping bound `1/x² ≤ 2/x - 2/(x+1)` for `x ≥ 1`. -/
lemma inv_sq_le_telescope {x : ℝ} (hx : 1 ≤ x) : 1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have e : 2 / x - 2 / (x + 1) = 2 / (x * (x + 1)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Partial sums of `1/(m+k+1)²` are at most `2/(m+1)`. -/
lemma sum_inv_sq_shift_le (m M : ℕ) :
    ∑ k ∈ range M, 1 / ((m : ℝ) + k + 1) ^ 2 ≤ 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hx : (1 : ℝ) ≤ (m : ℝ) + M + 1 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
    have key := inv_sq_le_telescope hx
    push_cast
    have e : (m : ℝ) + ((M : ℝ) + 1) + 1 = (m : ℝ) + M + 1 + 1 := by ring
    rw [e]
    have e2 : (m : ℝ) + (M : ℝ) + 1 = (m : ℝ) + M + 1 := rfl
    linarith

/-- Tail estimate: `∑_{k<M} min(a², (b/(k+1))²) ≤ 3ab` for `a, b > 0`. -/
lemma tail_sum_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    ∑ k ∈ range M, min (a ^ 2) ((b / ((k : ℝ) + 1)) ^ 2) ≤ 3 * a * b := by
  set m : ℕ := ⌊b / a⌋₊ with hm
  have hσ0 : 0 ≤ b / a := by positivity
  have hmle : (m : ℝ) ≤ b / a := Nat.floor_le hσ0
  have hlt : b / a < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmle' : (m : ℝ) * a ≤ b := by rwa [le_div_iff₀ ha] at hmle
  have hlt' : b < ((m : ℝ) + 1) * a := by rwa [div_lt_iff₀ ha] at hlt
  -- the sum over `range M` is bounded by the sum over the longer range `range (m + M)`
  have hsub : ∑ k ∈ range M, min (a ^ 2) ((b / ((k : ℝ) + 1)) ^ 2) ≤
      ∑ k ∈ range (m + M), min (a ^ 2) ((b / ((k : ℝ) + 1)) ^ 2) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left M m))
      (fun k _ _ => le_min (by positivity) (by positivity))
  rw [sum_range_add] at hsub
  -- head: at most `m` terms, each at most `a²`
  have hhead : ∑ k ∈ range m, min (a ^ 2) ((b / ((k : ℝ) + 1)) ^ 2) ≤ (m : ℝ) * a ^ 2 := by
    calc ∑ k ∈ range m, min (a ^ 2) ((b / ((k : ℝ) + 1)) ^ 2)
        ≤ ∑ k ∈ range m, a ^ 2 := sum_le_sum fun k _ => min_le_left _ _
      _ = (m : ℝ) * a ^ 2 := by simp
  -- tail: shifted telescoping sum
  have htail : ∑ k ∈ range M, min (a ^ 2) ((b / (((m + k : ℕ) : ℝ) + 1)) ^ 2) ≤
      2 * b ^ 2 / ((m : ℝ) + 1) := by
    have h1 : ∑ k ∈ range M, min (a ^ 2) ((b / (((m + k : ℕ) : ℝ) + 1)) ^ 2) ≤
        ∑ k ∈ range M, b ^ 2 / ((m : ℝ) + k + 1) ^ 2 := by
      refine sum_le_sum fun k _ => ?_
      have : ((m + k : ℕ) : ℝ) + 1 = (m : ℝ) + k + 1 := by push_cast; ring
      rw [this, div_pow]
      exact min_le_right _ _
    have h2 := sum_inv_sq_shift_le m M
    have h3 : ∑ k ∈ range M, b ^ 2 / ((m : ℝ) + k + 1) ^ 2 =
        b ^ 2 * ∑ k ∈ range M, 1 / ((m : ℝ) + k + 1) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have hM : (0 : ℝ) ≤ 2 / ((m : ℝ) + M + 1) := by positivity
    have h4 : b ^ 2 * (2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + M + 1)) ≤ b ^ 2 * (2 / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : 2 * b ^ 2 / ((m : ℝ) + 1) = b ^ 2 * (2 / ((m : ℝ) + 1)) := by ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ b ^ 2)]
  have hbound : 2 * b ^ 2 / ((m : ℝ) + 1) ≤ 2 * a * b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmain : (m : ℝ) * a ^ 2 ≤ a * b := by nlinarith
  linarith


/-- Pointwise bound on one separated frequency: `|∑_{j<M} e(j v)|² ≤ (1/(2δ k))²` where
`k = ⌊v/δ⌋₊ ≥ 1` and `δ ≤ v ≤ 1/2`. -/
lemma norm_geom_sq_le_floor (M : ℕ) {δ v : ℝ} (hδ : 0 < δ) (hv1 : δ ≤ v) (hv2 : v ≤ 1 / 2)
    (hk : 1 ≤ ⌊v / δ⌋₊) :
    ‖∑ j ∈ range M, ee ((j : ℝ) * v)‖ ^ 2 ≤ ((1 / (2 * δ)) / (⌊v / δ⌋₊ : ℝ)) ^ 2 := by
  have hv0 : 0 < v := lt_of_lt_of_le hδ hv1
  have h1 := norm_geom_sum_sq_le M hv0 hv2
  set k := ⌊v / δ⌋₊ with hkdef
  have hkv : (k : ℝ) * δ ≤ v := by
    have := Nat.floor_le (div_nonneg hv0.le hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkδ : 0 < (k : ℝ) * δ := mul_pos (by linarith) hδ
  have e : ((1 / (2 * δ)) / (k : ℝ)) ^ 2 = 1 / (4 * ((k : ℝ) * δ) ^ 2) := by
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  refine h1.trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Separated frequencies in `(0, 1/2]` contribute at most `3n/δ` to `∑ |∑_{j<2n} e(j v)|²`.
Proof: `k = ⌊v/δ⌋₊` is injective on a `δ`-separated set, and the tail estimate applies. -/
lemma side_sum_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : ι → ℝ) (hv1 : ∀ i ∈ S, δ ≤ v i) (hv2 : ∀ i ∈ S, v i ≤ 1 / 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ |v i - v j|) :
    ∑ i ∈ S, ‖∑ j ∈ range (2 * n), ee ((j : ℝ) * v i)‖ ^ 2 ≤
      3 * ((2 * n : ℕ) : ℝ) * (1 / (2 * δ)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have ha : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hb : (0 : ℝ) < 1 / (2 * δ) := by positivity
  have hnonneg : ∀ i ∈ S, 0 ≤ v i := fun i hi => le_trans hδ.le (hv1 i hi)
  have hk1 : ∀ i ∈ S, 1 ≤ ⌊v i / δ⌋₊ := by
    intro i hi
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]
    exact hv1 i hi
  set M : ℕ := ⌊1 / (2 * δ)⌋₊ with hM
  have hkM : ∀ i ∈ S, ⌊v i / δ⌋₊ ≤ M := by
    intro i hi
    apply Nat.le_floor
    calc ((⌊v i / δ⌋₊ : ℕ) : ℝ) ≤ v i / δ := Nat.floor_le (div_nonneg (hnonneg i hi) hδ.le)
      _ ≤ (1 / 2) / δ := div_le_div_of_nonneg_right (hv2 i hi) hδ.le
      _ = 1 / (2 * δ) := div_div _ _ _
  -- the map `i ↦ ⌊v i/δ⌋₊ - 1` is injective on `S`
  set J : ι → ℕ := fun i => ⌊v i / δ⌋₊ - 1 with hJ
  have hinj : ∀ i ∈ S, ∀ l ∈ S, J i = J l → i = l := by
    intro i hi l hl hil
    have hk : ⌊v i / δ⌋₊ = ⌊v l / δ⌋₊ := by
      have := hk1 i hi
      have := hk1 l hl
      simp only [hJ] at hil
      omega
    by_contra hne
    have hlt : |v i - v l| < δ := by
      have a1 := Nat.floor_le (div_nonneg (hnonneg i hi) hδ.le)
      have a2 := Nat.lt_floor_add_one (v i / δ)
      have b1 := Nat.floor_le (div_nonneg (hnonneg l hl) hδ.le)
      have b2 := Nat.lt_floor_add_one (v l / δ)
      rw [hk] at a1 a2
      rw [le_div_iff₀ hδ] at b1
      rw [div_lt_iff₀ hδ] at a2
      have b1' : (⌊v l / δ⌋₊ : ℝ) * δ ≤ v l := b1
      have a2' : v i < ((⌊v l / δ⌋₊ : ℝ) + 1) * δ := a2
      have a1' : (⌊v l / δ⌋₊ : ℝ) * δ ≤ v i := by
        rw [le_div_iff₀ hδ] at a1
        exact a1
      have b2' : v l < ((⌊v l / δ⌋₊ : ℝ) + 1) * δ := by
        rw [div_lt_iff₀ hδ] at b2
        linarith
      rw [abs_lt]
      constructor <;> nlinarith
    exact absurd (hsep i hi l hl hne) (not_le.2 hlt)
  -- pointwise bound by the truncated `min`
  have hpoint : ∀ i ∈ S, ‖∑ j ∈ range (2 * n), ee ((j : ℝ) * v i)‖ ^ 2 ≤
      min (((2 * n : ℕ) : ℝ) ^ 2) ((1 / (2 * δ) / (((J i : ℕ) : ℝ) + 1)) ^ 2) := by
    intro i hi
    apply le_min
    · have h := norm_geom_sum_le (2 * n) (v i)
      have h0 := norm_nonneg (∑ j ∈ range (2 * n), ee ((j : ℝ) * v i))
      exact pow_le_pow_left₀ h0 h 2
    · have hc : ((J i : ℕ) : ℝ) + 1 = (⌊v i / δ⌋₊ : ℝ) := by
        have := Nat.sub_add_cancel (hk1 i hi)
        simp only [hJ]
        exact_mod_cast this
      rw [hc]
      exact norm_geom_sq_le_floor (2 * n) hδ (hv1 i hi) (hv2 i hi) (hk1 i hi)
  have hJM : ∀ i ∈ S, J i ∈ range M := by
    intro i hi
    rw [mem_range]
    have := hkM i hi
    have := hk1 i hi
    simp only [hJ]
    omega
  calc ∑ i ∈ S, ‖∑ j ∈ range (2 * n), ee ((j : ℝ) * v i)‖ ^ 2
      ≤ ∑ i ∈ S, min (((2 * n : ℕ) : ℝ) ^ 2) ((1 / (2 * δ) / (((J i : ℕ) : ℝ) + 1)) ^ 2) :=
        sum_le_sum hpoint
    _ = ∑ j ∈ S.image J, min (((2 * n : ℕ) : ℝ) ^ 2) ((1 / (2 * δ) / ((j : ℝ) + 1)) ^ 2) := by
        rw [sum_image]
        intro x hx y hy hxy
        exact hinj x hx y hy hxy
    _ ≤ ∑ j ∈ range M, min (((2 * n : ℕ) : ℝ) ^ 2) ((1 / (2 * δ) / ((j : ℝ) + 1)) ^ 2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [mem_image] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          exact hJM i hi
        · intro j _ _
          exact le_min (by positivity) (by positivity)
    _ ≤ 3 * ((2 * n : ℕ) : ℝ) * (1 / (2 * δ)) := tail_sum_le _ _ ha hb M


/-- The squared norm of the length-`2n` exponential sum at frequency `u`. -/
noncomputable def Gsum (n : ℕ) (u : ℝ) : ℝ := ‖∑ j ∈ range (2 * n), ee ((j : ℝ) * u)‖ ^ 2

lemma Gsum_nonneg (n : ℕ) (u : ℝ) : 0 ≤ Gsum n u := sq_nonneg _

lemma Gsum_neg (n : ℕ) (u : ℝ) : Gsum n (-u) = Gsum n u := by
  unfold Gsum
  have h : ∀ j : ℕ, ee ((j : ℝ) * -u) = starRingEnd ℂ (ee ((j : ℝ) * u)) := by
    intro j
    rw [ee_conj]
    congr 1
    ring
  simp only [h]
  rw [← map_sum, Complex.norm_conj]

lemma Gsum_zero (n : ℕ) : Gsum n 0 = ((2 * n : ℕ) : ℝ) ^ 2 := by
  unfold Gsum
  have h : ∀ j : ℕ, ee ((j : ℝ) * 0) = 1 := by
    intro j
    simp [ee]
  simp only [h, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [Complex.norm_natCast]

/-- Schur-type bound for a symmetric nonnegative kernel: `∑ a_l a_l' g = ∑ a_l² ∑ g`. -/
lemma amgm_sym {L : ℕ} (a : Fin L → ℝ) (g : Fin L → Fin L → ℝ) (hg : ∀ l l', g l l' = g l' l)
    (hg0 : ∀ l l', 0 ≤ g l l') :
    ∑ l, ∑ l', a l * a l' * g l l' ≤ ∑ l, a l ^ 2 * ∑ l', g l l' := by
  have h1 : ∑ l, ∑ l', a l * a l' * g l l' ≤
      ∑ l, ∑ l', (a l ^ 2 * g l l' + a l' ^ 2 * g l l') / 2 :=
    sum_le_sum fun l _ => sum_le_sum fun l' _ => by
      have h := mul_le_mul_of_nonneg_right
        (show a l * a l' ≤ (a l ^ 2 + a l' ^ 2) / 2 by nlinarith [sq_nonneg (a l - a l')])
        (hg0 l l')
      linarith
  have h2 : ∑ l, ∑ l', a l' ^ 2 * g l l' = ∑ l, ∑ l', a l ^ 2 * g l l' := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
    rw [hg]
  have h3 : ∑ l, ∑ l', (a l ^ 2 * g l l' + a l' ^ 2 * g l l') / 2 =
      ∑ l, ∑ l', a l ^ 2 * g l l' := by
    have e : ∑ l, ∑ l', (a l ^ 2 * g l l' + a l' ^ 2 * g l l') / 2 =
        (∑ l, ∑ l', a l ^ 2 * g l l' + ∑ l, ∑ l', a l' ^ 2 * g l l') / 2 := by
      rw [← sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_add_distrib, Finset.sum_div]
    rw [e, h2]
    ring
  have h4 : ∑ l, a l ^ 2 * ∑ l', g l l' = ∑ l, ∑ l', a l ^ 2 * g l l' :=
    sum_congr rfl fun l _ => mul_sum _ _ _
  rw [h4]
  linarith

/-- Row sums of the kernel `G` over a `δ`-separated set in `[-1/4, 1/4]`. -/
lemma row_sum_le {L : ℕ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (y : Fin L → ℝ)
    (hy : ∀ l, |y l| ≤ 1 / 4) (hsep : ∀ l l', l ≠ l' → δ ≤ |y l - y l'|) (l : Fin L) :
    ∑ l', Gsum n (y l - y l') ≤ 4 * (n : ℝ) ^ 2 + 6 * n / δ := by
  have hbd : ∀ l', |y l'| ≤ 1 / 4 := hy
  have hconst : 3 * ((2 * n : ℕ) : ℝ) * (1 / (2 * δ)) = 3 * n / δ := by
    push_cast
    field_simp
  set P : Fin L → Prop := fun l' => y l' < y l with hP
  set S1 := (univ.erase l).filter P with hS1
  set S2 := (univ.erase l).filter (fun l' => ¬ P l') with hS2
  have hsplit : ∑ l', Gsum n (y l - y l') =
      Gsum n (y l - y l) + (∑ i ∈ S1, Gsum n (y l - y i) + ∑ i ∈ S2, Gsum n (y l - y i)) := by
    rw [← sum_erase_add _ _ (mem_univ l), add_comm (Gsum n (y l - y l))]
    rw [← sum_filter_add_sum_filter_not (univ.erase l) P]
  -- bound on the points below `y l`
  have hb1 : ∑ i ∈ S1, Gsum n (y l - y i) ≤ 3 * n / δ := by
    rw [← hconst]
    refine side_sum_le n hδ S1 (fun i => y l - y i) ?_ ?_ ?_
    · intro i hi
      rw [hS1, mem_filter, mem_erase] at hi
      have hlt : 0 < y l - y i := by
        have := hi.2; simp only [hP] at this; linarith
      have h := hsep l i (Ne.symm hi.1.1)
      rw [abs_of_pos hlt] at h
      exact h
    · intro i hi
      rw [hS1, mem_filter, mem_erase] at hi
      have := abs_le.1 (hbd i)
      have := abs_le.1 (hbd l)
      simp only [hP] at hi
      linarith [hi.2, this.1, this.2]
    · intro i hi j hj hij
      rw [hS1, mem_filter, mem_erase] at hi hj
      have h := hsep j i (Ne.symm hij)
      have e : (y l - y i) - (y l - y j) = y j - y i := by ring
      rw [e]
      exact h
  -- bound on the points above `y l`
  have hb2 : ∑ i ∈ S2, Gsum n (y l - y i) ≤ 3 * n / δ := by
    have hsym : ∑ i ∈ S2, Gsum n (y l - y i) = ∑ i ∈ S2, Gsum n (y i - y l) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← Gsum_neg]
      congr 1
      ring
    rw [hsym, ← hconst]
    refine side_sum_le n hδ S2 (fun i => y i - y l) ?_ ?_ ?_
    · intro i hi
      rw [hS2, mem_filter, mem_erase] at hi
      have hge : y l ≤ y i := by
        have := hi.2; simp only [hP, not_lt] at this; exact this
      have h := hsep l i (Ne.symm hi.1.1)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h
      exact h
    · intro i hi
      rw [hS2, mem_filter, mem_erase] at hi
      have := abs_le.1 (hbd i)
      have := abs_le.1 (hbd l)
      linarith [this.1, this.2]
    · intro i hi j hj hij
      rw [hS2, mem_filter, mem_erase] at hi hj
      have h := hsep i j hij
      have e : (y i - y l) - (y j - y l) = y i - y j := by ring
      rw [e]
      exact h
  have hself : Gsum n (y l - y l) = 4 * (n : ℝ) ^ 2 := by
    rw [sub_self, Gsum_zero]
    push_cast
    ring
  rw [hsplit, hself]
  have e6 : 6 * (n : ℝ) / δ = 3 * n / δ + 3 * n / δ := by ring
  linarith


/-- The complex square `‖Z‖²` written as a bilinear sum over pairs of coefficients. -/
lemma sq_norm_expand {L : ℕ} (c : Fin L → ℂ) (y : Fin L → ℝ) (x : ℝ) :
    ((‖∑ l, c l * ee (x * y l)‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ l', (c l * ee (x * y l)) * (starRingEnd ℂ (c l') * ee (-(x * y l'))) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun l' _ => ?_
  rw [map_mul, ee_conj]

/-- The geometric pair sum `∑_{j,j'<2n} e(j u) e(-j' u)` equals `Gsum n u`. -/
lemma geom_pair_sum (n : ℕ) (u : ℝ) :
    ∑ p ∈ range (2 * n) ×ˢ range (2 * n), ee ((p.1 : ℝ) * u) * ee (-((p.2 : ℝ) * u)) =
      (Gsum n u : ℂ) := by
  rw [sum_product]
  have h1 : ∑ x ∈ range (2 * n), ∑ y ∈ range (2 * n), ee ((x : ℝ) * u) * ee (-((y : ℝ) * u)) =
      (∑ x ∈ range (2 * n), ee ((x : ℝ) * u)) * (∑ y ∈ range (2 * n), ee (-((y : ℝ) * u))) :=
    (sum_mul_sum _ _ _ _).symm
  rw [h1]
  have h2 : ∑ y ∈ range (2 * n), ee (-((y : ℝ) * u)) =
      starRingEnd ℂ (∑ y ∈ range (2 * n), ee ((y : ℝ) * u)) := by
    rw [map_sum]
    exact sum_congr rfl fun y _ => (ee_conj _).symm
  rw [h2, Complex.mul_conj]
  unfold Gsum
  rw [Complex.normSq_eq_norm_sq]

/-- Expansion of the pair sum of squared norms into coefficient bilinear form. -/
lemma pair_sum_complex {L : ℕ} (n : ℕ) (c : Fin L → ℂ) (y : Fin L → ℝ) :
    ((∑ p ∈ range (2 * n) ×ˢ range (2 * n), ‖∑ l, c l * ee (((p.1 : ℝ) - p.2) * y l)‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ l', c l * starRingEnd ℂ (c l') * (Gsum n (y l - y l') : ℂ) := by
  rw [Complex.ofReal_sum]
  have step1 : ∀ p ∈ range (2 * n) ×ˢ range (2 * n),
      (((‖∑ l, c l * ee (((p.1 : ℝ) - p.2) * y l)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ l, ∑ l', (c l * ee (((p.1 : ℝ) - p.2) * y l)) *
          (starRingEnd ℂ (c l') * ee (-(((p.1 : ℝ) - p.2) * y l'))) :=
    fun p _ => sq_norm_expand c y _
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l' _ => ?_
  have key : ∀ p : ℕ × ℕ,
      c l * ee (((p.1 : ℝ) - p.2) * y l) * (starRingEnd ℂ (c l') * ee (-(((p.1 : ℝ) - p.2) * y l'))) =
        c l * starRingEnd ℂ (c l') *
          (ee ((p.1 : ℝ) * (y l - y l')) * ee (-((p.2 : ℝ) * (y l - y l')))) := by
    intro p
    have hab : ee (((p.1 : ℝ) - p.2) * y l) * ee (-(((p.1 : ℝ) - p.2) * y l')) =
        ee ((p.1 : ℝ) * (y l - y l')) * ee (-((p.2 : ℝ) * (y l - y l'))) := by
      rw [← ee_add, ← ee_add]
      congr 1
      ring
    calc _ = c l * starRingEnd ℂ (c l') *
          (ee (((p.1 : ℝ) - p.2) * y l) * ee (-(((p.1 : ℝ) - p.2) * y l'))) := by ring
      _ = _ := by rw [hab]
  rw [sum_congr rfl (fun p _ => key p), ← mul_sum, geom_pair_sum]


/-- Real form of the pair bound: the pair sum of squared norms is at most the weighted kernel sum. -/
lemma pair_real_bound {L : ℕ} (n : ℕ) (c : Fin L → ℂ) (y : Fin L → ℝ) :
    ∑ p ∈ range (2 * n) ×ˢ range (2 * n), ‖∑ l, c l * ee (((p.1 : ℝ) - p.2) * y l)‖ ^ 2 ≤
      ∑ l, ∑ l', ‖c l‖ * ‖c l'‖ * Gsum n (y l - y l') := by
  have hre : ∑ p ∈ range (2 * n) ×ˢ range (2 * n), ‖∑ l, c l * ee (((p.1 : ℝ) - p.2) * y l)‖ ^ 2 =
      ∑ l, ∑ l', (c l * starRingEnd ℂ (c l') * (Gsum n (y l - y l') : ℂ)).re := by
    have := congrArg Complex.re (pair_sum_complex n c y)
    simpa only [Complex.ofReal_re, Complex.re_sum] using this
  rw [hre]
  refine sum_le_sum fun l _ => sum_le_sum fun l' _ => ?_
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Gsum_nonneg n _)]

/-- Diagonal extraction: `n ∑_{k<n} F(k) ≤ ∑_{j,j'<2n} F(j - j')` for `F ≥ 0`. -/
lemma diag_le (n : ℕ) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (n : ℝ) * ∑ k ∈ range n, F k ≤ ∑ p ∈ range (2 * n) ×ˢ range (2 * n), F ((p.1 : ℝ) - p.2) := by
  have h1 : (n : ℝ) * ∑ k ∈ range n, F k = ∑ p ∈ range n ×ˢ range n, F (p.1 : ℝ) := by
    simp only [sum_product, mul_sum, sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ p ∈ range n ×ˢ range n, F (p.1 : ℝ) =
      ∑ q ∈ (range n ×ˢ range n).image (fun p : ℕ × ℕ => (p.1 + p.2, p.2)),
        F (((q.1 : ℕ) : ℝ) - (q.2 : ℝ)) := by
    rw [sum_image]
    · refine sum_congr rfl fun p _ => ?_
      congr 1
      push_cast
      ring
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  rw [h1, h2]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [mem_product, mem_range] at hp ⊢
    omega
  · intro q _ _
    exact hF _

end LargeSieveAux

open LargeSieveAux

/-- **Large sieve for separated frequencies.** -/
theorem large_sieve {L : ℕ} (y : Fin L → ℝ) {δ : ℝ} (hδ : 0 < δ) (hy : ∀ l, |y l| ≤ 1 / 4)
    (hsep : ∀ l l', l ≠ l' → δ ≤ |y l - y l'|) (n : ℕ) (c : Fin L → ℂ) :
    ∑ k : Fin n, ‖∑ l, c l * Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℝ) * y l : ℝ))‖ ^ 2 ≤
      (4 * n + 16 / δ) * ∑ l, ‖c l‖ ^ 2 := by
  have hL : ∑ k : Fin n, ‖∑ l, c l * ee (((k : ℕ) : ℝ) * y l)‖ ^ 2 =
      ∑ k ∈ range n, ‖∑ l, c l * ee ((k : ℝ) * y l)‖ ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ‖∑ l, c l * ee ((k : ℝ) * y l)‖ ^ 2) n
  show ∑ k : Fin n, ‖∑ l, c l * ee (((k : ℕ) : ℝ) * y l)‖ ^ 2 ≤ _
  rw [hL]
  have hA1 : (n : ℝ) * ∑ k ∈ range n, ‖∑ l, c l * ee ((k : ℝ) * y l)‖ ^ 2 ≤
      ∑ p ∈ range (2 * n) ×ˢ range (2 * n), ‖∑ l, c l * ee (((p.1 : ℝ) - p.2) * y l)‖ ^ 2 :=
    diag_le n (fun x => ‖∑ l, c l * ee (x * y l)‖ ^ 2) (fun x => sq_nonneg _)
  have hA2 := pair_real_bound n c y
  have hsymm : ∀ l l', Gsum n (y l - y l') = Gsum n (y l' - y l) := fun l l' => by
    rw [← Gsum_neg]
    congr 1
    ring
  have hA3 : ∑ l, ∑ l', ‖c l‖ * ‖c l'‖ * Gsum n (y l - y l') ≤
      ∑ l, ‖c l‖ ^ 2 * ∑ l', Gsum n (y l - y l') :=
    amgm_sym (fun l => ‖c l‖) (fun l l' => Gsum n (y l - y l')) (fun l l' => hsymm l l')
      (fun l l' => Gsum_nonneg n _)
  have hA4 : ∑ l, ‖c l‖ ^ 2 * ∑ l', Gsum n (y l - y l') ≤
      ∑ l, ‖c l‖ ^ 2 * (4 * (n : ℝ) ^ 2 + 6 * n / δ) :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (row_sum_le n hδ y hy hsep l) (sq_nonneg _)
  have hCsum : ∑ l, ‖c l‖ ^ 2 * (4 * (n : ℝ) ^ 2 + 6 * n / δ) =
      (4 * (n : ℝ) ^ 2 + 6 * n / δ) * ∑ l, ‖c l‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have hkey : (n : ℝ) * ∑ k ∈ range n, ‖∑ l, c l * ee ((k : ℝ) * y l)‖ ^ 2 ≤
      (4 * (n : ℝ) ^ 2 + 6 * n / δ) * ∑ l, ‖c l‖ ^ 2 := by
    rw [← hCsum]
    exact hA1.trans (hA2.trans (hA3.trans hA4))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, sum_range_zero, mul_zero, zero_add]
    positivity
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hC : 0 ≤ ∑ l, ‖c l‖ ^ 2 := sum_nonneg fun l _ => sq_nonneg _
    have hq : 0 ≤ (n : ℝ) / δ * ∑ l, ‖c l‖ ^ 2 :=
      mul_nonneg (div_nonneg hnpos.le hδ.le) hC
    apply le_of_mul_le_mul_left _ hnpos
    have e1 : (n : ℝ) * ((4 * n + 16 / δ) * ∑ l, ‖c l‖ ^ 2) =
        (4 * (n : ℝ) ^ 2 + 16 * n / δ) * ∑ l, ‖c l‖ ^ 2 := by ring
    have e2 : 16 * (n : ℝ) / δ * ∑ l, ‖c l‖ ^ 2 = 16 * ((n : ℝ) / δ * ∑ l, ‖c l‖ ^ 2) := by
      ring
    have e3 : 6 * (n : ℝ) / δ * ∑ l, ‖c l‖ ^ 2 = 6 * ((n : ℝ) / δ * ∑ l, ‖c l‖ ^ 2) := by
      ring
    rw [e1]
    nlinarith [hkey, hq, e2, e3]

end GwExponent.Streaming
