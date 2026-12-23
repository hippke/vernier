-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlCircChirp
import GwExponent.Algebra.YlAsympAux

/-!
# Fixed layouts in `ℤ^d` need wire length `n^{1+1/d-o(1)}` (package `YlCircAsymp`)

Source: LOCALITY.md sect. 1 (circuit statement); the paper's instance `d = 3`: `n^{4/3-o(1)}` (with `n = D^{6+o(1)}`
for depth `D` this is `D^{8-o(1)}`).

Statements. Fix `0 < Δ ≤ 1`, `a > 0` (`h = hPow a m`), `b ≥ 0`, `ε > 0`.
* `yl_circ_asymp` (`d ≥ 1`): there is `N0` such that for `m ≥ N0` every layout in `ℤ^d` with at most `(log n)^b`
  input terminals per site and gap `≥ Δ` has `n^{1 + 1/d - ε} ≤ wireLen`.
* `yl_circ_asymp3`: the case `d = 3`: `n^{4/3 - ε} ≤ wireLen`.

Proof plan for `yl_circ_asymp` (`L = log n`, `h = L^a`).
1. `D := max 1 ⌊L^b⌋₊` (terminal count `≤ D`, `1 ≤ D ≤ 2 L^b` for `L ≥ 1`).
2. Eventually (`yl_polylog_le`, `yl_hPow_pow`): `1600 · 2 L^b · L^{4a} ≤ Δ² n` and `2 L^{6a} ≤ rereadC Δ · n`, so
   `yl_circ_chirp_rpow` applies: `wireLen ≥ (rereadC Δ/4) X^{1/d} n/h⁶`, `X = Δ² n/(1600 D h⁴)`.
3. `X^{1/d} = n^{1/d} · (Δ²/(1600 D h⁴))^{1/d}` (`Real.mul_rpow`, `Real.div_rpow`) and
   `(Δ²/(1600 D h⁴))^{1/d} ≥ Δ²/(1600 D h⁴)` (base `≤ 1`, exponent `1/d ∈ (0,1]`: `Real.rpow_le_rpow_of_exponent_ge`
   / `Real.self_le_rpow_of_le_one`). So `wireLen ≥ K⁻¹ n^{1+1/d}/(L^{b + 10a})` with `K = 12800/(rereadC Δ · Δ²)`;
   eventually `K L^{b+10a} ≤ n^ε` (`yl_polylog_le`), giving `n^{1+1/d-ε} ≤ wireLen` (`Real.rpow_add`,
   `Real.rpow_sub`, `Real.rpow_natCast`, `div_le_iff₀`).
`yl_circ_asymp3`: `yl_circ_asymp` with `d = 3` and `1 + 1/3 = 4/3` (`norm_num`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem yl_circ_asymp {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ C : YlLayout (CIdx m) d,
      (∀ p, ((univ.filter (fun j => C.ipos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
      Δ ≤ mixExpect (chirpMean m (hPow a m)) C.acc - expect nullLaw C.acc →
        ((m : ℝ) ^ 3) ^ (1 + 1 / (d : ℝ) - ε) ≤ C.wireLen := by
  have hRpos : 0 < rereadC Δ := by
    unfold rereadC
    have : 0 < min (Δ ^ 2 / 128) (1 / 2) := lt_min (by positivity) (by norm_num)
    positivity
  obtain ⟨N1, hN1⟩ := yl_polylog_le (A := b + 4 * a) (ε := 1) (K := 3200 / Δ ^ 2) (by linarith)
    one_pos (by positivity)
  obtain ⟨N2, hN2⟩ := yl_polylog_le (A := 6 * a) (ε := 1) (K := 2 / rereadC Δ) (by linarith)
    one_pos (by positivity)
  obtain ⟨N3, hN3⟩ := yl_polylog_le (A := b + 10 * a) (ε := ε) (K := 12800 / (rereadC Δ * Δ ^ 2))
    (by linarith) hε (by positivity)
  refine ⟨max N1 (max N2 N3), fun m hm C hden hgap => ?_⟩
  obtain ⟨hL1, hP1⟩ := hN1 m (le_trans (le_max_left _ _) hm)
  obtain ⟨-, hP2⟩ := hN2 m (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
  obtain ⟨-, hP3⟩ := hN3 m (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hL1; linarith
    · exact h0
  have hn : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hh := yl_hPow_ge_one ha.le m hL1
  have hh4 := yl_hPow_pow a m 4 (by linarith)
  have hh6e := yl_hPow_pow a m 6 (by linarith)
  have hh10 := yl_hPow_pow a m 10 (by linarith)
  push_cast at hh4 hh6e hh10
  generalize hLdef : Real.log ((m : ℝ) ^ 3) = L at *
  generalize hndef : (m : ℝ) ^ 3 = n at *
  have hL0 : 0 < L := by linarith
  have hLb : 1 ≤ L ^ b := Real.one_le_rpow hL1 hb
  have hdens : C.DensityLe (max 1 ⌊L ^ b⌋₊) := by
    intro p
    exact le_trans (le_trans (Nat.le_floor (by exact_mod_cast hden p)) (le_max_right _ _)) le_rfl
  generalize hDdef : max 1 ⌊L ^ b⌋₊ = D at *
  have hD1 : 1 ≤ D := by rw [← hDdef]; exact le_max_left _ _
  have hDle : (D : ℝ) ≤ 2 * L ^ b := by
    have : (D : ℝ) ≤ max 1 (L ^ b) := by
      rw [← hDdef]; push_cast
      exact max_le_max le_rfl (Nat.floor_le (by positivity))
    rw [max_eq_right hLb] at this; linarith
  have hDge : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  generalize hhdef : hPow a m = h at *
  have hLa4 : 0 < L ^ (a * 4) := Real.rpow_pos_of_pos hL0 _
  have hX : 1600 * (D : ℝ) * h ^ 4 ≤ Δ ^ 2 * n := by
    have h1 := hP1
    rw [Real.rpow_one, Real.rpow_add hL0] at h1
    have h2 : 3200 / Δ ^ 2 * (L ^ b * L ^ (4 * a)) ≤ n := h1
    have h3 : 3200 * (L ^ b * L ^ (a * 4)) ≤ Δ ^ 2 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
      rw [mul_comm a 4]; linarith
    rw [hh4]
    have : (D : ℝ) * L ^ (a * 4) ≤ 2 * (L ^ b * L ^ (a * 4)) := by nlinarith
    nlinarith
  have hh6 : 2 * h ^ 6 ≤ rereadC Δ * n := by
    have h1 := hP2
    rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hRpos] at h1
    rw [hh6e, mul_comm a 6]; linarith
  have key := yl_circ_chirp_rpow hΔ hΔ1 m hm1 h hh (d := d) hd C D hD1 hdens
    (by rw [hndef]; exact hX) (by rw [hndef]; exact hh6) hgap
  rw [hndef] at key
  have hQ0 : 0 < Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) := by positivity
  have hQ1 : Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ h ^ 4 := one_le_pow₀ hh
    nlinarith [sq_nonneg Δ]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) / d ≤ 1 := by
    rw [div_le_one hd0]; exact_mod_cast hd
  have hQd : Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) ≤ (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d) := by
    have := Real.rpow_le_rpow_of_exponent_ge hQ0 hQ1 hd1
    rwa [Real.rpow_one] at this
  have hXe : Δ ^ 2 * n / (1600 * (D : ℝ) * h ^ 4) =
      n * (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) := by ring
  rw [hXe, Real.mul_rpow hn.le hQ0.le] at key
  set u := n ^ ((1 : ℝ) / d) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn _
  set e := n ^ ε with he
  have he0 : 0 < e := Real.rpow_pos_of_pos hn _
  set P := L ^ (b + 10 * a) with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hh10' : h ^ 10 = L ^ (a * 10) := by rw [hh10]
  have hPeq : P = L ^ b * L ^ (a * 10) := by
    rw [hPdef, mul_comm a 10, Real.rpow_add hL0]
  have hh0 : 0 < h := by linarith
  have hQn : Δ ^ 2 * n / (3200 * P) ≤ Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) * (n / h ^ 6) := by
    have : Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) * (n / h ^ 6) = Δ ^ 2 * n / (1600 * D * h ^ 10) := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hPeq, ← hh10']
    have h10 : (0 : ℝ) < h ^ 10 := by positivity
    nlinarith
  have hP3' : 12800 * P ≤ rereadC Δ * Δ ^ 2 * e := by
    have := hP3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hgoal : n ^ (1 + 1 / (d : ℝ) - ε) = n * u / e := by
    rw [Real.rpow_sub hn, Real.rpow_add hn, Real.rpow_one]
  rw [hgoal]
  refine le_trans ?_ key
  rw [div_le_iff₀ he0]
  have h1 : rereadC Δ / 4 * u * (Δ ^ 2 * n / (3200 * P)) ≤
      rereadC Δ / 4 * (u * (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d)) * (n / h ^ 6) := by
    have h3 : rereadC Δ / 4 * u * (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4) * (n / h ^ 6)) ≤
        rereadC Δ / 4 * (u * (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d)) * (n / h ^ 6) := by
      have h4 : (0 : ℝ) ≤ rereadC Δ / 4 * u * (n / h ^ 6) := by positivity
      calc _ = rereadC Δ / 4 * u * (n / h ^ 6) * (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) := by ring
        _ ≤ rereadC Δ / 4 * u * (n / h ^ 6) *
            (Δ ^ 2 / (1600 * (D : ℝ) * h ^ 4)) ^ ((1 : ℝ) / d) :=
          mul_le_mul_of_nonneg_left hQd h4
        _ = _ := by ring
    exact le_trans (mul_le_mul_of_nonneg_left hQn (by positivity)) h3
  have h2 : n * u ≤ rereadC Δ / 4 * u * (Δ ^ 2 * n / (3200 * P)) * e := by
    have : rereadC Δ / 4 * u * (Δ ^ 2 * n / (3200 * P)) * e =
        n * u * (rereadC Δ * Δ ^ 2 * e / (12800 * P)) := by field_simp; norm_num
    rw [this]
    have : 1 ≤ rereadC Δ * Δ ^ 2 * e / (12800 * P) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [mul_pos hn hu0]
  exact le_trans h2 (mul_le_mul_of_nonneg_right h1 he0.le)


theorem yl_circ_asymp3 {Δ a b ε : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ C : YlLayout (CIdx m) 3,
      (∀ p, ((univ.filter (fun j => C.ipos j = p)).card : ℝ) ≤ Real.log ((m : ℝ) ^ 3) ^ b) →
      Δ ≤ mixExpect (chirpMean m (hPow a m)) C.acc - expect nullLaw C.acc →
        ((m : ℝ) ^ 3) ^ ((4 : ℝ) / 3 - ε) ≤ C.wireLen := by
  obtain ⟨N0, hN0⟩ := yl_circ_asymp hΔ hΔ1 ha hb hε 3 (by norm_num)
  refine ⟨N0, fun m hm C hden hgap => ?_⟩
  have := hN0 m hm C hden hgap
  have e : (1 : ℝ) + 1 / ((3 : ℕ) : ℝ) = 4 / 3 := by norm_num
  rwa [e] at this

end GwExponent.Algebra
