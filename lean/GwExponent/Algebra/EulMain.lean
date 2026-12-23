-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.EulCirc
import GwExponent.Algebra.EulLevelD1
import GwExponent.Algebra.NuAsymp

/-!
# Part `Eul`: headline (package `EulMain`)

Source: CONJS.md sect. 0 item 3-4, Cor 1 (asymptotic form), via NORMN Thm 7 (`nu_lower_asymp`, Lean part Nu).

Statement. `eul_lower_asymp`: for `a > 1/2`, `B ≥ 0`, `c, ε > 0` there are `δ > 0`, `N0`: for `m ≥ N0` (`n = m³` the input
length of the chirp), every multilinear-output circuit `C` with `σ_0 > 0`, `(c, K_sp)`-spread, (L), (U) on the window
`[J_crit − 1, j_hi]`, `j_hi ≤ δ log n`, homogeneous product operands, Euler gates whose chosen `S_1(π)` has level
conditioning `≤ n^B` at depth `dSp j`, and `Stab_j ≤ n^B`, satisfies `n^{2−ε} < K_sp · s`.
So a homogeneous circuit with any reuse whose Euler gates are polynomially conditioned one level down and which is
polynomially stable has size `n^{2−o(1)}` (for fixed spread constant).

Proof plan. Copy the proof of `NuAsymp.nu_lower_asymp` (not the statement as a black box: the window bound
`24 ≤ Jcrit − 1`, needed for `2 ≤ j` in `eul_cor1_stabC`, comes from `spine_params`' conclusion `hlo`):
`spine_params (B := 2B + 4)`; take `δ' = min δ 1` and `N0' = max N0 2`; finish with `nu_circ_chirp_all`, `nuAsymp_sum_le`,
`nuAsymp_assemble` exactly as there (those helpers are private in NuAsymp: copy them).
Case `s + 1 ≤ n²`: then `N'' = K √(2^{j_hi}) (s+1) T ≤ n^B · n · n² · n^B = n^{2B+3}`, using
`√(2^{j_hi}) ≤ n` from `j_hi ≤ log n` (`2^{j/2} ≤ e^{j} ≤ n`: `Real.rpow_natCast`, `Real.exp_log`, `Real.add_one_le_exp`);
then `eul_cor1_stabC` per `j` (with `2 ≤ j` from `hlo`), `nu_ownDecomp_mono`, `nu_own_to_all` give the `AllDecomp`
hypothesis with norm `n^{2B+3} √(j!) σ_0`.
Case `s + 1 > n²`: `K_sp ≥ 1` from spread (`gap² ≤ E shift² ≤ K gap²`, `gap > 0`: the argument of StabMain's
`stab_lower_asymp`, copy it), so `n^{2−ε} < n² ≤ s ≤ K_sp s` (`Real.rpow_lt_rpow_of_exponent_lt`, `n ≥ 2`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Cauchy-Schwarz for the uniform label mean: `(eθ φ)² ≤ eθ (φ²)` (copy of the private StabMain lemma). -/
private theorem eulMain_eθ_sq_le {Θ : Type*} [Fintype Θ] (φ : Θ → ℝ) :
    (eθ φ) ^ 2 ≤ eθ (fun θ => φ θ ^ 2) := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · simp [h0]
  · have hk : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hpos
    have hS : (∑ θ, φ θ) ^ 2 ≤ (Fintype.card Θ : ℝ) * ∑ θ, φ θ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Θ)) (f := φ)
      simpa [Finset.card_univ] using this
    rw [div_pow, div_le_div_iff₀ (by positivity) hk]
    have := mul_le_mul_of_nonneg_right hS hk.le
    nlinarith [this]

/-- The level `τ_j` is positive for positive parameters. -/
private theorem eulMain_tauJ_pos {c W N h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN : 0 < N) (hh : 0 < h) (j d : ℕ) :
    0 < tauJ c W N h j d := by
  unfold tauJ
  refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
  have hf : (0 : ℝ) < Real.sqrt (j.factorial : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos j))
  have hd : (0 : ℝ) < 8 * W * N * h ^ j := by positivity
  exact div_pos (mul_pos hc hf) hd

/-- A larger norm constant `N2 ≥ N1` gives smaller levels; the shape count is at most `(j+1)^d`. -/
private theorem eulMain_sum_compare {c W N1 N2 h : ℝ} (hc : 0 < c) (hW : 0 < W) (hN1 : 0 < N1) (hN : N1 ≤ N2)
    (hh : 0 < h) (S : Finset ℕ) :
    ∑ j ∈ S, ((shapes j (dSp j)).card : ℝ) * dSp j / tauJ c W N1 h j (dSp j) ≤
      ∑ j ∈ S, ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N2 h j (dSp j) := by
  apply Finset.sum_le_sum
  intro j _
  have h1 : 0 < tauJ c W N1 h j (dSp j) := eulMain_tauJ_pos hc hW hN1 hh j (dSp j)
  have h2 : 0 < tauJ c W N2 h j (dSp j) := eulMain_tauJ_pos hc hW (lt_of_lt_of_le hN1 hN) hh j (dSp j)
  have h12 : tauJ c W N2 h j (dSp j) ≤ tauJ c W N1 h j (dSp j) := nu_tauJ_anti hc hW hN1 hN hh j (dSp j)
  have hcard : ((shapes j (dSp j)).card : ℝ) ≤ ((j : ℝ) + 1) ^ dSp j := by
    have h' : ((shapes j (dSp j)).card : ℝ) ≤ (((j + 1) ^ dSp j : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nu_card_shapes_le j (dSp j))
    push_cast at h'
    exact h'
  have hd : (0 : ℝ) ≤ dSp j := Nat.cast_nonneg _
  calc ((shapes j (dSp j)).card : ℝ) * dSp j / tauJ c W N1 h j (dSp j)
      ≤ ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N1 h j (dSp j) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hd) h1.le
    _ ≤ ((j : ℝ) + 1) ^ dSp j * dSp j / tauJ c W N2 h j (dSp j) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg (by positivity) _) hd) h2 h12

/-- Final arithmetic (copy of the private NuAsymp lemma): `m⁶ < 4·729·Cbox8·K·R·S` and `4·729·Cbox8·S' ≤ n^ε`,
`S ≤ P S'`, `n = m³`, give `n^(2-ε) < K R P`. -/
private lemma eulMain_assemble {m : ℕ} (hm : 1 ≤ m) {ε K R P Sc S' X : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hP : 0 ≤ P) (hXP : X = K * R * P)
    (hlt : (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * R * Sc)
    (hSc : Sc ≤ P * S') (hS : 4 * 729 * (Cbox8 : ℝ) * S' ≤ ((m : ℝ) ^ 3) ^ ε) :
    ((m : ℝ) ^ 3) ^ (2 - ε) < X := by
  subst hXP
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hX0 : 0 ≤ K * R * P := mul_nonneg (mul_nonneg hK hR) hP
  have hC0 : (0 : ℝ) ≤ 4 * 729 * (Cbox8 : ℝ) := by positivity
  have hmain : (m : ℝ) ^ 6 < K * R * P * ((m : ℝ) ^ 3) ^ ε := by
    calc (m : ℝ) ^ 6 < 4 * 729 * (Cbox8 : ℝ) * K * R * Sc := hlt
      _ ≤ 4 * 729 * (Cbox8 : ℝ) * K * R * (P * S') :=
          mul_le_mul_of_nonneg_left hSc (mul_nonneg (mul_nonneg hC0 hK) hR)
      _ = K * R * P * (4 * 729 * (Cbox8 : ℝ) * S') := by ring
      _ ≤ K * R * P * ((m : ℝ) ^ 3) ^ ε := mul_le_mul_of_nonneg_left hS hX0
  have hp : 0 < ((m : ℝ) ^ 3) ^ ε := Real.rpow_pos_of_pos hn0 ε
  rw [Real.rpow_sub hn0, Real.rpow_two, div_lt_iff₀ hp]
  calc ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
    _ < K * R * P * ((m : ℝ) ^ 3) ^ ε := hmain

/-- `√(2^j) ≤ n` when `j ≤ log n` and `n ≥ 1`: `2^j ≤ e^j ≤ n`. -/
private lemma eulMain_sqrt_two_pow_le {n : ℝ} {j : ℕ} (hn : 1 ≤ n) (hj : (j : ℝ) ≤ Real.log n) :
    Real.sqrt ((2 : ℝ) ^ j) ≤ n := by
  have hn0 : 0 < n := by linarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : (2 : ℝ) ^ j ≤ n := by
    calc (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := pow_le_pow_left₀ (by norm_num) he j
      _ = Real.exp (j : ℝ) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hj
      _ = n := Real.exp_log hn0
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

theorem eul_lower_asymp {a B c ε : ℝ} (ha : 1 / 2 < a) (hB : 0 ≤ B) (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (Ksp : ℝ) (jhi : ℕ),
      Jcrit m (hPow a m) - 1 ≤ jhi → (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) → 0 < Ksp →
      IsML (toPoly C) → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c Ksp →
      eθ (fun θ => ∑ j ∈ Ico 1 (Jcrit m (hPow a m) - 1),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)),
          |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 →
      ∀ (da db : ℕ → ℕ → ℕ) (s : ℕ → ℕ → Fin 3),
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, EulHom C (da j) (db j)) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ∀ t ∈ eulSet C j (da j) (db j),
        ∀ hkl : selK (da j) (db j) (s j) t + (j - selK (da j) (db j) (s j) t) = j,
          LevelDecomp C hkl (dSp j) (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t))
            (((m : ℝ) ^ 3) ^ B * tNorm (polK (selK (da j) (db j) (s j) t) (selF C (da j) (db j) (s j) t)))) →
      (∀ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, stabC C j ≤ ((m : ℝ) ^ 3) ^ B) →
      ((m : ℝ) ^ 3) ^ (2 - ε) < Ksp * C.size := by
  obtain ⟨δ, hδ, N0, hN0⟩ := spine_params (B := 2 * B + 4) ha (by linarith) hc hε
  refine ⟨min δ 1, lt_min hδ one_pos, max N0 2, fun m hm C Ksp jhi hjc hjδ hKsp hC hσ hsp hL hU da db s hH hLev
    hStab => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hn : (2 : ℝ) ≤ (m : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m)]
  have hL0 : 0 ≤ Real.log ((m : ℝ) ^ 3) := Real.log_nonneg (by linarith)
  have hjδ' : (jhi : ℝ) ≤ δ * Real.log ((m : ℝ) ^ 3) :=
    le_trans hjδ (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0)
  have hjL : (jhi : ℝ) ≤ Real.log ((m : ℝ) ^ 3) :=
    le_trans hjδ (mul_le_of_le_one_left hL0 (min_le_right _ _))
  obtain ⟨hm1, hh, hlo, hsum⟩ := hN0 m (le_trans (le_max_left _ _) hm) jhi hjc hjδ'
  have hN : 0 < ((m : ℝ) ^ 3) ^ B := Real.rpow_pos_of_pos (by linarith) B
  have hn0 : (0 : ℝ) < (m : ℝ) ^ 3 := by linarith
  have hσ0 : (0 : ℝ) < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.2 hσ
  have hgap : 0 < gap (chirpMean m (hPow a m)) (cubeFn C) :=
    lt_of_lt_of_le (mul_pos hc hσ0) hsp.1
  by_cases hs : m ^ 6 ≤ C.size
  · -- large circuit: the spread forces `Ksp ≥ 1`, so `Ksp s ≥ n² > n^(2-ε)`
    have hgsq : gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 ≤
        eθ (fun θ => shift (chirpMean m (hPow a m)) (cubeFn C) θ ^ 2) :=
      eulMain_eθ_sq_le (shift (chirpMean m (hPow a m)) (cubeFn C))
    have hK1 : 1 ≤ Ksp := by
      have h2 : 1 * gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 ≤
          Ksp * gap (chirpMean m (hPow a m)) (cubeFn C) ^ 2 := by
        linarith [hgsq, hsp.2]
      exact le_of_mul_le_mul_right h2 (pow_pos hgap 2)
    have hsR : (m : ℝ) ^ 6 ≤ (C.size : ℝ) := by exact_mod_cast hs
    have hn1 : (1 : ℝ) < (m : ℝ) ^ 3 := by linarith
    calc ((m : ℝ) ^ 3) ^ (2 - ε) < ((m : ℝ) ^ 3) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
      _ = ((m : ℝ) ^ 3) ^ 2 := Real.rpow_two _
      _ = (m : ℝ) ^ 6 := by ring
      _ ≤ (C.size : ℝ) := hsR
      _ ≤ Ksp * C.size := le_mul_of_one_le_left (Nat.cast_nonneg _) hK1
  · -- small circuit: `s + 1 ≤ n²`, so the window constant `2 N''` is at most `n^(2B+4)`
    have hs' : (C.size : ℝ) + 1 ≤ (m : ℝ) ^ 6 := by
      exact_mod_cast Nat.succ_le_of_lt (not_le.mp hs)
    have hs2 : (C.size : ℝ) + 1 ≤ ((m : ℝ) ^ 3) ^ 2 := by
      have e : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
      rw [e]
      exact hs'
    have key := eul_circ_chirp m hm1 (c := c) (Ksp := Ksp) (K := ((m : ℝ) ^ 3) ^ B)
      (T := ((m : ℝ) ^ 3) ^ B) (h := hPow a m) (jlo := Jcrit m (hPow a m) - 1) (jhi := jhi)
      hh hc hKsp hN hN C hC hσ hsp hlo hjc hL hU da db s hH hLev hStab
    have hW : (0 : ℝ) < (jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1 := by
      have : ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) ≤ (jhi : ℝ) := by exact_mod_cast hjc
      linarith
    have hsq := eulMain_sqrt_two_pow_le (n := (m : ℝ) ^ 3) (j := jhi) (by linarith) hjL
    have hN2 : ((m : ℝ) ^ 3) ^ (2 * B + 4) = ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3) ^ 4 := by
      rw [show 2 * B + 4 = (B + B) + ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hn0,
        Real.rpow_add hn0, Real.rpow_natCast]
    have hN1pos : (0 : ℝ) < 2 * (((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) *
        ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B) := by
      have hf : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ jhi) := Real.sqrt_pos.2 (by positivity)
      have hs0 : (0 : ℝ) < (C.size : ℝ) + 1 := by positivity
      positivity
    have hN1le : 2 * (((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) *
        ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B) ≤ ((m : ℝ) ^ 3) ^ (2 * B + 4) := by
      have hA : ((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B
          ≤ ((m : ℝ) ^ 3) ^ B * (m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2 * ((m : ℝ) ^ 3) ^ B := by
        have h1 : Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) ≤ (m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2 :=
          mul_le_mul hsq hs2 (by positivity) hn0.le
        calc ((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B
            = ((m : ℝ) ^ 3) ^ B * (Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1)) * ((m : ℝ) ^ 3) ^ B := by
              ring
          _ ≤ ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2) * ((m : ℝ) ^ 3) ^ B :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN.le) hN.le
          _ = ((m : ℝ) ^ 3) ^ B * (m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2 * ((m : ℝ) ^ 3) ^ B := by ring
      rw [hN2]
      calc 2 * (((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B)
          ≤ 2 * (((m : ℝ) ^ 3) ^ B * (m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2 * ((m : ℝ) ^ 3) ^ B) :=
            mul_le_mul_of_nonneg_left hA (by norm_num)
        _ ≤ (m : ℝ) ^ 3 * (((m : ℝ) ^ 3) ^ B * (m : ℝ) ^ 3 * ((m : ℝ) ^ 3) ^ 2 * ((m : ℝ) ^ 3) ^ B) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
        _ = ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3) ^ B * ((m : ℝ) ^ 3) ^ 4 := by ring
    have hcmp := eulMain_sum_compare hc hW hN1pos hN1le hh (Finset.Icc (Jcrit m (hPow a m) - 1) jhi)
    have hSc : (∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ((shapes j (dSp j)).card : ℝ) * dSp j /
        tauJ c ((jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1)
          (2 * (((m : ℝ) ^ 3) ^ B * Real.sqrt ((2 : ℝ) ^ jhi) * ((C.size : ℝ) + 1) * ((m : ℝ) ^ 3) ^ B))
          (hPow a m) j (dSp j))
        ≤ 1 * ∑ j ∈ Icc (Jcrit m (hPow a m) - 1) jhi, ((j : ℝ) + 1) ^ dSp j * dSp j /
            tauJ c ((jhi : ℝ) - ((Jcrit m (hPow a m) - 1 : ℕ) : ℝ) + 1) (((m : ℝ) ^ 3) ^ (2 * B + 4))
              (hPow a m) j (dSp j) := by
      rw [one_mul]
      exact hcmp
    exact eulMain_assemble hm1 hKsp.le (Nat.cast_nonneg _) zero_le_one (by ring) key hSc hsum

end GwExponent.Algebra
