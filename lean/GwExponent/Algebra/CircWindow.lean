-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBound
import GwExponent.Algebra.CircJcrit

/-!
# LOWER Thm 3.2 in finite form (package `CircWindow`)

LOWER sect. 3.2, Thm 3.2, with the window starting at `J_crit - 1` (part-A correction of Lemma 1.5) and `σ > 0`.
Hypotheses: H1 (`IsML (toPoly C)`), the mean shift `Δ ≥ c σ` with `c > 0`, H3 (`Δ/2 ≤ ∑_{j0 ≤ j ≤ j1} E|F_j|`),
H2 at every window degree with constant `N`. Conclusion (pigeonhole + `circ_size_bound`):
some window degree `j` has `(c / (2 (j1 - j0 + 1)))² m⁶ ≤ (e^j 729 Cbox8)² 2^j λ_j N² s`.
With `j0 = J - 1`, `J = J_crit ≥ 25`, `J ≤ h²` and `λ_j ≤ (h²/J)^{j+1-J}` (CircJcrit):
`(c / (2 (j1 - J + 2)))² m⁶ ≤ (729 Cbox8)² (2e²)^{j1} (h²/J)^{j1+1-J} N² s`.

Proof plan.
1. `circ_window`: `σ' = √σ > 0`. From `hgap`, `hH3`: `c σ' / 2 ≤ ∑_{Icc j0 j1} g` (`g j = E|F_j|`). With
   `M = j1 - j0 + 1 = (Icc j0 j1).card` (`Nat.card_Icc`, cast with `j0 ≤ j1`):
   `Finset.exists_le_of_sum_le` applied to the constant `c σ' / (2 M)` gives `j` with `c σ'/(2M) ≤ g j`
   (`Finset.sum_const`, `nsmul_eq_mul`, `field_simp`). Then `(c/(2M))² ≤ (g j/σ')²` (`pow_le_pow_left₀`,
   `le_div_iff₀`), and `circ_size_bound` (CircBound) at this `j` (`24 ≤ j0 ≤ j`, H2 at `j`).
2. `circ_window_crit`: step 1 with `j0 = J - 1` (`24 ≤ J - 1`); `(j1 : ℝ) - (J - 1 : ℕ) + 1 = j1 - J + 2`
   (`Nat.cast_sub`, `push_cast`; `ring`); at the chosen `j ≤ j1`: `λ_j ≤ (h²/J)^{j+1-J} ≤ (h²/J)^{j1+1-J}`
   (`lamJ_le_geom`, `pow_le_pow_right₀` with `1 ≤ h²/J` from `J ≤ h²`, exponent monotone by `omega`) and
   `(e^j)² 2^j = (2e²)^j ≤ (2e²)^{j1}` (`Real.exp_natCast_mul`-type rewriting, `pow_le_pow_right₀`, `1 ≤ 2e²`);
   multiply the inequalities (`mul_le_mul`, nonnegativity by `positivity`, `lamJ_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- **LOWER Thm 3.2, finite form** (any window `[j0, j1]` with `24 ≤ j0`). -/
theorem circ_window (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) {c : ℝ} (hc : 0 < c)
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C))
    {j0 j1 : ℕ} (hj0 : 24 ≤ j0) (hj : j0 ≤ j1)
    (hH3 : gap (chirpMean m h) (cubeFn C) / 2 ≤
      ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|))
    {N : ℝ} (hH2 : ∀ j ∈ Icc j0 j1, ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    ∃ j ∈ Icc j0 j1, (c / (2 * ((j1 : ℝ) - j0 + 1))) ^ 2 * (m : ℝ) ^ 6 ≤
      (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * C.size := by
  have hσpos : 0 < Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_pos.mpr hσ
  have hj0r : (j0 : ℝ) ≤ j1 := by exact_mod_cast hj
  have hM : (0 : ℝ) < (j1 : ℝ) - j0 + 1 := by linarith
  have hcard : ((Icc j0 j1).card : ℝ) = (j1 : ℝ) - j0 + 1 := by
    rw [Nat.card_Icc, Nat.cast_sub (show j0 ≤ j1 + 1 by omega)]
    push_cast
    ring
  have hsum0 : c * Real.sqrt (nullVar (cubeFn C)) / 2 ≤
      ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    linarith [hgap, hH3]
  have hsum : ∑ _j ∈ Icc j0 j1, c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((j1 : ℝ) - j0 + 1)) ≤
      ∑ j ∈ Icc j0 j1, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hne : (j1 : ℝ) - j0 + 1 ≠ 0 := ne_of_gt hM
    calc ((j1 : ℝ) - j0 + 1) * (c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((j1 : ℝ) - j0 + 1)))
        = c * Real.sqrt (nullVar (cubeFn C)) / 2 := by
          field_simp
      _ ≤ _ := hsum0
  obtain ⟨j, hjmem, hjle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_Icc.mpr hj) hsum
  refine ⟨j, hjmem, ?_⟩
  obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hjmem
  have hK : c / (2 * ((j1 : ℝ) - j0 + 1)) ≤
      eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C)) := by
    have h1 : c * Real.sqrt (nullVar (cubeFn C)) / (2 * ((j1 : ℝ) - j0 + 1)) /
        Real.sqrt (nullVar (cubeFn C)) = c / (2 * ((j1 : ℝ) - j0 + 1)) := by
      field_simp
    rw [← h1]
    gcongr
  have hKnn : 0 ≤ c / (2 * ((j1 : ℝ) - j0 + 1)) := by positivity
  have hsq : (c / (2 * ((j1 : ℝ) - j0 + 1))) ^ 2 ≤
      (eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) / Real.sqrt (nullVar (cubeFn C))) ^ 2 :=
    pow_le_pow_left₀ hKnn hK 2
  have hsz := circ_size_bound m hm h C hC hσ (show 24 ≤ j by omega) (hH2 j hjmem)
  exact le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) hsz

/-- **LOWER Thm 3.2, finite form at the critical window** `[J_crit - 1, j1]`. -/
theorem circ_window_crit (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) (hC : IsML (toPoly C))
    (hσ : 0 < nullVar (cubeFn C)) {c : ℝ} (hc : 0 < c)
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C))
    (hJ : 25 ≤ Jcrit m h) (hJh : (Jcrit m h : ℝ) ≤ h ^ 2) {j1 : ℕ} (hj1 : Jcrit m h - 1 ≤ j1)
    (hH3 : gap (chirpMean m h) (cubeFn C) / 2 ≤
      ∑ j ∈ Icc (Jcrit m h - 1) j1, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|))
    {N : ℝ} (hH2 : ∀ j ∈ Icc (Jcrit m h - 1) j1, ∀ χ : CIdx m → Fin j,
      ∑ A ∈ balList j, tNorm (canonTerm C χ A) ≤ N * Real.sqrt (nullVar (cubeFn C))) :
    (c / (2 * ((j1 : ℝ) - Jcrit m h + 2))) ^ 2 * (m : ℝ) ^ 6 ≤
      (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 * (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h) *
        N ^ 2 * C.size := by
  have hJ1 : 1 ≤ Jcrit m h := by omega
  have hJpos : (0 : ℝ) < (Jcrit m h : ℝ) := by exact_mod_cast (show 0 < Jcrit m h by omega)
  obtain ⟨j, hjmem, hmain⟩ := circ_window m hm h C hC hσ hc hgap (show 24 ≤ Jcrit m h - 1 by omega) hj1
    hH3 hH2
  obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hjmem
  have hcast : ((Jcrit m h - 1 : ℕ) : ℝ) = (Jcrit m h : ℝ) - 1 := by
    rw [Nat.cast_sub hJ1]
    simp
  rw [hcast] at hmain
  have hden : 2 * ((j1 : ℝ) - ((Jcrit m h : ℝ) - 1) + 1) = 2 * ((j1 : ℝ) - Jcrit m h + 2) := by ring
  rw [hden] at hmain
  have hJr : (1 : ℝ) ≤ h ^ 2 / (Jcrit m h : ℝ) := by
    rw [le_div_iff₀ hJpos]
    linarith
  have hpow1 : (h ^ 2 / (Jcrit m h : ℝ)) ^ (j + 1 - Jcrit m h) ≤
      (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h) :=
    pow_le_pow_right₀ hJr (by omega)
  have hlam : lamJ m h j ≤ (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h) :=
    le_trans (lamJ_le_geom hm h hJ1 hjl) hpow1
  have h2e : (1 : ℝ) ≤ 2 * Real.exp 2 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  have hexp : (2 * Real.exp 2) ^ j ≤ (2 * Real.exp 2) ^ j1 := pow_le_pow_right₀ h2e hju
  have hX : (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j = (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j := by
    have he : Real.exp (j : ℝ) ^ 2 = Real.exp 2 ^ j := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    calc (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j
        = (729 * (Cbox8 : ℝ)) ^ 2 * Real.exp (j : ℝ) ^ 2 * 2 ^ j := by ring
      _ = (729 * (Cbox8 : ℝ)) ^ 2 * Real.exp 2 ^ j * 2 ^ j := by rw [he]
      _ = (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j := by rw [mul_pow]; ring
  have h1 : (2 * Real.exp 2) ^ j * lamJ m h j ≤
      (2 * Real.exp 2) ^ j1 * (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h) :=
    mul_le_mul hexp hlam (lamJ_nonneg _ _ _) (by positivity)
  have hA : (0 : ℝ) ≤ (729 * (Cbox8 : ℝ)) ^ 2 := by positivity
  have key : (729 * (Cbox8 : ℝ)) ^ 2 * ((2 * Real.exp 2) ^ j * lamJ m h j) ≤
      (729 * (Cbox8 : ℝ)) ^ 2 * ((2 * Real.exp 2) ^ j1 * (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h)) :=
    mul_le_mul_of_nonneg_left h1 hA
  have key2 := mul_le_mul_of_nonneg_right key (show (0 : ℝ) ≤ N ^ 2 by positivity)
  have key3 := mul_le_mul_of_nonneg_right key2 (show (0 : ℝ) ≤ (C.size : ℝ) by positivity)
  calc (c / (2 * ((j1 : ℝ) - Jcrit m h + 2))) ^ 2 * (m : ℝ) ^ 6
      ≤ (Real.exp j * 729 * (Cbox8 : ℝ)) ^ 2 * 2 ^ j * lamJ m h j * N ^ 2 * C.size := hmain
    _ = (729 * (Cbox8 : ℝ)) ^ 2 * ((2 * Real.exp 2) ^ j * lamJ m h j) * N ^ 2 * C.size := by
        rw [hX]
        ring
    _ ≤ (729 * (Cbox8 : ℝ)) ^ 2 * ((2 * Real.exp 2) ^ j1 * (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h)) *
        N ^ 2 * C.size := key3
    _ = (729 * (Cbox8 : ℝ)) ^ 2 * (2 * Real.exp 2) ^ j1 * (h ^ 2 / (Jcrit m h : ℝ)) ^ (j1 + 1 - Jcrit m h) *
        N ^ 2 * C.size := by ring

end GwExponent.Algebra
