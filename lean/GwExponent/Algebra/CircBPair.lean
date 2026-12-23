-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBHomPart
import GwExponent.Algebra.CutXChirp

/-!
# Lemma X for a product of two bounded-degree functions (package `CircBPair`)

For cube functions `φ`, `ψ` on the chirp variables of Walsh degree `≤ d_A`, `≤ d_B` (any overlap of variables),
`d_A + 18 ≤ j`, `d_B + 18 ≤ j`, `(d_A + d_B)² ≤ n = m³`:
`E_θ |[φψ]_j(μ_θ)| ≤ (1 + C_0) 12^{d_A + d_B} (√λ_j / n) √((d_A + 1)(d_B + 1)) ‖φ‖ ‖ψ‖`, `C_0 = 729 Cbox8`,
`‖·‖` the Walsh (null L²) norm. This is CANCEL Thm B's application of Lemma X to every pair of homogeneous parts
(the pairing patterns `W` of Lemma A are counted inside `lemmaX_chirp`, constant `12^{d_a+d_b}`), with
`∑_{d ≤ d_A} ‖φ_d‖ ≤ √(d_A + 1) ‖φ‖` (the notes use `√(D + 1)`).
Source: CANCEL.md sect. 3, Lemma X and Thm B proof ("So Lemma X applies to every pair … `sum_d ‖φ_{i,d}‖ ≤ √(D+1)`").

Proof plan.
1. `eθ_abs_sum_le`: `|∑| ≤ ∑ |·|` (`Finset.abs_sum_le_sum_abs`), `eθ` is monotone and additive (unfold `eθ`;
   `Finset.sum_comm`, `Finset.sum_div`, `div_le_div_of_nonneg_right`).
2. `sum_sqrt_le`: Cauchy-Schwarz `∑_{e ∈ s} √x_e ≤ √|s| √(∑ x_e)` for `x_e ≥ 0`
   (`Real.sum_sqrt_mul_sqrt_le` with the constant `1`, or `inner_mul_le_norm_mul_norm`; `Finset.card_range`).
3. `pair_bound_chirp`: pointwise `[φψ]_j = ∑_{d_a ≤ d_A} ∑_{d_b ≤ d_B} [φ_{d_a} ψ_{d_b}]_j` (`eq_sum_homPart` for both
   factors, `Finset.sum_mul_sum`, `degPart_sum` twice); step 1 twice. For each pair: if `∃ t, j + 2t = d_a + d_b`,
   `lemmaX_chirp` (CutXChirp) with `homog_homPart`, gaps `d_a + 18 ≤ d_A + 18 ≤ j ≤ d_b + j` (and symmetric),
   `(d_a + d_b)² ≤ (d_A + d_B)² ≤ m³`; `degNormSq_homPart`; `12^{d_a+d_b} ≤ 12^{d_A+d_B}` (`pow_le_pow_right₀`).
   Otherwise the term is `0` (`degPart_mul_eq_zero`), bounded by the same nonnegative expression.
   Then factor the double sum (`Finset.sum_mul_sum`), step 2 with `x_e = degNormSq φ e` and `sum_degNormSq_le`
   (CircBHomPart), `Real.sqrt_le_sqrt`, `Real.sqrt_mul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem eθ_abs_sum_le {Θ α : Type*} [Fintype Θ] (s : Finset α) (g : α → Θ → ℝ) :
    eθ (fun θ => |∑ a ∈ s, g a θ|) ≤ ∑ a ∈ s, eθ (fun θ => |g a θ|) := by
  unfold eθ
  rw [← Finset.sum_div]
  gcongr
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun θ _ => Finset.abs_sum_le_sum_abs _ _

/-- Cauchy-Schwarz for square roots: `∑ √(x a) ≤ √|s| · √(∑ x a)` for nonnegative `x`. -/
theorem sum_sqrt_le {α : Type*} (s : Finset α) (x : α → ℝ) (hx : ∀ a ∈ s, 0 ≤ x a) :
    ∑ a ∈ s, Real.sqrt (x a) ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ a ∈ s, x a) := by
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ s.card)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => Real.sqrt (x a))
  have hsq : ∑ a ∈ s, Real.sqrt (x a) ^ 2 = ∑ a ∈ s, x a :=
    Finset.sum_congr rfl fun a ha => Real.sq_sqrt (hx a ha)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsq] at hCS
  calc ∑ a ∈ s, Real.sqrt (x a) = Real.sqrt ((∑ a ∈ s, Real.sqrt (x a)) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _)).symm
    _ ≤ Real.sqrt (s.card * ∑ a ∈ s, x a) := Real.sqrt_le_sqrt hCS

/-- Degree-`d` norm is nonnegative. -/
private theorem degNormSq_nonneg_cb {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (d : ℕ) :
    0 ≤ degNormSq f d := by
  unfold degNormSq
  exact Finset.sum_nonneg fun S _ => sq_nonneg _

/-- One pair of homogeneous parts: the `eθ`-mean of `|degPart (φ_da ψ_db) j|` is bounded by Lemma X
(`lemmaX_chirp`) when the parity condition holds, and is `0` otherwise. -/
private theorem pair_le_cb (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (φ ψ : (CIdx m → Bool) → ℝ) {dA dB j da db : ℕ}
    (hda : da ≤ dA) (hdb : db ≤ dB) (hjA : dA + 18 ≤ j) (hjB : dB + 18 ≤ j)
    (hn : ((dA + dB : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) :
    eθ (fun θ => |degPart (fun x => homPart φ da x * homPart ψ db x) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (degNormSq φ da) * Real.sqrt (degNormSq ψ db) := by
  have hX : (0 : ℝ) ≤ Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3 := by positivity
  by_cases hj : ∃ t, j + 2 * t = da + db
  · obtain ⟨t, ht⟩ := hj
    have hg1 : da + 18 ≤ db + j := by omega
    have hg2 : db + 18 ≤ da + j := by omega
    have hc : ((da + db : ℕ) : ℝ) ≤ ((dA + dB : ℕ) : ℝ) := by
      exact_mod_cast (by omega : da + db ≤ dA + dB)
    have hn' : ((da + db : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans hn
    have hmain := lemmaX_chirp m hm h (homPart φ da) (homPart ψ db) (homog_homPart φ da)
      (homog_homPart ψ db) ht hg1 hg2 hn'
    rw [degNormSq_homPart, degNormSq_homPart] at hmain
    have hpow : (12 : ℝ) ^ (da + db) ≤ 12 ^ (dA + dB) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow' : (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (da + db) ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    exact hmain.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow' hX)
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · have hz : ∀ y : CIdx m → ℝ, degPart (fun x => homPart φ da x * homPart ψ db x) j y = 0 :=
      fun y => degPart_mul_eq_zero (homog_homPart φ da) (homog_homPart ψ db) hj y
    simp only [hz, abs_zero]
    have hR : (0 : ℝ) ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (degNormSq φ da) * Real.sqrt (degNormSq ψ db) := by positivity
    simp only [eθ, Finset.sum_const_zero, zero_div]
    exact hR

theorem pair_bound_chirp (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (φ ψ : (CIdx m → Bool) → ℝ) {dA dB j : ℕ}
    (hφ : DegLE φ dA) (hψ : DegLE ψ dB) (hjA : dA + 18 ≤ j) (hjB : dB + 18 ≤ j)
    (hn : ((dA + dB : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 3) :
    eθ (fun θ => |degPart (fun x => φ x * ψ x) j (chirpMean m h θ)|) ≤
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) * Real.sqrt (wNormSq φ) * Real.sqrt (wNormSq ψ) := by
  -- pointwise expansion of the product into pairs of homogeneous parts
  have hexp : ∀ x, φ x * ψ x =
      ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1), homPart φ da x * homPart ψ db x := by
    intro x
    rw [eq_sum_homPart hφ x, eq_sum_homPart hψ x, Finset.sum_mul_sum]
  have hfun : (fun x => φ x * ψ x) =
      fun x => ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1), homPart φ da x * homPart ψ db x :=
    funext hexp
  -- degree-`j` part is linear, so it splits over the pairs
  have hdeg : ∀ y : CIdx m → ℝ, degPart (fun x => φ x * ψ x) j y =
      ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1),
        degPart (fun x => homPart φ da x * homPart ψ db x) j y := by
    intro y
    rw [hfun]
    simp only [degPart_sum]
  -- `eθ` of the absolute value of a sum is at most the sum of the `eθ`-terms
  have hsplit : eθ (fun θ => |degPart (fun x => φ x * ψ x) j (chirpMean m h θ)|) ≤
      ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1),
        eθ (fun θ => |degPart (fun x => homPart φ da x * homPart ψ db x) j (chirpMean m h θ)|) := by
    have e1 : (fun θ => |degPart (fun x => φ x * ψ x) j (chirpMean m h θ)|) =
        fun θ => |∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1),
          degPart (fun x => homPart φ da x * homPart ψ db x) j (chirpMean m h θ)| := by
      funext θ
      rw [hdeg]
    rw [e1]
    refine (eθ_abs_sum_le (range (dA + 1)) (fun da θ => ∑ db ∈ range (dB + 1),
      degPart (fun x => homPart φ da x * homPart ψ db x) j (chirpMean m h θ))).trans ?_
    refine Finset.sum_le_sum fun da _ => ?_
    exact eθ_abs_sum_le (range (dB + 1)) (fun db θ =>
      degPart (fun x => homPart φ da x * homPart ψ db x) j (chirpMean m h θ))
  -- each pair is bounded (Lemma X or zero)
  have hbound : eθ (fun θ => |degPart (fun x => φ x * ψ x) j (chirpMean m h θ)|) ≤
      ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1),
        (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
          Real.sqrt (degNormSq φ da) * Real.sqrt (degNormSq ψ db) :=
    hsplit.trans (Finset.sum_le_sum fun da hda => Finset.sum_le_sum fun db hdb =>
      pair_le_cb m hm h φ ψ (by have := Finset.mem_range.mp hda; omega)
        (by have := Finset.mem_range.mp hdb; omega) hjA hjB hn)
  -- factor the double sum into a product of two sums of square roots
  have hfac : ∑ da ∈ range (dA + 1), ∑ db ∈ range (dB + 1),
      (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (degNormSq φ da) * Real.sqrt (degNormSq ψ db)
      = (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        ((∑ da ∈ range (dA + 1), Real.sqrt (degNormSq φ da)) *
          ∑ db ∈ range (dB + 1), Real.sqrt (degNormSq ψ db)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun da _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun db _ => ?_
    ring
  -- Cauchy-Schwarz on each factor, using `∑_{e ≤ d} ‖φ_e‖² ≤ ‖φ‖²`
  have hA : ∑ da ∈ range (dA + 1), Real.sqrt (degNormSq φ da) ≤
      Real.sqrt ((dA : ℝ) + 1) * Real.sqrt (wNormSq φ) := by
    refine (sum_sqrt_le (range (dA + 1)) (fun da => degNormSq φ da)
      fun da _ => degNormSq_nonneg_cb φ da).trans ?_
    refine mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt (sum_degNormSq_le φ dA))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp
  have hB : ∑ db ∈ range (dB + 1), Real.sqrt (degNormSq ψ db) ≤
      Real.sqrt ((dB : ℝ) + 1) * Real.sqrt (wNormSq ψ) := by
    refine (sum_sqrt_le (range (dB + 1)) (fun db => degNormSq ψ db)
      fun db _ => degNormSq_nonneg_cb ψ db).trans ?_
    refine mul_le_mul (le_of_eq ?_) (Real.sqrt_le_sqrt (sum_degNormSq_le ψ dB))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp
  have hK : (0 : ℝ) ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) := by
    positivity
  have hSB : (0 : ℝ) ≤ ∑ db ∈ range (dB + 1), Real.sqrt (degNormSq ψ db) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  calc eθ (fun θ => |degPart (fun x => φ x * ψ x) j (chirpMean m h θ)|)
      ≤ _ := hbound
    _ = _ := hfac
    _ ≤ (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        ((Real.sqrt ((dA : ℝ) + 1) * Real.sqrt (wNormSq φ)) *
          (Real.sqrt ((dB : ℝ) + 1) * Real.sqrt (wNormSq ψ))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact mul_le_mul hA hB hSB (by positivity)
    _ = (1 + 729 * (Cbox8 : ℝ)) * 12 ^ (dA + dB) * (Real.sqrt (lamJ m h j) / (m : ℝ) ^ 3) *
        Real.sqrt (((dA : ℝ) + 1) * ((dB : ℝ) + 1)) * Real.sqrt (wNormSq φ) * Real.sqrt (wNormSq ψ) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (dA : ℝ) + 1)]
        ring

end GwExponent.Algebra
