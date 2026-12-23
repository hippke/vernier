-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpkTail
import GwExponent.Algebra.SpkBlockTail
import GwExponent.Algebra.SpkNull
import GwExponent.Algebra.Unconditional

/-!
# Spike lifts: headline theorems (SPIKE.md sect. 1-2)

Setting (`SpkDefs`): complex samples indexed by `L`, real letters `L × Fin 2` (for the chirp `CIdx m`),
mean family `μ : Θ → L × Fin 2 → ℝ` with complex means `cmean μ θ l = μ_θ(l,0) + i μ_θ(l,1)`; a lift is
`A : L → Matrix r c ℂ`, `M(w) = ∑_l w_l A_l`, `σ² = max(‖∑ A Aᴴ‖, ‖∑ Aᴴ A‖)`, `d_eff = ∑ ‖A_l‖_F² / σ²`,
`specNorm` = spectral norm. For the chirp, `M(μ_θ) = (h/√n) M(e_θ)` acts on the complex chirp
`(h/√n) e^{iφ_θ(l)}` (`cmean (chirpMean m h) θ`).

* Lemma 0 (a): `‖M(w)‖ ≤ σ |w|`.  Lemma 0 (b): `P₀(‖M(z)‖ ≥ σ) ≥ 1/12`, so null thresholds are `≥ σ`.
* `d_eff ≤ min(d₁, d₂)`.
* Theorem 1 (generic in the mean family, frame bound `K` at word length 8 as hypothesis):
  `E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ K σ¹⁶ d_eff` and `Pr_θ[‖M(μ_θ)‖ ≥ s σ] ≤ 2⁸ K d_eff / s¹⁶`.
* Corollary 2: a spike lift with outliers `≥ s σ` on a label fraction `≥ ρ` has
  `ρ s¹⁶ ≤ 2⁸ K d_eff ≤ 2⁸ K min(d₁, d₂)`; for several lifts, `ρ s¹⁶ ≤ 2⁸ K ∑_k d_eff(A_k)`.
* Chirp instances with `K = 729 Cbox8 h¹⁶ / m⁶` (`chirp_frame_uncond`), no hypothesis on the chirp:
  `ρ s¹⁶ m⁶ ≤ 2⁸ · 729 · Cbox8 · h¹⁶ · min(d₁, d₂)` (`n² = m⁶`).

Proof plan: assembly only.
* `spike_lemma0a`: `specNorm_liftM_le`, `Real.sqrt_le_sqrt`, `Real.sqrt_sq`, `Real.sqrt_mul`.
* `spike_lemma0b`, `spike_null_threshold`: `null_outlier`, `null_threshold`.
* `spike_deff_le`: `deff_le_card`.
* `spike_thm1`, `spike_thm1_hs`, `spike_thm1_tail`, `spike_cor2`, `spike_cor2_family`: `spike_moment_deff`,
  `spike_moment`, `spike_tail`, `spike_size`, `spike_size_family`.
* Chirp: `hK : 0 ≤ 729 * Cbox8 * h^16 / m^6` (`positivity`; `h^16 = (h^8)^2`, `Even.pow_nonneg`), and
  `hF := chirp_frame_uncond m hm h 8 le_rfl`, rewritten by `norm_num` (`2 * 8 = 16`) to
  `FrameBound (chirpMean m h) 8 (729 * Cbox8 * h ^ 16 / m ^ 6)`. The real letters are `CIdx m = Fin (m^3) × Fin 2`,
  so `L = Fin (m ^ 3)`. Then the generic theorems; for the size bounds clear the denominator `m^6 > 0`
  (`div_mul_cancel₀`, `mul_div_assoc`, `le_div_iff₀`) or keep `K` and multiply out (`field_simp`, `ring_nf`).
-/

open Finset Matrix

namespace GwExponent.Algebra

open GwExponent.Streaming

section Generic

variable {L r c : Type*} [Fintype L] [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
variable {Θ : Type*} [Fintype Θ]

/-- Lemma 0 (a) of SPIKE.md: `‖M(w)‖ ≤ σ ‖w‖`. -/
theorem spike_lemma0a (A : L → Matrix r c ℂ) (w : L → ℂ) :
    specNorm (liftM A w) ≤ Real.sqrt (sigmaSq A) * Real.sqrt (cnsq w) := by
  have h := specNorm_liftM_le A w
  have hn : 0 ≤ specNorm (liftM A w) := specNorm_nonneg _
  calc specNorm (liftM A w) = Real.sqrt (specNorm (liftM A w) ^ 2) := (Real.sqrt_sq hn).symm
    _ ≤ Real.sqrt (sigmaSq A * cnsq w) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (sigmaSq A) * Real.sqrt (cnsq w) := Real.sqrt_mul (sigmaSq_nonneg A) _

/-- Lemma 0 (b) of SPIKE.md: under the null, `‖M(z)‖ ≥ σ` with probability at least `1/12`. -/
theorem spike_lemma0b [DecidableEq L] (A : L → Matrix r c ℂ) :
    1 / 12 ≤ expect nullLaw (fun x : L × Fin 2 → Bool =>
      if Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (csample x)) then (1 : ℝ) else 0) := by
  exact null_outlier A

/-- Null thresholds: a test "reject when `‖M(z)‖ > τ`" with false-alarm rate below `1/12` has `τ ≥ σ`. -/
theorem spike_null_threshold [DecidableEq L] (A : L → Matrix r c ℂ) {τ : ℝ}
    (h : expect nullLaw (fun x : L × Fin 2 → Bool =>
      if τ < specNorm (liftM A (csample x)) then (1 : ℝ) else 0) < 1 / 12) :
    Real.sqrt (sigmaSq A) ≤ τ := by
  exact null_threshold A h

/-- `d_eff ≤ min(d₁, d₂)`. -/
theorem spike_deff_le (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) :
    deff A ≤ min (Fintype.card r : ℝ) (Fintype.card c : ℝ) := by
  exact deff_le_card A hσ

/-- Theorem 1 of SPIKE.md, Hilbert-Schmidt form (no hypothesis on the lift). -/
theorem spike_thm1_hs (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) :
    eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤ 2 ^ 8 * K * sigmaSq A ^ 7 * hsSq A := by
  exact spike_moment μ hK hF A

/-- Theorem 1 of SPIKE.md: `E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ K σ¹⁶ d_eff` (`σ¹⁶ = (σ²)⁸`). -/
theorem spike_thm1 (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) :
    eθ (fun θ => specNorm (liftM A (cmean μ θ)) ^ 16) ≤ 2 ^ 8 * K * sigmaSq A ^ 8 * deff A := by
  exact spike_moment_deff μ hK hF A hσ

/-- Theorem 1 of SPIKE.md, tail: `Pr_θ[‖M(μ_θ)‖ ≥ s σ] ≤ 2⁸ K d_eff / s¹⁶`. -/
theorem spike_thm1_tail (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean μ θ))) ≤
      2 ^ 8 * K * deff A / s ^ 16 := by
  exact spike_tail μ hK hF A hσ hs

/-- Corollary 2 of SPIKE.md: size of a spike lift. -/
theorem spike_cor2 (μ : Θ → L × Fin 2 → ℝ) {K : ℝ} (hK : 0 ≤ K) (hF : FrameBound μ 8 K)
    (A : L → Matrix r c ℂ) (hσ : 0 < sigmaSq A) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean μ θ)))) :
    ρ * s ^ 16 ≤ 2 ^ 8 * K * min (Fintype.card r : ℝ) (Fintype.card c : ℝ) := by
  exact (spike_size μ hK hF A hσ hs hρ).2

/-- Corollary 2 of SPIKE.md for several lifts used together (each normalised by its own `σ`). -/
theorem spike_cor2_family {P : Type*} [Fintype P] [DecidableEq P] (μ : Θ → L × Fin 2 → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hF : FrameBound μ 8 K) (A : P → L → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k))
    {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac
      (fun θ => ∃ k, s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) (cmean μ θ)))) :
    ρ * s ^ 16 ≤ 2 ^ 8 * K * ∑ k, deff (A k) := by
  exact spike_size_family μ hK hF A hσ hs hρ

end Generic

section Chirp

variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]

/-- Theorem 1 for the chirp (no hypothesis on the chirp or on the lift):
`E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ · 729 Cbox8 h¹⁶ / m⁶ · σ¹⁴ ‖M‖_HS²`. -/
theorem chirp_spike_thm1_hs (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : Fin (m ^ 3) → Matrix r c ℂ) :
    eθ (fun θ => specNorm (liftM A (cmean (chirpMean m h) θ)) ^ 16) ≤
      2 ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * sigmaSq A ^ 7 * hsSq A := by
  have hm' : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm' 6
  have hK : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact spike_moment (chirpMean m h) hK hF A

/-- Theorem 1 for the chirp: `E_θ ‖M(μ_θ)‖¹⁶ ≤ 2⁸ · 729 Cbox8 h¹⁶ / m⁶ · σ¹⁶ d_eff`. -/
theorem chirp_spike_thm1 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : Fin (m ^ 3) → Matrix r c ℂ)
    (hσ : 0 < sigmaSq A) :
    eθ (fun θ => specNorm (liftM A (cmean (chirpMean m h) θ)) ^ 16) ≤
      2 ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * sigmaSq A ^ 8 * deff A := by
  have hm' : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm' 6
  have hK : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact spike_moment_deff (chirpMean m h) hK hF A hσ

/-- Tail bound for the chirp: `Pr_θ[‖M(μ_θ)‖ ≥ s σ] ≤ 2⁸ · 729 Cbox8 (h/s)¹⁶ d_eff / n²`. -/
theorem chirp_spike_tail (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : Fin (m ^ 3) → Matrix r c ℂ)
    (hσ : 0 < sigmaSq A) {s : ℝ} (hs : 0 < s) :
    labelFrac (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean (chirpMean m h) θ))) ≤
      2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * deff A / (s ^ 16 * (m : ℝ) ^ 6) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm' 6
  have hK : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  exact (spike_tail (chirpMean m h) hK hF A hσ hs).trans (le_of_eq (by ring))

/-- Corollary 2 for the chirp: a spike lift with outliers `‖M(μ_θ)‖ ≥ s σ` on a label fraction `≥ ρ`
has `min(d₁, d₂) ≥ d_eff ≥ ρ s¹⁶ n² / (2⁸ · 729 · Cbox8 · h¹⁶)`. -/
theorem chirp_spike_size (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (A : Fin (m ^ 3) → Matrix r c ℂ)
    (hσ : 0 < sigmaSq A) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac
      (fun θ => s * Real.sqrt (sigmaSq A) ≤ specNorm (liftM A (cmean (chirpMean m h) θ)))) :
    ρ * s ^ 16 * (m : ℝ) ^ 6 ≤ 2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * deff A ∧
      ρ * s ^ 16 * (m : ℝ) ^ 6 ≤
        2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * min (Fintype.card r : ℝ) (Fintype.card c : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm' 6
  have hK : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  have h1 := spike_size (chirpMean m h) hK hF A hσ hs hρ
  have key : ∀ x : ℝ, (2 : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * x * (m : ℝ) ^ 6 =
      2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * x := by
    intro x
    rw [show (2 : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * x * (m : ℝ) ^ 6 =
      (2 : ℝ) ^ 8 * x * ((729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * (m : ℝ) ^ 6) by ring,
      div_mul_cancel₀ _ hm6.ne']
    ring
  constructor
  · have := mul_le_mul_of_nonneg_right h1.1 hm6.le
    rw [key] at this
    exact this
  · have := mul_le_mul_of_nonneg_right h1.2 hm6.le
    rw [key] at this
    exact this

/-- Corollary 2 for the chirp, several lifts used together:
`∑_k d_eff(A_k) ≥ ρ s¹⁶ n² / (2⁸ · 729 · Cbox8 · h¹⁶)`. -/
theorem chirp_spike_size_family {P : Type*} [Fintype P] [DecidableEq P] (m : ℕ) (hm : 1 ≤ m) (h : ℝ)
    (A : P → Fin (m ^ 3) → Matrix r c ℂ) (hσ : ∀ k, 0 < sigmaSq (A k)) {s ρ : ℝ} (hs : 0 < s)
    (hρ : ρ ≤ labelFrac (fun θ => ∃ k,
      s * Real.sqrt (sigmaSq (A k)) ≤ specNorm (liftM (A k) (cmean (chirpMean m h) θ)))) :
    ρ * s ^ 16 * (m : ℝ) ^ 6 ≤ 2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * ∑ k, deff (A k) := by
  have hm' : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm6 : (0 : ℝ) < (m : ℝ) ^ 6 := pow_pos hm' 6
  have hK : (0 : ℝ) ≤ 729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6 := by positivity
  have hF : FrameBound (chirpMean m h) 8 (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) :=
    chirp_frame_uncond m hm h 8 le_rfl
  have h1 := spike_size_family (chirpMean m h) hK hF A hσ hs hρ
  have key : ∀ x : ℝ, (2 : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * x * (m : ℝ) ^ 6 =
      2 ^ 8 * 729 * (Cbox8 : ℝ) * h ^ 16 * x := by
    intro x
    rw [show (2 : ℝ) ^ 8 * (729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * x * (m : ℝ) ^ 6 =
      (2 : ℝ) ^ 8 * x * ((729 * (Cbox8 : ℝ) * h ^ 16 / (m : ℝ) ^ 6) * (m : ℝ) ^ 6) by ring,
      div_mul_cancel₀ _ hm6.ne']
    ring
  have := mul_le_mul_of_nonneg_right h1 hm6.le
  rw [key] at this
  exact this

end Chirp

end GwExponent.Algebra
