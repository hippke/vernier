-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# Ta package `TaMinkowski`: Minkowski inequality for root-mean-square phase errors

* `ta_cs_weighted`: weighted Cauchy-Schwarz on one finite set, `(Σ u Y Z)² ≤ (Σ u Y²)(Σ u Z²)` for `u ≥ 0`.
* `ta_ms_add1`: one finite set, weights `u ≥ 0`: `Σ u Y² ≤ a²`, `Σ u Z² ≤ b²`, `a, b ≥ 0` ⟹ `Σ u (Y+Z)² ≤ (a+b)²`.
* `ta_ms_add_core` (= `TaMain.ta_ms_add`): the same for `msPhase` (double sum over groups and samples, centred at
  `cY g`, `cZ g`, and the sum pattern centred at `cY g + cZ g`).

## Proof plan
* `ta_cs_weighted`: `Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(u i) * Y i) (fun i => √(u i) * Z i)` and
  `Real.mul_self_sqrt (hu i hi)` (rewrite `(√u Y)(√u Z) = u Y Z`, `(√u Y)² = u Y²` with `Finset.sum_congr`,
  `mul_pow`, `Real.sq_sqrt`). Alternative without square roots: the discriminant argument
  `0 ≤ Σ u (r Y - Z)²` for all `r` (quadratic in `r` nonnegative ⟹ discriminant `≤ 0`), e.g. `nlinarith` with the
  choice `r = C/A` when `A > 0`, and `C = 0` when `A = 0` (then every `u Y² = 0`, so `u Y = 0`... longer; prefer the
  Mathlib lemma).
* `ta_ms_add1`: `A := Σ u Y²`, `B := Σ u Z²`, `C := Σ u Y Z`. Expand `Σ u (Y+Z)² = A + 2C + B`
  (`Finset.sum_congr` + `ring`, `Finset.sum_add_distrib`, `Finset.mul_sum`). From `C² ≤ A B ≤ a² b²`
  (`mul_le_mul` with `A,B ≥ 0` from `Finset.sum_nonneg`) get `C ≤ a b` (`abs_le_of_sq_le_sq'` or
  `pow_le_pow_left₀`-contrapositive: `nlinarith [sq_nonneg (C - a*b), mul_nonneg ha hb]`; cleanly:
  `Real.sqrt_le_sqrt` on `C² ≤ (ab)²`, `Real.sqrt_sq_eq_abs`, `le_abs_self`). Then `A + 2C + B ≤ a² + 2ab + b²`.
* `ta_ms_add_core`: flatten the double sum into one sum over `G.sigma s` with weights `u ⟨g,i⟩ = v g * w g i`:
  `msPhase G s v w X c = Σ x ∈ G.sigma s, (v x.1 * w x.1 x.2) * (X x.1 x.2 - c x.1)²` by `Finset.mul_sum` and
  `Finset.sum_sigma` (`(Finset.sum_sigma G s f).symm`), `mul_assoc`. Apply `ta_ms_add1` with `Y' x = Y - cY`,
  `Z' x = Z - cZ` (note `(Y + Z) - (cY + cZ) = (Y - cY) + (Z - cZ)` by `ring`) and `u ≥ 0` from `hw.1`, `hw.2.2.1`
  (`Finset.mem_sigma`).
-/

open Real Finset

namespace GwPaper.Ct

variable {γ ι : Type*}

theorem ta_cs_weighted (s : Finset ι) (u Y Z : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i * Y i * Z i) ^ 2 ≤ (∑ i ∈ s, u i * Y i ^ 2) * (∑ i ∈ s, u i * Z i ^ 2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun i => u i * Y i ^ 2)
    (g := fun i => u i * Z i ^ 2) (r := fun i => u i * Y i * Z i) ?_ ?_ ?_
  · intro i hi
    exact mul_nonneg (hu i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hu i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem ta_ms_add1 (s : Finset ι) (u Y Z : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : ∑ i ∈ s, u i * Y i ^ 2 ≤ a ^ 2) (hZ : ∑ i ∈ s, u i * Z i ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, u i * (Y i + Z i) ^ 2 ≤ (a + b) ^ 2 := by
  have hexp : ∑ i ∈ s, u i * (Y i + Z i) ^ 2
      = (∑ i ∈ s, u i * Y i ^ 2) + 2 * (∑ i ∈ s, u i * Y i * Z i) + ∑ i ∈ s, u i * Z i ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => show u i * (Y i + Z i) ^ 2
        = u i * Y i ^ 2 + 2 * (u i * Y i * Z i) + u i * Z i ^ 2 by ring),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hA : 0 ≤ ∑ i ∈ s, u i * Y i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
  have hB : 0 ≤ ∑ i ∈ s, u i * Z i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
  have hC2 : (∑ i ∈ s, u i * Y i * Z i) ^ 2 ≤ (a * b) ^ 2 := by
    have h1 := ta_cs_weighted s u Y Z hu
    have h2 : (∑ i ∈ s, u i * Y i ^ 2) * (∑ i ∈ s, u i * Z i ^ 2) ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul hY hZ hB (sq_nonneg a)
    rw [mul_pow]
    linarith
  have hC : ∑ i ∈ s, u i * Y i * Z i ≤ a * b := by
    nlinarith [mul_nonneg ha hb]
  rw [hexp]
  nlinarith [hC, hY, hZ]

theorem ta_ms_add_core (G : Finset γ) (s : γ → Finset ι) (v : γ → ℝ) (w : γ → ι → ℝ) (hw : IsWeights G s v w)
    (Y Z : γ → ι → ℝ) (cY cZ : γ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hY : msPhase G s v w Y cY ≤ a ^ 2) (hZ : msPhase G s v w Z cZ ≤ b ^ 2) :
    msPhase G s v w (fun g i => Y g i + Z g i) (fun g => cY g + cZ g) ≤ (a + b) ^ 2 := by
  have key : ∀ (X : γ → ι → ℝ) (c : γ → ℝ), msPhase G s v w X c
      = ∑ x ∈ G.sigma s, (v x.1 * w x.1 x.2) * (X x.1 x.2 - c x.1) ^ 2 := by
    intro X c
    unfold msPhase
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    ring
  obtain ⟨hv, _, hw0, _⟩ := hw
  have hu : ∀ x ∈ G.sigma s, 0 ≤ (fun x : (Σ _ : γ, ι) => v x.1 * w x.1 x.2) x := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    exact mul_nonneg (hv x.1 hx.1) (hw0 x.1 hx.1 x.2 hx.2)
  have hY' : ∑ x ∈ G.sigma s, (fun x : (Σ _ : γ, ι) => v x.1 * w x.1 x.2) x
      * (fun x : (Σ _ : γ, ι) => Y x.1 x.2 - cY x.1) x ^ 2 ≤ a ^ 2 := by
    have h := hY
    rw [key Y cY] at h
    exact h
  have hZ' : ∑ x ∈ G.sigma s, (fun x : (Σ _ : γ, ι) => v x.1 * w x.1 x.2) x
      * (fun x : (Σ _ : γ, ι) => Z x.1 x.2 - cZ x.1) x ^ 2 ≤ b ^ 2 := by
    have h := hZ
    rw [key Z cZ] at h
    exact h
  have main := ta_ms_add1 (G.sigma s) (fun x : (Σ _ : γ, ι) => v x.1 * w x.1 x.2)
    (fun x : (Σ _ : γ, ι) => Y x.1 x.2 - cY x.1) (fun x : (Σ _ : γ, ι) => Z x.1 x.2 - cZ x.1)
    hu a b ha hb hY' hZ'
  rw [key]
  refine le_trans (le_of_eq ?_) main
  apply Finset.sum_congr rfl
  intro x _
  ring

end GwPaper.Ct
