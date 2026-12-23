-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.TreeMarkovSets
import GwExponent.Algebra.TreeStep
import GwExponent.Algebra.TreeLambda
import GwExponent.Algebra.SpineONZ

/-!
# Abstract Thm B (package `TreeCore`, TREE Thm B with the circuit as a black box: Lean target 2 of TREE sect. 7)

Generic labels (`∑ μ² ≤ h²`, frame bound `C0 h^{2ℓ}` for `ℓ ≥ 8`), size-indexed generator families `G k` (node spaces
`V_k = span G k`, dimension `≤ s`) with a split system (S) of constant `N_s ≥ 1` on `[k_L, jhi]`, `b ≥ 8`,
`H ≥ 1` with `h^f ≤ H √(f!)` for `f < k_L`, `0 < ε ≤ 1`. There is ONE label set `E` with
`|E| ≤ |Θ| (7 jhi + k_L) s N_s² C0 / τ` (`τ = treeTau b jhi N_s H ε`) such that off `E`, for every degree
`8 ≤ j ≤ jhi` and every `x ∈ V_j`: `|⟨x, μ_θ^{⊗j}⟩| ≤ ε √(j!) ‖x‖`.

Proof plan. `choose ψ hψ hA hB using fun k => onz_exists (G k)` (SpineONZ; `hA`/`hB` give `hGψ`/`hψG`).
`tree_markov_sets` with `τ` (`treeTau_pos`). Fix `θ ∉ E`, `Φ k := phiK ψ (μ θ) k` (`≥ 0`).
Leaves: `betaSq ≤ τ h^{2k}` ⇒ `Φ_k ≤ √τ h^k / √(k!) ≤ √τ H` (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `hH`).
Steps: `split_step` with `hh := h`, then each coefficient `h^f/√(f!) ≤ H` (`f ≤ b + 6 < k_L`, `f < b < k_L`) and
`Finset.sum_le_sum`, `mul_le_mul` with `Φ ≥ 0`. `lambda_induction` gives `Φ_j ≤ ε`; `resp_le_beta` (`x ∈ span ψ j` by
`inSpanG_trans`) and `√betaSq = Φ_j √(j!)` conclude.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- `√(k!) > 0`. -/
private lemma sqrt_fact_pos (k : ℕ) : 0 < Real.sqrt (k.factorial : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)

/-- Division by `√(f!)` turns the size bound `h^f ≤ H √(f!)` into `h^f / √(f!) ≤ H`. -/
private lemma div_sqrt_fact_le {h H : ℝ} {f : ℕ} (hf : h ^ f ≤ H * Real.sqrt (f.factorial : ℝ)) :
    h ^ f / Real.sqrt (f.factorial : ℝ) ≤ H :=
  (div_le_iff₀ (sqrt_fact_pos f)).mpr hf

theorem tree_core (μ : Θ → ι → ℝ) {h C0 : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2) (hC0 : 0 ≤ C0)
    (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ)))
    {Ns H eps : ℝ} {s b jhi : ℕ} (hb : 8 ≤ b) (hj : 8 ≤ jhi) (hNs : 1 ≤ Ns) (hH1 : 1 ≤ H)
    (hH : ∀ f, f < kLeaf b → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ)) (he0 : 0 < eps) (he1 : eps ≤ 1)
    (G : (k : ℕ) → Fin s → (Fin k → ι) → ℝ) {D1 : (k : ℕ) → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    {D2 : (k : ℕ) → ℕ → ℕ → (((Fin k → ι) → ℝ) →ₗ[ℝ] ((Fin k → ι) → ℝ))}
    (hS : SplitSys G b jhi Ns D1 D2) :
    ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ * ((7 * jhi + kLeaf b) * s * Ns ^ 2 * C0 / treeTau b jhi Ns H eps) ∧
      ∀ θ ∉ E, ∀ j ∈ Icc 8 jhi, ∀ x : (Fin j → ι) → ℝ, InSpanG (G j) x →
        |tEval x (μ θ)| ≤ eps * Real.sqrt (j.factorial : ℝ) * Real.sqrt (tNormSq x) := by
  choose ψ hψ hA hB using fun k => onz_exists (G k)
  have hGψ : ∀ k g, InSpanG (ψ k) (G k g) := fun k g => by
    obtain ⟨A, hA'⟩ := hA k
    exact ⟨A g, fun w => hA' g w⟩
  have hψG : ∀ k a, InSpanG (G k) (ψ k a) := fun k a => by
    obtain ⟨B, hB'⟩ := hB k
    exact ⟨B a, fun w => hB' a w⟩
  have hτ : 0 < treeTau b jhi Ns H eps :=
    treeTau_pos (by omega) (by omega) (by linarith) (by linarith) he0
  obtain ⟨E, hEcard, hE⟩ := tree_markov_sets μ hh hC0 hτ hF hb hNs hS ψ hψ hψG
  refine ⟨E, hEcard, fun θ hθ j hj x hx => ?_⟩
  rw [mem_Icc] at hj
  obtain ⟨hE1, hE2⟩ := hE θ hθ
  have hNs0 : 0 ≤ Ns := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hΦ0 : ∀ k, 0 ≤ phiK ψ (μ θ) k := fun k =>
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- leaves: `Φ_k ≤ √τ H`
  have hleaf : ∀ k, 8 ≤ k → k < kLeaf b →
      phiK ψ (μ θ) k ≤ Real.sqrt (treeTau b jhi Ns H eps) * H := by
    intro k hk8 hkL
    have hsq : Real.sqrt (treeTau b jhi Ns H eps * h ^ (2 * k)) =
        Real.sqrt (treeTau b jhi Ns H eps) * h ^ k := by
      rw [Real.sqrt_mul hτ.le, show h ^ (2 * k) = (h ^ k) ^ 2 by rw [mul_comm, pow_mul],
        Real.sqrt_sq (pow_nonneg hh.le k)]
    have hb' : Real.sqrt (betaSq (ψ k) (μ θ)) ≤ Real.sqrt (treeTau b jhi Ns H eps) * h ^ k :=
      (Real.sqrt_le_sqrt (hE1 k hk8 hkL)).trans (le_of_eq hsq)
    calc phiK ψ (μ θ) k
        = Real.sqrt (betaSq (ψ k) (μ θ)) / Real.sqrt (k.factorial : ℝ) := rfl
      _ ≤ Real.sqrt (treeTau b jhi Ns H eps) * h ^ k / Real.sqrt (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right hb' (sqrt_fact_pos k).le
      _ = Real.sqrt (treeTau b jhi Ns H eps) * (h ^ k / Real.sqrt (k.factorial : ℝ)) := by ring
      _ ≤ Real.sqrt (treeTau b jhi Ns H eps) * H :=
          mul_le_mul_of_nonneg_left (div_sqrt_fact_le (hH k hkL)) (Real.sqrt_nonneg _)
  -- split recursion with the coefficients bounded by `√τ H` and `N_s H`
  have hstep : ∀ k, kLeaf b ≤ k → k ≤ j →
      phiK ψ (μ θ) k ≤
        ∑ f ∈ Icc b (b + 6), Real.sqrt (treeTau b jhi Ns H eps) * H * phiK ψ (μ θ) (k - f) +
        ∑ f ∈ range b, ∑ k1 ∈ Icc 8 (k - f - 8),
          Ns * H * (phiK ψ (μ θ) k1 * phiK ψ (μ θ) (k - f - k1)) := by
    intro k hk hkj
    have hsplit := split_step hS hk (le_trans hkj hj.2) hψ hGψ hψG hh.le (hμ θ) hτ.le hNs0
      (fun f hf => hE2 k hk (le_trans hkj hj.2) f hf)
    refine hsplit.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun f hf => ?_
      have hf' : f < kLeaf b := by
        rw [mem_Icc] at hf
        unfold kLeaf
        omega
      have hc : Real.sqrt (treeTau b jhi Ns H eps) * h ^ f / Real.sqrt (f.factorial : ℝ) ≤
          Real.sqrt (treeTau b jhi Ns H eps) * H := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_sqrt_fact_le (hH f hf')) (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_right hc (hΦ0 _)
    · refine Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun k1 _ => ?_
      have hf' : f < kLeaf b := by
        rw [mem_range] at hf
        unfold kLeaf
        omega
      have hc : Ns * h ^ f / Real.sqrt (f.factorial : ℝ) ≤ Ns * H := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_sqrt_fact_le (hH f hf')) hNs0
      exact mul_le_mul_of_nonneg_right hc (mul_nonneg (hΦ0 _) (hΦ0 _))
  have hPhi : phiK ψ (μ θ) j ≤ eps :=
    lambda_induction hb hj.1 hj.2 hNs hH1 he0 he1 (phiK ψ (μ θ)) hΦ0 hleaf hstep
  -- response bound on the span of `ψ j`
  have hx' : InSpanG (ψ j) x := inSpanG_trans (hGψ j) hx
  have hr := resp_le_beta (hψ j) hx' (μ θ)
  have hsb : Real.sqrt (betaSq (ψ j) (μ θ)) = phiK ψ (μ θ) j * Real.sqrt (j.factorial : ℝ) := by
    unfold phiK
    rw [div_mul_cancel₀ _ (sqrt_fact_pos j).ne']
  rw [hsb] at hr
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hPhi (Real.sqrt_nonneg (j.factorial : ℝ)))
    (Real.sqrt_nonneg (tNormSq x))
  linarith

end GwExponent.Algebra
