-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtUnif
import GwExponent.Algebra.AdtPrefix
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.SpineTau

/-!
# The mid-degree exceptional set of a whole circuit (package `AdtMid`, ADT Lemma 3.2 + Thm 3.3 mid part)

Source: `ADT.md` Lemma 3.2 and the "Mid part" of the proof of Thm 3.3.

Statement (`mid_unif`). `0 < h, τ, N`, `24 ≤ j0 ≤ jhi`, a gate list `gs` (the final circuit). There is `E` with
`|E| ≤ |Θ| |gs| κ_mid` (`kappaMid C0 τ N h j0 jhi`) such that for every `θ ∉ E` and every node `o` of every **prefix**
`gs₀` of `gs` whose function `f = cubeFn ⟨gs₀, o⟩` has, for `j0 ≤ j ≤ jhi`, its Walsh tensor `walshT f j` in the own
spaces of `⟨gs₀, o⟩` at cost `≤ N √(j!) sd(f)`: `|∑_{j0 ≤ j ≤ jhi} f_j(μ_θ)| ≤ (τ/2) sd(f)`.

Proof plan (`W = jhi - j0 + 1 > 0`, `τ_j = tauJ (4τ) W N h j (dSp j) > 0` by `tauJ_pos`).
* For each `j ∈ Icc j0 jhi`: `own_level_unif μ … (τ_j) gs (j ≥ 24)` gives `E j`. `E = (Icc j0 jhi).biUnion E`;
  `|E| ≤ ∑_j |Θ| spineMass j d_j |gs| C0 τ_j = |Θ| |gs| κ_mid` (`spineMass` is linear in `s`: `unfold spineMass kappaMid`,
  `Finset.mul_sum`, `ring`).
* Off `E`, for `j ∈ Icc j0 jhi`: `ownDecomp_append` moves the decomposition of `⟨gs₀, o⟩` into `⟨gs, o⟩`
  (`gs₀ ++ gs' = gs`); `own_level_unif` gives `|tEval (walshT f j) (μ θ)| ≤ N √(j!) σ h^j √τ_j^d`;
  `nu_tEval_walshT : tEval (walshT f j) y = j! · degPart f j y`; `tauJ_bound (c = 4τ) (dSp_spec).1`:
  `N h^j √τ_j^d ≤ 4τ √(j!)/(8W)`. So `|f_j(μ_θ)| ≤ τ σ / (2W)` (`Real.sq_sqrt`, `j! = √(j!)²`, `div_le_iff₀`).
* Sum over the `W` degrees: `Finset.abs_sum_le_sum_abs`, `Finset.sum_le_card_nsmul`, `Nat.card_Icc`
  (`(jhi + 1 - j0 : ℕ) = W` as a real since `j0 ≤ jhi`, `Nat.cast_sub`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- Per-degree bound: if the degree-`j` Walsh tensor of `f` evaluates at `y` to at most `B`, then the degree-`j`
part `f_j(y)` is at most `B / j!` in absolute value (`nu_tEval_walshT : tEval (walshT f j) y = j! · f_j(y)`). -/
private lemma abs_degPart_le_of_tEval (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) {B : ℝ}
    (hb : |tEval (walshT f j) y| ≤ B) : (j.factorial : ℝ) * |degPart f j y| ≤ B := by
  have hf : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  rw [nu_tEval_walshT, abs_mul, abs_of_nonneg hf] at hb
  exact hb

/-- Mid-degree bound for one degree `j` of one node: with `X = N h^j T ≤ 4τ √(j!) / (8W)` (the `tauJ_bound`
consequence), the own-space bound `|tEval (walshT f j) μ_θ| ≤ (N √(j!) σ) h^j T` (`σ = √nullVar f`) gives
`|f_j(μ_θ)| ≤ τ σ / (2W)`. -/
private lemma mid_deg_bound (f : (ι → Bool) → ℝ) (j : ℕ) (y : ι → ℝ) {N h τ W T : ℝ}
    (hX : N * h ^ j * T ≤ 4 * τ * Real.sqrt (j.factorial : ℝ) / (8 * W))
    (hb : |tEval (walshT f j) y| ≤ N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f) * h ^ j * T) :
    |degPart f j y| ≤ τ * Real.sqrt (nullVar f) / (2 * W) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hs : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt hf.le
  have hs0 : 0 ≤ Real.sqrt (j.factorial : ℝ) := Real.sqrt_nonneg _
  have hσ : 0 ≤ Real.sqrt (nullVar f) := Real.sqrt_nonneg _
  have hB : N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f) * h ^ j * T ≤
      Real.sqrt (nullVar f) * τ * (j.factorial : ℝ) / (2 * W) := by
    calc N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f) * h ^ j * T
        = (Real.sqrt (nullVar f) * Real.sqrt (j.factorial : ℝ)) * (N * h ^ j * T) := by ring
      _ ≤ (Real.sqrt (nullVar f) * Real.sqrt (j.factorial : ℝ)) *
            (4 * τ * Real.sqrt (j.factorial : ℝ) / (8 * W)) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hσ hs0)
      _ = Real.sqrt (nullVar f) * τ * (Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ)) / (2 * W) := by
          ring
      _ = Real.sqrt (nullVar f) * τ * (j.factorial : ℝ) / (2 * W) := by rw [hs]
  have key := abs_degPart_le_of_tEval f j y (hb.trans hB)
  refine le_of_mul_le_mul_left ?_ hf
  calc (j.factorial : ℝ) * |degPart f j y| ≤ _ := key
    _ = (j.factorial : ℝ) * (τ * Real.sqrt (nullVar f) / (2 * W)) := by ring

/-- **ADT Lemma 3.2 (whole window) and the mid part of Thm 3.3.** -/
theorem mid_unif (μ : Θ → ι → ℝ) {h C0 τ N : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hτ : 0 < τ) (hN : 0 < N)
    (gs : List (Gate ι)) {j0 jhi : ℕ} (hj0 : 24 ≤ j0) (hwin : j0 ≤ jhi) :
    ∃ E : Finset Θ, (E.card : ℝ) ≤ Fintype.card Θ * (gs.length * kappaMid C0 τ N h j0 jhi) ∧
      ∀ θ ∉ E, ∀ (gs₀ gs' : List (Gate ι)) (o : Opd ι), gs₀ ++ gs' = gs →
        (∀ j ∈ Icc j0 jhi, OwnDecomp (⟨gs₀, o⟩ : Circuit ι) j (dSp j) (walshT (cubeFn ⟨gs₀, o⟩) j)
          (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)))) →
        |∑ j ∈ Icc j0 jhi, degPart (cubeFn ⟨gs₀, o⟩) j (μ θ)| ≤
          τ / 2 * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) := by
  have hWpos : (0 : ℝ) < (jhi : ℝ) - j0 + 1 := by
    have : (j0 : ℝ) ≤ jhi := by exact_mod_cast hwin
    linarith
  have hcard : ((Icc j0 jhi).card : ℝ) = (jhi : ℝ) - j0 + 1 := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega : j0 ≤ jhi + 1)]
    push_cast
    ring
  -- one label set per degree `j` of the window, from `own_level_unif` at the level `τ_j`
  have hloc : ∀ j ∈ Icc j0 jhi, ∃ E : Finset Θ,
      (E.card : ℝ) ≤ Fintype.card Θ * (gs.length * spineMass j (dSp j) 1 C0
        (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j))) ∧
      ∀ θ ∉ E, ∀ (o : Opd ι) (P : (Fin j → ι) → ℝ) (N' : ℝ),
        OwnDecomp (⟨gs, o⟩ : Circuit ι) j (dSp j) P N' →
          |tEval P (μ θ)| ≤ N' * h ^ j * Real.sqrt (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j)) ^ dSp j := by
    intro j hj
    have hj24 : 24 ≤ j := le_trans hj0 (Finset.mem_Icc.1 hj).1
    obtain ⟨E, hcrd, hoff⟩ := own_level_unif μ hh hμ hC0 hF
      (tauJ_pos (by linarith : (0 : ℝ) < 4 * τ) hWpos hN hh j (dSp j)) gs hj24
    refine ⟨E, ?_, hoff⟩
    have hsm : spineMass j (dSp j) gs.length C0 (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j)) =
        gs.length * spineMass j (dSp j) 1 C0 (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j)) := by
      simp only [spineMass, Nat.cast_one]
      ring
    rw [hsm] at hcrd
    exact hcrd
  choose! Ej hEj using hloc
  refine ⟨(Icc j0 jhi).biUnion Ej, ?_, ?_⟩
  · have h1 : ((Icc j0 jhi).biUnion Ej).card ≤ ∑ j ∈ Icc j0 jhi, (Ej j).card := Finset.card_biUnion_le
    have h2 : (((Icc j0 jhi).biUnion Ej).card : ℝ) ≤ ∑ j ∈ Icc j0 jhi, ((Ej j).card : ℝ) := by
      exact_mod_cast h1
    calc (((Icc j0 jhi).biUnion Ej).card : ℝ) ≤ ∑ j ∈ Icc j0 jhi, ((Ej j).card : ℝ) := h2
      _ ≤ ∑ j ∈ Icc j0 jhi, (Fintype.card Θ : ℝ) * (gs.length * spineMass j (dSp j) 1 C0
            (tauJ (4 * τ) ((jhi : ℝ) - j0 + 1) N h j (dSp j))) :=
          Finset.sum_le_sum (fun j hj => (hEj j hj).1)
      _ = (Fintype.card Θ : ℝ) * (gs.length * kappaMid C0 τ N h j0 jhi) := by
          unfold kappaMid
          rw [Finset.mul_sum, Finset.mul_sum]
  · intro θ hθ gs₀ gs' o hsplit hyp
    have hθj : ∀ j ∈ Icc j0 jhi, θ ∉ Ej j := fun j hj h => hθ (Finset.mem_biUnion.2 ⟨j, hj, h⟩)
    -- the degree-`j` part of each prefix node is small off the exceptional set
    have hdeg : ∀ j ∈ Icc j0 jhi, |degPart (cubeFn ⟨gs₀, o⟩) j (μ θ)| ≤
        τ * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) / (2 * ((jhi : ℝ) - j0 + 1)) := by
      intro j hj
      have hj24 : 24 ≤ j := le_trans hj0 (Finset.mem_Icc.1 hj).1
      have h1 := ownDecomp_append gs₀ gs' o o (hyp j hj)
      rw [hsplit] at h1
      have hb := (hEj j hj).2 θ (hθj j hj) o _ _ h1
      have hX := tauJ_bound (j := j) (d := dSp j) (by linarith : (0 : ℝ) < 4 * τ) hWpos hN hh
        (dSp_spec hj24).1
      exact mid_deg_bound _ j _ hX hb
    calc |∑ j ∈ Icc j0 jhi, degPart (cubeFn ⟨gs₀, o⟩) j (μ θ)|
        ≤ ∑ j ∈ Icc j0 jhi, |degPart (cubeFn ⟨gs₀, o⟩) j (μ θ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Icc j0 jhi, τ * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) / (2 * ((jhi : ℝ) - j0 + 1)) :=
          Finset.sum_le_sum hdeg
      _ = ((Icc j0 jhi).card : ℝ) * (τ * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) / (2 * ((jhi : ℝ) - j0 + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((jhi : ℝ) - j0 + 1) * (τ * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) / (2 * ((jhi : ℝ) - j0 + 1))) := by
          rw [hcard]
      _ = τ / 2 * Real.sqrt (nullVar (cubeFn ⟨gs₀, o⟩)) := by
          field_simp

end GwExponent.Algebra
