-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrameJ

/-!
# Lemma 1.4 for the chirp, from the box count of ORDERED.md sect. 1 (package `ChirpFrame`)

The chirp is the phase ensemble with `v_l = (t_l, t_l², t_l³)/16`, sides `(m, m², m³)`, `β = h/√n`.
Under `ChirpBoxCount8 C` (8-tuple torus box count `≤ C m¹⁸ = C n⁶`), for every `j ≥ 8`:
  `E_θ (∑_I c_I μ_{θ,I})² ≤ 729 C h^{2j} / m⁶ · ‖c‖²`  (`= 729 C h^{2j} n^{-2} ‖c‖²`).

Source: LOWER.md Lemma 1.4; ORDERED.md (1).

Proof plan.
1. `chirp_label_equiv`: build `e : Label m ≃ PLabel (chirpM m)` from the three coordinates
   (`Fin.cast` with `pow_one`, and `Fin.cons`-style construction of a function on `Fin 3`, or
   `Equiv.piFinSucc`/`Fin.consEquiv` with `Equiv.prodCongr`); check `cphase = 2π pdot (e θ) (chirpVec m l)`
   (`Fin.sum_univ_three`, `ring`).
2. `frameBound_equiv`: `eθ` is invariant under relabelling (`Equiv.sum_comp`, `Fintype.card_congr`).
3. `chirp_frame`: `frame_of_boxCount` with `L = Fin (m³)`, `B = C m¹⁸`, `β = h/√(m³)`:
   `729 · C m¹⁸ · (m³)^{j-8} · (h²/m³)^j = 729 C h^{2j}/m⁶` (`Real.sq_sqrt`, `pow_sub₀`, `field_simp`, `ring`).
   `CIdx m = Fin (m^3) × Fin 2` is the letter type `L × Fin 2` of `phaseMean`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Coordinates of a chirp label as a value of the `d`-th digit, bounded by `chirpM m d`. -/
private theorem chirp_digit_lt (m : ℕ) (θ : Label m) (d : Fin 3) :
    (![θ.1.val, θ.2.1.val, θ.2.2.val] : Fin 3 → ℕ) d < chirpM m d := by
  fin_cases d
  · simp [chirpM]
  · simp [chirpM]
  · simp [chirpM]

/-- The chirp label `(i, j, k)` as an element of the pi type `PLabel (chirpM m)`. -/
private def chirpToP (m : ℕ) (θ : Label m) : PLabel (chirpM m) :=
  fun d => ⟨(![θ.1.val, θ.2.1.val, θ.2.2.val] : Fin 3 → ℕ) d, chirp_digit_lt m θ d⟩

/-- Inverse of `chirpToP`: read the three digits back into `Fin m × Fin (m²) × Fin (m³)`. -/
private def chirpOfP (m : ℕ) (p : PLabel (chirpM m)) : Label m :=
  (⟨(p 0).val, by simpa [chirpM] using (p 0).isLt⟩,
   ⟨(p 1).val, by simpa [chirpM] using (p 1).isLt⟩,
   ⟨(p 2).val, by simpa [chirpM] using (p 2).isLt⟩)

/-- Relabelling of the chirp labels by the three digits `(i, j, k) ↦ (i, j, k)`, a bijection. -/
private def chirpEquiv (m : ℕ) : Label m ≃ PLabel (chirpM m) where
  toFun := chirpToP m
  invFun := chirpOfP m
  left_inv := fun θ => by
    obtain ⟨a, b, c⟩ := θ
    rfl
  right_inv := fun p => by
    funext d
    fin_cases d <;> rfl

/-- The three-frequency phase of the chirp: `pdot (chirpToP θ) (chirpVec l) = cphase θ l / (2π)`. -/
private theorem chirp_pdot (m : ℕ) (θ : Label m) (l : Fin (m ^ 3)) :
    2 * Real.pi * pdot (chirpToP m θ) (chirpVec m l) = cphase m θ l := by
  simp only [pdot, chirpVec, chirpToP, cphase, Fin.sum_univ_three]
  norm_num
  ring

theorem chirp_label_equiv (m : ℕ) :
    ∃ e : Label m ≃ PLabel (chirpM m), ∀ (h : ℝ) (θ : Label m) (i : CIdx m),
      chirpMean m h θ i = phaseMean (h / Real.sqrt ((m : ℝ) ^ 3)) (chirpVec m) (e θ) i := by
  refine ⟨chirpEquiv m, fun h θ i => ?_⟩
  unfold chirpMean phaseMean
  have hp : 2 * Real.pi * pdot (chirpEquiv m θ) (chirpVec m i.1) = cphase m θ i.1 :=
    chirp_pdot m θ i.1
  rw [hp]

theorem frameBound_equiv {ι : Type*} [Fintype ι] {Θ Θ' : Type*} [Fintype Θ] [Fintype Θ']
    (e : Θ ≃ Θ') (μ' : Θ' → ι → ℝ) {j : ℕ} {K : ℝ} (h : FrameBound μ' j K) :
    FrameBound (fun θ => μ' (e θ)) j K := by
  unfold FrameBound at h ⊢
  intro c
  have hc := h c
  have key : ∑ θ, (∑ w : Fin j → ι, c w * ∏ t, μ' (e θ) (w t)) ^ 2
      = ∑ θ', (∑ w : Fin j → ι, c w * ∏ t, μ' θ' (w t)) ^ 2 :=
    Equiv.sum_comp e (fun θ' => (∑ w : Fin j → ι, c w * ∏ t, μ' θ' (w t)) ^ 2)
  simp only [eθ] at hc ⊢
  rw [key, Fintype.card_congr e]
  exact hc

theorem chirp_frame {C : ℝ} (hC : ChirpBoxCount8 C) (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (j : ℕ) (hj : 8 ≤ j) :
    FrameBound (chirpMean m h) j (729 * C * h ^ (2 * j) / (m : ℝ) ^ 6) := by
  obtain ⟨e, he⟩ := chirp_label_equiv m
  have hB := hC m hm
  have hM : ∀ d, 1 ≤ chirpM m d := fun d => Nat.one_le_pow _ _ hm
  have hF := frameBound_equiv e (phaseMean (h / Real.sqrt ((m : ℝ) ^ 3)) (chirpVec m))
    (frame_of_boxCount (chirpM m) hM (chirpVec m) (h / Real.sqrt ((m : ℝ) ^ 3)) hB j hj)
  have hfun : (fun θ => phaseMean (h / Real.sqrt ((m : ℝ) ^ 3)) (chirpVec m) (e θ)) = chirpMean m h :=
    funext fun θ => funext fun i => (he h θ i).symm
  rw [hfun] at hF
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
  have hpow : ∀ n : ℕ, (Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * n) = ((m : ℝ) ^ 3) ^ n := by
    intro n
    rw [pow_mul, Real.sq_sqrt hx]
  have hK : 729 * (C * (m : ℝ) ^ 18) * ((Fintype.card (Fin (m ^ 3)) : ℕ) : ℝ) ^ (j - 8)
      * (h / Real.sqrt ((m : ℝ) ^ 3)) ^ (2 * j) = 729 * C * h ^ (2 * j) / (m : ℝ) ^ 6 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Fintype.card_fin, Nat.add_sub_cancel_left, div_pow, hpow]
    push_cast
    rw [pow_add]
    field_simp
  rw [hK] at hF
  exact hF

end GwExponent.Algebra
