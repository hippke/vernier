-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CCSCS
import GwExponent.Algebra.Unconditional

/-!
# The 16th-moment frame bound (F) from the frame bound at word length 8 (package `CCSFrame16`)

* `frame16_of_frame8`: `FrameBound μ 8 K` implies, for every `θ*`,
  `∑_θ ⟨μ_θ*, μ_θ⟩^16 ≤ K · card Θ · ⟨μ_θ*, μ_θ*⟩^8`.
* `chirp_frame16`: for the chirp (`m ≥ 1`, any `h`): `∑_θ ⟨μ_θ*, μ_θ⟩^16 ≤ C_F (h²)^16`, `C_F = 729 · Cbox8`
  (no hypothesis left: `chirp_frame_uncond` at `j = 8`).

Source: CCSPREAD.md sect. 2, "(F) for the chirp".

Proof plan.
* `frame16_of_frame8`: apply `hK` to the coefficients `c w = ∏_{t<8} μ_θ*(w t)` (`w : Fin 8 → ι`).
  Key identity (both sides): `∑_w ∏_t f(w t) g(w t) = (∑_i f i g i)^8`: `Finset.prod_univ_sum` (with
  `Fintype.piFinset_univ`) gives `∏_{t : Fin 8} ∑_i f i g i = ∑_w ∏_t f (w t) g (w t)`, `Finset.prod_const`,
  `card_univ`, `Fintype.card_fin`; `Finset.prod_mul_distrib` to split `c w · ∏_t μ_θ(w t)`.
  So the frame sum is `eθ (fun θ => (ovl (μ θ*) (μ θ))^8 ^ 2) ≤ K · ovl (μ θ*) (μ θ*)^8`
  (for `∑_w c w ^ 2`: `c w ^ 2 = ∏_t μ_θ*(w t) μ_θ*(w t)`, `Finset.prod_pow`/`sq`, `Finset.prod_mul_distrib`).
  Unfold `eθ`, multiply by `card Θ > 0` (`Fintype.card_pos` from the element `θ*`; `div_le_iff₀`), and
  `(x^8)^2 = x^16` (`← pow_mul`).
* `chirp_frame16`: `frame16_of_frame8 (chirp_frame_uncond m hm h 8 le_rfl)`; `card_label m`
  (`Fintype.card (Label m) = m^6`, cast `Nat.cast_pow`); `ovl (μ θ*) (μ θ*) = h^2` (`chirp_normSq`, `ovl`, `sq`);
  then `729 Cbox8 h^16 / m^6 · m^6 · (h^2)^8 = 729 Cbox8 (h^2)^16` (`field_simp` with `(m:ℝ)^6 ≠ 0`, `ring`);
  unfold `CF`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] {Θ : Type*} [Fintype Θ]

/-- Product-sum identity: `∑_{w : Fin n → ι} ∏_t F (w t) = (∑_i F i)^n`. -/
private lemma sum_prod_fun_eq_pow (n : ℕ) (F : ι → ℝ) :
    ∑ w : Fin n → ι, ∏ t, F (w t) = (∑ i, F i) ^ n := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
    (fun (_ : Fin n) (i : ι) => F i)
  simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Frame bound at word length 8 gives the 16th-moment bound at a single point `θs`. -/
theorem frame16_of_frame8 (μ : Θ → ι → ℝ) {K : ℝ} (hK : FrameBound μ 8 K) (θs : Θ) :
    ∑ θ, ovl (μ θs) (μ θ) ^ 16 ≤ K * (Fintype.card Θ : ℝ) * ovl (μ θs) (μ θs) ^ 8 := by
  have hcard : (0 : ℝ) < (Fintype.card Θ : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨θs⟩)
  have h1 : ∀ θ, (∑ w : Fin 8 → ι, (∏ t, μ θs (w t)) * ∏ t, μ θ (w t)) ^ 2
      = ovl (μ θs) (μ θ) ^ 16 := by
    intro θ
    have e : ∑ w : Fin 8 → ι, (∏ t, μ θs (w t)) * ∏ t, μ θ (w t)
        = ovl (μ θs) (μ θ) ^ 8 := by
      simp only [← Finset.prod_mul_distrib]
      rw [sum_prod_fun_eq_pow 8 (fun i => μ θs i * μ θ i)]
      rfl
    rw [e, ← pow_mul]
  have h2 : ∑ w : Fin 8 → ι, (∏ t, μ θs (w t)) ^ 2 = ovl (μ θs) (μ θs) ^ 8 := by
    simp only [← Finset.prod_pow]
    rw [sum_prod_fun_eq_pow 8 (fun i => μ θs i ^ 2)]
    simp only [ovl, sq]
  have hE := hK (fun w => ∏ t, μ θs (w t))
  simp only [h1, h2] at hE
  unfold eθ at hE
  rw [div_le_iff₀ hcard] at hE
  calc ∑ θ, ovl (μ θs) (μ θ) ^ 16 ≤ K * ovl (μ θs) (μ θs) ^ 8 * (Fintype.card Θ : ℝ) := hE
    _ = K * (Fintype.card Θ : ℝ) * ovl (μ θs) (μ θs) ^ 8 := by ring

/-- The chirp 16th-moment frame bound `C_F (h²)^16` for every `h` and `m ≥ 1`. -/
theorem chirp_frame16 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (θs : Label m) :
    ∑ θ, ovl (chirpMean m h θs) (chirpMean m h θ) ^ 16 ≤ CF * (h ^ 2) ^ 16 := by
  have hF := frame16_of_frame8 (chirpMean m h) (chirp_frame_uncond m hm h 8 le_rfl) θs
  have hn : ovl (chirpMean m h θs) (chirpMean m h θs) = h ^ 2 := by
    simpa [ovl, sq] using chirp_normSq m hm h θs
  rw [hn, card_label, Nat.cast_pow] at hF
  have hm0 : (m : ℝ) ^ 6 ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have e : 729 * (Cbox8 : ℝ) * h ^ (2 * 8) / (m : ℝ) ^ 6 * (m : ℝ) ^ 6 * (h ^ 2) ^ 8
      = CF * (h ^ 2) ^ 16 := by
    unfold CF
    field_simp
    ring
  linarith

end GwExponent.Algebra
