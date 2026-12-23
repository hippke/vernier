-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Inj
import GwExponent.Algebra.Box8JacBound
import GwExponent.Algebra.Box8CoV
import GwExponent.Algebra.Box8Cubes
import GwExponent.Algebra.Box8Lip

/-!
# Box8 (part C): the triple count (continuous core)

Difficulty: hard (assembly of measure-theoretic pieces).

Statement: let `P ⊂ ℝ³` be finite and `h`-separated (`0 < h ≤ 1`), with all coordinates in
`[-1/2, 1/2]`, every point in `ordReg ρ η` (`h ≤ ρ`, `h ≤ η`) and `G3 ε p ∈ box(c, w)` (`w ≥ 0`). Then
`|P| ≤ tripleBound h ρ η w = 8/h³ · ∏_d (w_d + 3(d+1)h/2) · 8/(3ρ²η)`.

Plan. Let `U = ⋃_{p ∈ P} cube3 h p` (measurable: `measurableSet_union_cubes`).
1. `vol U = |P| (h/2)³` (`volume_union_cubes`).
2. `U ⊆ {x | ordReg (ρ/2) (η/2) x}` (`ordReg_cube`), hence `U ⊆ {x | x0 < x2 < x1}` (`η > 0`) and
   `G3 ε` is injective on `U` (`G3_injOn`, `Set.InjOn.mono`).
3. `|det| ≥ 3 (ρ/2)² (η/2) = 3ρ²η/8` on `U` (`jac_lower`).
4. `G3 ε '' U ⊆ B⁺ :=` box with corner `c_d - 3(d+1)h/4`, widths `w_d + 3(d+1)h/2`
   (`Set.image_iUnion₂`, `G3_image_cube`), `vol B⁺ = ∏ ofReal(...)` (`volume_box3`).
5. `volume_le_of_det_ge` with `f' = G3deriv ε` (`(G3_hasFDerivAt ε x).hasFDerivWithinAt`):
   `ofReal (3ρ²η/8) · |P| · ofReal ((h/2)³) ≤ ∏ ofReal (w_d + 3(d+1)h/2)`.
6. Convert to `ℝ` (`ENNReal.toReal_mono` or `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`,
   `ENNReal.ofReal_prod_of_nonneg`, `ENNReal.ofReal_natCast`), then divide (`le_div_iff₀`):
   `|P| ≤ ∏(...) · 8/h³ · 8/(3ρ²η)`; unfold `tripleBound`, `field_simp`, `ring_nf`.
-/

namespace GwExponent.Algebra

open MeasureTheory

theorem triple_count (ε : Fin 3 → Bool) {h ρ η : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hρ : h ≤ ρ)
    (hη : h ≤ η) (c w : Fin 3 → ℝ) (hw : ∀ d, 0 ≤ w d) (P : Finset (Fin 3 → ℝ))
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ k, h ≤ |p k - q k|)
    (hbd : ∀ p ∈ P, ∀ k, |p k| ≤ 1 / 2)
    (hord : ∀ p ∈ P, ordReg ρ η p)
    (hbox : ∀ p ∈ P, inBox c w (G3 ε p)) :
    (P.card : ℝ) ≤ tripleBound h ρ η w := by
  -- positivity facts
  have hη0 : 0 < η := lt_of_lt_of_le hh hη
  have hρ0 : 0 < ρ := lt_of_lt_of_le hh hρ
  have hh2 : 0 < h / 2 := half_pos hh
  have hρ2 : 0 < ρ / 2 := half_pos hρ0
  have hη2 : 0 < η / 2 := half_pos hη0
  -- the union of the cubes: measurable, of volume |P| (h/2)^3, inside the ordered region
  have hmeas : MeasurableSet (⋃ p ∈ P, cube3 h p) := measurableSet_union_cubes h P
  have hUvol : volume (⋃ p ∈ P, cube3 h p) = (P.card : ENNReal) * ENNReal.ofReal ((h / 2) ^ 3) :=
    volume_union_cubes hh P hsep
  have hUord : ∀ x ∈ ⋃ p ∈ P, cube3 h p, ordReg (ρ / 2) (η / 2) x := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hpP, hxp⟩ := hx
    exact ordReg_cube hρ hη (hord p hpP) x hxp
  have hUord' : ∀ x ∈ ⋃ p ∈ P, cube3 h p, x 0 < x 2 ∧ x 2 < x 1 := by
    intro x hx
    obtain ⟨a, b, _⟩ := hUord x hx
    constructor <;> linarith
  -- the map G3 is injective, differentiable, with Jacobian bounded below
  have hsub : (⋃ p ∈ P, cube3 h p) ⊆ {x | x 0 < x 2 ∧ x 2 < x 1} := fun x hx => hUord' x hx
  have hinj : Set.InjOn (G3 ε) (⋃ p ∈ P, cube3 h p) :=
    Set.InjOn.mono hsub (G3_injOn ε)
  have hf' : ∀ x ∈ ⋃ p ∈ P, cube3 h p, HasFDerivWithinAt (G3 ε) (G3deriv ε x) (⋃ p ∈ P, cube3 h p) x :=
    fun x _ => (G3_hasFDerivAt ε x).hasFDerivWithinAt
  have hJ : ∀ x ∈ ⋃ p ∈ P, cube3 h p, 3 * (ρ / 2) ^ 2 * (η / 2) ≤ |(G3deriv ε x).det| :=
    fun x hx => jac_lower hρ2.le hη2.le ε x (hUord x hx)
  -- the image lies in the box B
  have hK : G3 ε '' (⋃ p ∈ P, cube3 h p) ⊆ Set.pi Set.univ fun d : Fin 3 =>
      Set.Ico (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4)
        (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4 + (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hpP, hxp⟩ := hx
    exact G3_image_cube ε hh.le hh1 (hbd p hpP) (hbox p hpP) (Set.mem_image_of_mem (G3 ε) hxp)
  have hB : volume (Set.pi Set.univ fun d : Fin 3 =>
      Set.Ico (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4)
        (c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4 + (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)))
      = ∏ d, ENNReal.ofReal (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2) :=
    volume_box3 (fun d : Fin 3 => c d - 3 * (((d : ℕ) : ℝ) + 1) * h / 4)
      (fun d : Fin 3 => w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)
  -- change of variables: the volume of the image is at least the Jacobian times the volume
  have hmain := volume_le_of_det_ge hmeas hf' hinj hJ hK
  rw [hUvol, hB] at hmain
  have hcoef : ∀ d : Fin 3, 0 ≤ 3 * (((d : ℕ) : ℝ) + 1) * h / 2 := fun d =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hh.le) (by norm_num)
  have hwpos : ∀ d ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2 :=
    fun d _ => add_nonneg (hw d) (hcoef d)
  rw [← ENNReal.ofReal_prod_of_nonneg hwpos] at hmain
  -- convert the inequality to the reals
  have hJ0 : 0 ≤ 3 * (ρ / 2) ^ 2 * (η / 2) := by positivity
  have hq0 : 0 ≤ (h / 2) ^ 3 := pow_nonneg hh2.le 3
  have hcard0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hlhs : ENNReal.ofReal (3 * (ρ / 2) ^ 2 * (η / 2)) *
      ((P.card : ENNReal) * ENNReal.ofReal ((h / 2) ^ 3)) =
      ENNReal.ofReal (3 * (ρ / 2) ^ 2 * (η / 2) * ((P.card : ℝ) * (h / 2) ^ 3)) := by
    rw [ENNReal.ofReal_mul hJ0, ENNReal.ofReal_mul hcard0, ENNReal.ofReal_natCast]
  have hprod0 : 0 ≤ ∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2) :=
    Finset.prod_nonneg fun d _ => hwpos d (Finset.mem_univ d)
  have hreal : 3 * (ρ / 2) ^ 2 * (η / 2) * ((P.card : ℝ) * (h / 2) ^ 3) ≤
      ∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2) := by
    rw [hlhs] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff hprod0).mp hmain
  -- divide out the constants
  have hpos : 0 < 3 * (ρ / 2) ^ 2 * (η / 2) * (h / 2) ^ 3 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hρ2 2)) hη2) (pow_pos hh2 3)
  have hle : (P.card : ℝ) ≤ (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) /
      (3 * (ρ / 2) ^ 2 * (η / 2) * (h / 2) ^ 3) := by
    rw [le_div_iff₀ hpos]
    nlinarith [hreal]
  have hhne : h ≠ 0 := hh.ne'
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hηne : η ≠ 0 := hη0.ne'
  calc (P.card : ℝ) ≤ (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) /
        (3 * (ρ / 2) ^ 2 * (η / 2) * (h / 2) ^ 3) := hle
    _ = tripleBound h ρ η w := by
        unfold tripleBound
        generalize (∏ d : Fin 3, (w d + 3 * (((d : ℕ) : ℝ) + 1) * h / 2)) = prodS
        field_simp
        ring

end GwExponent.Algebra
