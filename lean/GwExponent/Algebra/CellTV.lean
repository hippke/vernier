-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CellDefs

/-!
# Total variation tools (package `CellTV`)

Source: CELL.md sect. 5-6 (the TV steps of Thm 5.1 and Thm 6.1).

* `cell_abs_sum_sub_mul_le`: for `Σ p = Σ q` and `0 ≤ G ≤ 1`, `|Σ (p - q) G| ≤ tvFin p q`.
* `cell_tvFin_mix_le`: `tvFin (Σ_z w_z p_z) (Σ_z w_z q_z) ≤ Σ_z w_z tvFin p_z q_z` for `w ≥ 0`.
* `cell_tvFin_le_of_abs_le`: pointwise bounds `|p a - q a| ≤ e a` give `tvFin p q ≤ (Σ e)/2`.

Proof plan. (1) `Σ (p - q) G = Σ (p - q)(G - 1/2)` (the added term is `(1/2)(Σ p - Σ q) = 0`), then
`Finset.abs_sum_le_sum_abs`, `abs_mul`, `|G - 1/2| ≤ 1/2` (`abs_le.2` from `hG`), `Finset.sum_le_sum`, unfold `tvFin`.
(2) unfold `tvFin`; `Finset.sum_sub_distrib`, `← Finset.mul_sub`, `Finset.abs_sum_le_sum_abs`, `abs_mul`,
`abs_of_nonneg (hw z)`, `Finset.sum_comm`, `Finset.mul_sum`, `Finset.sum_div`. (3) `Finset.sum_le_sum`, `div_le_div_of_nonneg_right`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem cell_abs_sum_sub_mul_le {α : Type*} [Fintype α] (p q : α → ℝ) (hpq : ∑ a, p a = ∑ a, q a)
    (G : α → ℝ) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) :
    |∑ a, (p a - q a) * G a| ≤ tvFin p q := by
  have hcent : ∑ a, (p a - q a) * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hpq, sub_self, zero_mul]
  have hsub : ∑ a, (p a - q a) * G a = ∑ a, (p a - q a) * (G a - 1 / 2) := by
    have : ∑ a, (p a - q a) * G a - ∑ a, (p a - q a) * (1 / 2 : ℝ) =
        ∑ a, (p a - q a) * (G a - 1 / 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  rw [hsub]
  unfold tvFin
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hhalf : ∀ a, |p a - q a| * |G a - 1 / 2| ≤ |p a - q a| * (1 / 2) := by
    intro a
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hG a]
  calc ∑ a, |(p a - q a) * (G a - 1 / 2)|
      = ∑ a, |p a - q a| * |G a - 1 / 2| := by
        refine Finset.sum_congr rfl fun a _ => abs_mul _ _
    _ ≤ ∑ a, |p a - q a| * (1 / 2) := Finset.sum_le_sum fun a _ => hhalf a
    _ = (∑ a, |p a - q a|) / 2 := by rw [← Finset.sum_mul]; ring

theorem cell_tvFin_mix_le {Z α : Type*} [Fintype Z] [Fintype α] (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z)
    (p q : Z → α → ℝ) :
    tvFin (fun a => ∑ z, w z * p z a) (fun a => ∑ z, w z * q z a) ≤ ∑ z, w z * tvFin (p z) (q z) := by
  unfold tvFin
  have key : ∀ a, |∑ z, w z * p z a - ∑ z, w z * q z a| ≤ ∑ z, w z * |p z a - q z a| := by
    intro a
    rw [← Finset.sum_sub_distrib]
    calc |∑ z, (w z * p z a - w z * q z a)|
        = |∑ z, w z * (p z a - q z a)| := by
          refine congrArg _ (Finset.sum_congr rfl fun z _ => by ring)
      _ ≤ ∑ z, |w z * (p z a - q z a)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z, w z * |p z a - q z a| := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (hw z)]
  calc (∑ a, |∑ z, w z * p z a - ∑ z, w z * q z a|) / 2
      ≤ (∑ a, ∑ z, w z * |p z a - q z a|) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => key a) (by norm_num)
    _ = ∑ z, w z * ((∑ a, |p z a - q z a|) / 2) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
        ring

theorem cell_tvFin_le_of_abs_le {α : Type*} [Fintype α] (p q e : α → ℝ) (he : ∀ a, |p a - q a| ≤ e a) :
    tvFin p q ≤ (∑ a, e a) / 2 := by
  unfold tvFin
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => he a) (by norm_num)

end GwExponent.Algebra
