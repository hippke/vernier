-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcDefs

/-!
# Part Lc: segment pieces with overlapping sample segments — the energy envelope (package `LcHoughEnv`)

Statements:
* `lc_sum_card_mult`: if every sample `j` lies in at most `m` of the sets `J q`, then `∑_q #(J q) ≤ m n`
  (double counting).
* `lc_adapted_mult_one`: `XpGwAdapted U T → XpGwAdaptedMult U T 1` (disjoint segments have multiplicity 1).
* `lc_adapted_mult_mono`: `m ≤ m' → XpGwAdaptedMult U T m → XpGwAdaptedMult U T m'`.

Proof plans.
* `lc_sum_card_mult`: `∑_q #(J q) = ∑_q ∑_j [j ∈ J q] = ∑_j #{q | j ∈ J q}` (`Finset.card_eq_sum_ones`,
  `Finset.sum_filter`, `Finset.sum_comm`) `≤ ∑_j m = n m` (`Finset.sum_le_sum`, `Finset.sum_const`, `Finset.card_univ`,
  `Fintype.card_fin`); cast to `ℝ` (`Nat.cast_le`, `Nat.cast_sum`, `Nat.cast_mul`).
* `lc_adapted_mult_one`: same `J`; `#{q | j ∈ J q} ≤ 1` by `Finset.card_le_one`: two indices `q ≠ q'` containing `j`
  contradict `Disjoint (J q) (J q')` (`Finset.disjoint_left`).
* `lc_adapted_mult_mono`: `le_trans`.
-/

open GwExponent GwExponent.Algebra

namespace GwPaper.Lc

theorem lc_sum_card_mult {n Q m : ℕ} (J : Fin Q → Finset (Fin n))
    (hJ : ∀ j, (Finset.univ.filter (fun q => j ∈ J q)).card ≤ m) :
    (∑ q, ((J q).card : ℝ)) ≤ (m : ℝ) * n := by
  have hN : (∑ q, (J q).card) ≤ m * n := by
    calc (∑ q, (J q).card)
        = ∑ q, ∑ j : Fin n, (if j ∈ J q then 1 else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_boole]
          simp
      _ = ∑ j : Fin n, ∑ q, (if j ∈ J q then 1 else 0) := Finset.sum_comm
      _ = ∑ j : Fin n, (Finset.univ.filter (fun q => j ∈ J q)).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_boole]
          simp
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ => hJ j
      _ = m * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact_mod_cast hN

theorem lc_adapted_mult_one {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (T : XpSegTest d)
    (h : XpGwAdapted U T) : XpGwAdaptedMult U T 1 := by
  obtain ⟨J, hdisj, hvec⟩ := h
  refine ⟨J, fun j => ?_, hvec⟩
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hne
  exact (Finset.disjoint_left.mp (hdisj hne) ha) hb

theorem lc_adapted_mult_mono {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (T : XpSegTest d) {m m' : ℕ}
    (hm : m ≤ m') (h : XpGwAdaptedMult U T m) : XpGwAdaptedMult U T m' := by
  obtain ⟨J, hJ, hvec⟩ := h
  exact ⟨J, fun j => le_trans (hJ j) hm, hvec⟩

end GwPaper.Lc
