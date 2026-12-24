-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: lattice-point counting in a sup-norm ball

Statement: at most `(2k+1)³` distinct lattice points lie within sup distance `k` of a lattice point `x`
(Finset version for an injective-on-`s` labelling, and the `Fin M` version).

Source: packing step of the light-cone bounds, the physical-limits notes sect. 2.2 items 1 and 4 (there with volumes of
balls; here with the lattice so that the count is exact and elementary).

Proof plan (~100 lines):
* Let `box := (Finset.Icc (x.1 - k) (x.1 + k)) ×ˢ (Finset.Icc (x.2.1 - k) (x.2.1 + k)) ×ˢ (Finset.Icc (x.2.2 - k) (x.2.2 + k))`
  (Finset over `ℤ × ℤ × ℤ`). `Finset.card_product`, `Int.card_Icc`: each factor has card `(2k+1 : ℤ).toNat = 2k+1`,
  so `box.card = (2k+1)^3`.
* `supDistZ (u i) x ≤ k` gives each `|u_j - x_j| ≤ k` (`Int.natAbs_le` / `Int.abs_eq_natAbs`, `le_max_left` etc. after
  `unfold supDistZ`), hence `u i ∈ box` (`Finset.mem_product`, `Finset.mem_Icc`, `abs_le`).
* `card_le_card_of_injOn u (fun i hi => ...) hu` (`Finset.card_le_card_of_injOn`) gives `s.card ≤ box.card`.
* The `Fin M` version: `s = Finset.univ`, `Finset.card_fin`, `hu.injOn`.
-/

noncomputable section

namespace GwPaper.Ph

theorem card_le_of_supDist_le_finset {ι : Type*} (s : Finset ι) (u : ι → Z3) (hu : Set.InjOn u s)
    (x : Z3) (k : ℕ) (hk : ∀ i ∈ s, supDistZ (u i) x ≤ k) : s.card ≤ (2 * k + 1) ^ 3 := by
  set box : Finset Z3 := (Finset.Icc (x.1 - k) (x.1 + k)) ×ˢ
    ((Finset.Icc (x.2.1 - k) (x.2.1 + k)) ×ˢ (Finset.Icc (x.2.2 - k) (x.2.2 + k))) with hbox_def
  have hcard : box.card = (2 * k + 1) ^ 3 := by
    rw [hbox_def, Finset.card_product, Finset.card_product, Int.card_Icc, Int.card_Icc, Int.card_Icc]
    have h1 : (x.1 + (k:ℤ) + 1 - (x.1 - k)).toNat = 2 * k + 1 := by omega
    have h2 : (x.2.1 + (k:ℤ) + 1 - (x.2.1 - k)).toNat = 2 * k + 1 := by omega
    have h3 : (x.2.2 + (k:ℤ) + 1 - (x.2.2 - k)).toNat = 2 * k + 1 := by omega
    rw [h1, h2, h3]; ring
  have hmaps : ∀ i ∈ s, u i ∈ box := by
    intro i hi
    have h := hk i hi
    unfold supDistZ at h
    have e1 : ((u i).1 - x.1).natAbs ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h
    have e2 : ((u i).2.1 - x.2.1).natAbs ≤ k :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
    have e3 : ((u i).2.2 - x.2.2).natAbs ≤ k :=
      le_trans (le_max_right _ _) h
    rw [hbox_def, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have := Finset.card_le_card_of_injOn u hmaps hu
  rw [hcard] at this
  exact this

theorem card_le_of_supDist_le {M : ℕ} (u : Fin M → Z3) (hu : Function.Injective u) (x : Z3) (k : ℕ)
    (hk : ∀ i, supDistZ (u i) x ≤ k) : M ≤ (2 * k + 1) ^ 3 := by
  have h := card_le_of_supDist_le_finset (Finset.univ : Finset (Fin M)) u hu.injOn x k
    (fun i _ => hk i)
  simpa using h

end GwPaper.Ph
