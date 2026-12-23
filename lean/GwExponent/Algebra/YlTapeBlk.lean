-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# Block sizes of the interval partition (package `YlTapeBlk`)

Source: LOCALITY.md sect. 1 ("with at most a constant number of input signs per cell"; intervals of length `q`).

Statements (`q ≥ 1`).
* `yl_party_iff`: `ylParty q o p = π ↔ π q + o ≤ p < π q + o + q`.
* `yl_tape_blk`: at most `D` signs per cell gives at most `D q` signs per interval.

Proof plan.
* `yl_party_iff`: `ylParty`, `Int.ediv_eq_iff_eq_mul_left`-free route: `Int.le_ediv_iff_mul_le` and
  `Int.ediv_lt_iff_lt_mul` (positive divisor `(q : ℤ) > 0`), or `Int.ediv_emod_unique`; `constructor`, `omega`/`linarith`.
* `yl_tape_blk`: the block is contained in the preimage of `Finset.Ico (π q + o) (π q + o + q)` (`yl_party_iff`);
  `Finset.card_eq_sum_card_fiberwise` (fibres over the cell `M.pos j`, `Finset.mem_Ico`) gives
  `card ≤ ∑_{p ∈ Ico} #{j : pos j = p} ≤ (Ico).card · D = q D` (`Finset.sum_le_card_nsmul`, `Int.card_Ico`,
  `Int.toNat_natCast` after simplifying `π q + o + q - (π q + o) = q`); `Nat.mul_comm`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι St Γ : Type*} [Fintype ι] (M : YlTape ι St Γ)

/-- The cell `p` lies in the interval index `π` of the partition `(q, o)` iff
`π q + o ≤ p < π q + o + q`. -/
theorem yl_party_iff (q : ℕ) (hq : 1 ≤ q) (o p π : ℤ) :
    ylParty q o p = π ↔ π * q + o ≤ p ∧ p < π * q + o + q := by
  have hqpos : (0 : ℤ) < (q : ℤ) := by omega
  have key1 : π ≤ (p - o) / (q : ℤ) ↔ π * q ≤ p - o := Int.le_ediv_iff_mul_le hqpos
  have key2 : (p - o) / (q : ℤ) < π + 1 ↔ p - o < (π + 1) * q := Int.ediv_lt_iff_lt_mul hqpos
  have hexp : (π + 1) * (q : ℤ) = π * q + q := by ring
  unfold ylParty
  constructor
  · intro h
    have h1 : π ≤ (p - o) / (q : ℤ) := h.ge
    have h2 : (p - o) / (q : ℤ) < π + 1 := by rw [h]; omega
    rw [key1] at h1
    rw [key2, hexp] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hA : π ≤ (p - o) / (q : ℤ) := key1.2 (by linarith)
    have hB : (p - o) / (q : ℤ) < π + 1 := key2.2 (by rw [hexp]; linarith)
    generalize (p - o) / (q : ℤ) = k at hA hB ⊢
    omega

/-- At most `D` input signs per cell gives at most `D q` input signs in one interval of length `q`. -/
theorem yl_tape_blk (D : ℕ) (hD : M.DensityLe D) (q : ℕ) (hq : 1 ≤ q) (o π : ℤ) :
    (univ.filter (fun j => ylParty q o (M.pos j) = π)).card ≤ D * q := by
  set s := univ.filter (fun j => ylParty q o (M.pos j) = π) with hs
  set t : Finset ℤ := Finset.Ico (π * q + o) (π * q + o + q) with ht
  have hmaps : ∀ j ∈ s, M.pos j ∈ t := by
    intro j hj
    rw [hs, mem_filter] at hj
    rw [ht, mem_Ico]
    exact (yl_party_iff q hq o (M.pos j) π).1 hj.2
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∀ b ∈ t, (s.filter (fun a => M.pos a = b)).card ≤ D := by
    intro b _
    have hsub : s.filter (fun a => M.pos a = b) ⊆ univ.filter (fun a => M.pos a = b) := by
      intro a ha
      exact mem_filter.2 ⟨mem_univ a, (mem_filter.1 ha).2⟩
    exact le_trans (card_le_card hsub) (hD b)
  have hcard_t : t.card = q := by
    rw [ht, Int.card_Ico]
    have hdiff : π * q + o + q - (π * q + o) = (q : ℤ) := by ring
    rw [hdiff]
    simp
  calc s.card = ∑ b ∈ t, (s.filter (fun a => M.pos a = b)).card := hfib
    _ ≤ ∑ _b ∈ t, D := sum_le_sum hle
    _ = t.card * D := by rw [sum_const, smul_eq_mul]
    _ = D * q := by rw [hcard_t, mul_comm]

end GwExponent.Algebra
