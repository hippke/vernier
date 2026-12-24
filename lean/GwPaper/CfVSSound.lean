-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfDefs

/-!
# CfVSSound: soundness of the chaos sum `cfVSR`

`cfVSR U MU ML m0 n = Σ_{m = m0+1}^{m0+n} ⌈QQ_m (MU_m - ML) / (m+1)⌉` (Nat subtraction) bounds any real sum of
terms `0 ≤ x_m ≤ QQ_m (MU_m - ML)/(m+1)`.

## Plan
Induction on `n` (`cfVSR … (n+1) = cfVSR … n + ⌈…⌉` by `rfl`; `Finset.Ioc m0 (m0+n+1) = insert (m0+n+1) …`,
`Finset.sum_Ioc_succ_top`). Per term: if `ML ≤ MU_m`, `Nat.cast_sub` and `cfCdiv_ge`; else the real bound is
`≤ 0` and contradicts `0 ≤ x_m` unless `x_m = 0` (then `0 ≤` the Nat term).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

/-- Ceiling division dominates the real quotient (`b > 0`). -/
private theorem cfvs_cdiv_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((cfCdiv a b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h3 : a ≤ (cfCdiv a b) * b := by
    have h1 := Nat.div_add_mod (a + (b - 1)) b
    have h2 := Nat.mod_lt (a + (b - 1)) hb
    show a ≤ ((a + (b - 1)) / b) * b
    generalize (a + (b - 1)) / b = q at *
    generalize (a + (b - 1)) % b = r at *
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h3

/-- One term: a real bound `x ≤ Q (D - ML) / (m+1)` gives `x ≤ ⌈Q (D - ML) / (m+1)⌉` (Nat subtraction). -/
private theorem cfvs_term (Q D ML m : ℕ) (x : ℝ)
    (hx : x ≤ (Q : ℝ) * ((D : ℝ) - (ML : ℝ)) / ((m : ℝ) + 1)) :
    x ≤ ((cfCdiv (Nat.mul Q (Nat.sub D ML)) (m + 1) : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases le_total ML D with h | h
  · have hcd := cfvs_cdiv_ge (Nat.mul Q (Nat.sub D ML)) (m + 1) (Nat.succ_pos m)
    have hc : ((Nat.mul Q (Nat.sub D ML) : ℕ) : ℝ) = (Q : ℝ) * ((D : ℝ) - (ML : ℝ)) := by
      show ((Q * (D - ML) : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_sub h]
    have hm : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hc, hm] at hcd
    exact le_trans hx hcd
  · have hDL : (D : ℝ) - (ML : ℝ) ≤ 0 := by
      have := (Nat.cast_le (α := ℝ)).mpr h
      linarith
    have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hnum : (Q : ℝ) * ((D : ℝ) - (ML : ℝ)) ≤ 0 := by nlinarith
    have h0 : (Q : ℝ) * ((D : ℝ) - (ML : ℝ)) / ((m : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hpos.le
    exact le_trans (le_trans hx h0) (Nat.cast_nonneg _)

theorem cfVSR_sound (U : List (ℕ × ℕ)) (MU : List ℕ) (ML m0 n : ℕ) (x : ℕ → ℝ)
    (hx0 : ∀ m ∈ Finset.Ioc m0 (m0 + n), 0 ≤ x m)
    (hx : ∀ m ∈ Finset.Ioc m0 (m0 + n),
      x m ≤ (cfQQ U m : ℝ) * (((MU.getD m 0 : ℕ) : ℝ) - (ML : ℝ)) / ((m : ℝ) + 1)) :
    ∑ m ∈ Finset.Ioc m0 (m0 + n), x m ≤ (cfVSR U MU ML m0 n : ℝ) := by
  revert hx0 hx
  induction n with
  | zero =>
    intro _ _
    simp [cfVSR]
  | succ n ih =>
    intro hx0 hx
    have hsub : Finset.Ioc m0 (m0 + n) ⊆ Finset.Ioc m0 (m0 + (n + 1)) :=
      Finset.Ioc_subset_Ioc_right (by omega)
    have ih' := ih (fun m hm => hx0 m (hsub hm)) (fun m hm => hx m (hsub hm))
    have hmem : m0 + n + 1 ∈ Finset.Ioc m0 (m0 + (n + 1)) :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hterm := cfvs_term (cfQQ U (m0 + n + 1)) (MU.getD (m0 + n + 1) 0) ML (m0 + n + 1)
      (x (m0 + n + 1)) (hx _ hmem)
    have e : m0 + (n + 1) = (m0 + n) + 1 := by omega
    rw [e, Finset.sum_Ioc_succ_top (by omega : m0 ≤ m0 + n)]
    have hcv : cfVSR U MU ML m0 (n + 1) = cfVSR U MU ML m0 n +
        cfCdiv (Nat.mul (cfQQ U (m0 + n + 1)) (Nat.sub (MU.getD (m0 + n + 1) 0) ML)) (m0 + n + 1 + 1) :=
      rfl
    rw [hcv]
    push_cast
    linarith [ih', hterm]

end GwPaper.Cr
