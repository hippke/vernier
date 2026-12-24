-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.PhDefs

/-!
# Ph: the cube layout of `S` points

Statements:
* `cubeSide_spec`: `S ≤ (cubeSide S)^3`;
* `cubeSide_le`: `cubeSide S ≤ S^{1/3} + 1`;
* `cubePt_injective`: the mixed-radix map `cubePt s` is injective (for every `s`, including `s = 0`);
* `cubePt_bound`: for `i < s^3` all three coordinates of `cubePt s i` lie in `[0, s)`.

Source: constructive layouts behind the upper bounds (the physical-limits notes sect. 2.3 "pack the S(D) memory words into
a 3D cube of side L"; Note 3 of sect. 2.4 "1 atom per template").

Proof plan (~120 lines):
* `cubeSide_spec`: `Nat.find_spec`.
* `cubeSide_le`: if `cubeSide S = 0` trivial (`Real.rpow_nonneg`). Else `s - 1 < s` so by `Nat.find_min` `¬ S ≤ (s-1)^3`,
  i.e. `(s-1)^3 < S`; cast to `ℝ`, take cube roots (`Real.rpow_lt_rpow` with exponent `1/3`, `Real.pow_rpow_inv_natCast`
  or `← Real.rpow_natCast` and `← Real.rpow_mul`): `(s:ℝ) - 1 < S^{1/3}` (`Nat.cast_sub`, `Nat.cast_one`).
* `cubePt_injective`: from `cubePt s i = cubePt s j` get equal `i % s`, `(i/s) % s`, `i/(s*s)` (`Prod.mk.injEq`,
  `Int.ofNat_inj` / `Nat.cast_inj`); reconstruct `i = i % s + s * ((i/s) % s + s * (i/(s*s)))` with `Nat.mod_add_div`
  (twice) and `Nat.div_div_eq_div_mul`; same for `j`.
* `cubePt_bound`: `0 < s` (else `s^3 = 0`), `Nat.mod_lt`, and `i / (s*s) < s` by `Nat.div_lt_iff_lt_mul` with
  `i < s^3 = s * s * s` (`pow_succ`, `pow_two`); casts with `Nat.cast_nonneg`, `Nat.cast_lt`.
-/

noncomputable section

namespace GwPaper.Ph

theorem cubeSide_spec (S : ℕ) : S ≤ cubeSide S ^ 3 := by
  exact Nat.find_spec (⟨S, Nat.le_self_pow (by norm_num) S⟩ : ∃ s : ℕ, S ≤ s ^ 3)

theorem cubeSide_le (S : ℕ) : (cubeSide S : ℝ) ≤ (S : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  have hpos : (0 : ℝ) ≤ (S : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg S) _
  rcases Nat.eq_zero_or_pos (cubeSide S) with h0 | hpos'
  · rw [h0]
    push_cast
    linarith
  · obtain ⟨t, ht⟩ : ∃ t, cubeSide S = t + 1 := ⟨cubeSide S - 1, by omega⟩
    have hlt : ¬ S ≤ t ^ 3 :=
      Nat.find_min (⟨S, Nat.le_self_pow (by norm_num) S⟩ : ∃ s : ℕ, S ≤ s ^ 3)
        (by unfold cubeSide at ht; omega)
    have hlt' : (t : ℝ) ^ 3 < (S : ℝ) := by
      have := not_le.mp hlt
      exact_mod_cast this
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hroot : (t : ℝ) = ((t : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
      norm_num
    have hlt2 : ((t : ℝ) ^ 3) ^ ((1 : ℝ) / 3) < (S : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hlt' (by norm_num)
    rw [ht]
    push_cast
    linarith

/-- Mixed-radix reconstruction of an index from its three digits (also valid for `s = 0`). -/
private theorem cubePt_recon (s i : ℕ) :
    i = i % s + s * ((i / s) % s + s * (i / (s * s))) := by
  have h1 : i % s + s * (i / s) = i := Nat.mod_add_div i s
  have h2 : (i / s) % s + s * (i / s / s) = i / s := Nat.mod_add_div (i / s) s
  rw [Nat.div_div_eq_div_mul] at h2
  rw [h2, h1]

theorem cubePt_injective (s : ℕ) : Function.Injective (cubePt s) := by
  intro i j h
  simp only [cubePt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : i % s = j % s := by exact_mod_cast h1
  have e2 : (i / s) % s = (j / s) % s := by exact_mod_cast h2
  have e3 : i / (s * s) = j / (s * s) := by exact_mod_cast h3
  calc i = i % s + s * ((i / s) % s + s * (i / (s * s))) := cubePt_recon s i
    _ = j % s + s * ((j / s) % s + s * (j / (s * s))) := by rw [e1, e2, e3]
    _ = j := (cubePt_recon s j).symm

theorem cubePt_bound (s i : ℕ) (hi : i < s ^ 3) :
    (0 ≤ (cubePt s i).1 ∧ (cubePt s i).1 < s) ∧ (0 ≤ (cubePt s i).2.1 ∧ (cubePt s i).2.1 < s) ∧
      (0 ≤ (cubePt s i).2.2 ∧ (cubePt s i).2.2 < s) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hi
    · exact h
  have hss : 0 < s * s := Nat.mul_pos hs hs
  have hd : i / (s * s) < s := by
    rw [Nat.div_lt_iff_lt_mul hss]
    have : s ^ 3 = s * (s * s) := by ring
    rw [← this]
    exact hi
  have m1 : i % s < s := Nat.mod_lt i hs
  have m2 : (i / s) % s < s := Nat.mod_lt _ hs
  simp only [cubePt]
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · exact_mod_cast m1
  · exact_mod_cast m2
  · exact_mod_cast hd

end GwPaper.Ph
