-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YlDefs

/-!
# A cut separates two points for at most `|a - b|` of the `s` offsets (package `YlCut1D`)

Source: LOCALITY.md sect. 1: "Each step crosses a cut with probability at most `1/q` averaged over the independent
offset" and "The probability that a wire is cut is at most its length divided by the side".

Statements.
* `yl_cut_step`: for `s ≥ 1` and every `c : ℤ`, at most one offset `o ∈ [0, s)` puts a cut between `c` and `c + 1`:
  `#{o < s : (c + 1 - o)/s ≠ (c - o)/s} ≤ 1`.
* `yl_cut1d`: `#{o < s : (a - o)/s ≠ (b - o)/s} ≤ |a - b|` (`ℤ` division, i.e. floor for `s > 0`).

Proof plan.
* `yl_cut_step`: `Finset.card_le_one.2`: take `o₁, o₂` in the set. For `o` in the set, `s ∣ c + 1 - o`: write
  `c - o = s Q + R`, `0 ≤ R < s` (`Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.ediv_add_emod`); if `R + 1 < s` then
  `(c + 1 - o)/s = Q = (c - o)/s` (`Int.add_mul_ediv_left`, `Int.ediv_eq_zero_of_lt`), contradiction; so `R = s - 1`
  and `(c + 1 - o) % s = 0` (`Int.emod_emod_of_dvd`, `omega` after `Int.emod_def`). Hence `o₁ ≡ c + 1 ≡ o₂ (mod s)`,
  i.e. `s ∣ (o₁ : ℤ) - o₂` (`Int.emod_emod_of_dvd`, `Int.ModEq`, `Int.emod_eq_emod_iff_emod_sub_eq_zero`), and
  `|o₁ - o₂| < s` gives `o₁ = o₂` (`Int.eq_zero_of_abs_lt_dvd` / `Int.eq_of_mod_eq_of_natAbs_sub_lt_natAbs`, or `omega`
  after writing `o₁ - o₂ = s t`).
* `yl_cut1d`: wlog `a ≤ b` (the set and `natAbs` are symmetric: `ne_comm`, `Int.natAbs_sub_comm`... use
  `Int.natAbs_neg` on `a - b = -(b - a)`). Write `b = a + n` (`n = (b - a).toNat`) and induct on `n`: the set for
  `(a, a + n + 1)` is contained in the set for `(a, a + n)` union the set of `yl_cut_step` with `c = a + n`
  (if `(a - o)/s ≠ (a + n + 1 - o)/s` then `(a - o)/s ≠ (a + n - o)/s` or `(a + n - o)/s ≠ (a + n + 1 - o)/s`);
  `Finset.card_union_le`, `Finset.card_le_card`, IH; `omega` for the `natAbs` arithmetic (`Int.natAbs_of_nonneg`).
-/

open Finset

namespace GwExponent.Algebra

/-- Key fact: if `x / s` and `(x + 1) / s` differ (`s > 0`), then `s ∣ x + 1`. Write `r = x % s`,
`r' = (x + 1) % s`, `k = x / s`, `k' = (x + 1) / s`; then `s (k' - k) = 1 + r - r'` with `0 ≤ r, r' < s`, so
`k' - k ∈ {0, 1}`; `k' - k = 1` forces `r' = 0`. -/
private theorem yl_cut_dvd_of_ne (x s : ℤ) (hs : 0 < s) (h : x / s ≠ (x + 1) / s) :
    s ∣ x + 1 := by
  have h1 := Int.emod_def x s
  have h2 := Int.emod_def (x + 1) s
  have h3 := Int.emod_nonneg x hs.ne'
  have h4 := Int.emod_lt_of_pos x hs
  have h5 := Int.emod_nonneg (x + 1) hs.ne'
  have h6 := Int.emod_lt_of_pos (x + 1) hs
  rw [Int.dvd_iff_emod_eq_zero]
  generalize x / s = k at *
  generalize (x + 1) / s = k' at *
  generalize x % s = r at *
  generalize (x + 1) % s = r' at *
  have hk : s * (k' - k) = 1 + r - r' := by linear_combination h2 - h1
  have hd1 : k' - k ≤ 1 := by nlinarith
  have hd0 : 0 ≤ k' - k := by nlinarith
  have hne : k' - k ≠ 0 := fun h0 => h (by linarith)
  have hd : k' - k = 1 := by omega
  rw [hd] at hk
  omega

/-- Successor step: for `c : ℤ` at most one offset `o < s` has a cut between `c` and `c + 1`. -/
private theorem yl_cut_step_aux (s : ℕ) (hs : 1 ≤ s) (c : ℤ) :
    ((range s).filter (fun o : ℕ => (c + 1 - o) / (s : ℤ) ≠ (c - o) / (s : ℤ))).card ≤ 1 := by
  have hs' : (0 : ℤ) < s := by omega
  rw [Finset.card_le_one]
  intro o1 h1 o2 h2
  simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
  have d1 : (s : ℤ) ∣ (c - o1) + 1 :=
    yl_cut_dvd_of_ne (c - o1) s hs' (by
      rw [show c - (o1 : ℤ) + 1 = c + 1 - o1 by ring]
      exact fun e => h1.2 e.symm)
  have d2 : (s : ℤ) ∣ (c - o2) + 1 :=
    yl_cut_dvd_of_ne (c - o2) s hs' (by
      rw [show c - (o2 : ℤ) + 1 = c + 1 - o2 by ring]
      exact fun e => h2.2 e.symm)
  have d3 : (s : ℤ) ∣ (o2 : ℤ) - o1 := by
    have := dvd_sub d1 d2
    convert this using 1
    ring
  have hlt1 : (o1 : ℤ) < s := by exact_mod_cast h1.1
  have hlt2 : (o2 : ℤ) < s := by exact_mod_cast h2.1
  have hz := Int.eq_zero_of_abs_lt_dvd d3 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- Passing from `a` to `a + n` (`n` unit steps) separates `a` and `a + n` for at most `n` offsets. -/
private theorem yl_cut_chain (s : ℕ) (hs : 1 ≤ s) (a : ℤ) (n : ℕ) :
    ((range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (a + n - o) / (s : ℤ))).card ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 := by push_cast; ring
    rw [hc]
    have hsub : (range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (a + n + 1 - o) / (s : ℤ)) ⊆
        (range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (a + n - o) / (s : ℤ)) ∪
          (range s).filter (fun o : ℕ => (a + n + 1 - o) / (s : ℤ) ≠ (a + n - o) / (s : ℤ)) := by
      intro o ho
      simp only [Finset.mem_filter, Finset.mem_union] at ho ⊢
      obtain ⟨hr, hne⟩ := ho
      by_cases e : (a + n - o) / (s : ℤ) = (a - o) / (s : ℤ)
      · right
        refine ⟨hr, fun e' => hne (e.symm.trans e'.symm)⟩
      · left
        exact ⟨hr, fun e' => e e'.symm⟩
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le
      ((range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (a + n - o) / (s : ℤ)))
      ((range s).filter (fun o : ℕ => (a + n + 1 - o) / (s : ℤ) ≠ (a + n - o) / (s : ℤ)))
    have h4 := yl_cut_step_aux s hs (a + n)
    omega

theorem yl_cut_step (s : ℕ) (hs : 1 ≤ s) (c : ℤ) :
    ((range s).filter (fun o : ℕ => (c + 1 - o) / (s : ℤ) ≠ (c - o) / (s : ℤ))).card ≤ 1 := by
  exact yl_cut_step_aux s hs c

theorem yl_cut1d (s : ℕ) (hs : 1 ≤ s) (a b : ℤ) :
    ((range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (b - o) / (s : ℤ))).card ≤ (a - b).natAbs := by
  -- For `a ≤ b`, `b = a + |b - a|` and the chain lemma applies; the reversed case uses `ne_comm`.
  have main : ∀ a b : ℤ, a ≤ b →
      ((range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (b - o) / (s : ℤ))).card ≤ (b - a).natAbs := by
    intro a b hab
    have hn : (((b - a).natAbs : ℕ) : ℤ) = b - a := Int.natAbs_of_nonneg (by omega)
    have hb : b = a + ((b - a).natAbs : ℤ) := by linarith
    have h := yl_cut_chain s hs a (b - a).natAbs
    rw [← hb] at h
    exact h
  rcases le_total a b with hab | hab
  · rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
    exact main a b hab
  · have hfilt : (range s).filter (fun o : ℕ => (a - o) / (s : ℤ) ≠ (b - o) / (s : ℤ)) =
        (range s).filter (fun o : ℕ => (b - o) / (s : ℤ) ≠ (a - o) / (s : ℤ)) :=
      Finset.filter_congr fun o _ => ne_comm
    rw [hfilt]
    exact main b a hab

end GwExponent.Algebra
