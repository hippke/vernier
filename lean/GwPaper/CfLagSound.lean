-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfUSound

/-!
# CfLagSound: the Laguerre projection squared, `cfQQ`

`cfProjR m = Σ_{k ≤ m} (-1)^k C(m+1, m-k) · (P'_k/k!)`; with `u_k = P'_k/k! · 2^320 ∈ [U_k.1, U_k.2]`:
`PL - NH ≤ cfProjR m · 2^320 ≤ PH - NL` where `PL, PH` (`NL, NH`) are the even (odd) `k` sums of `C(m+1, m-k) U_k.1`,
`C(m+1, m-k) U_k.2`; hence `(cfProjR m 2^320)² ≤ max((PL-NH)², (PH-NL)²) = cfQQ`.

## Plan
* binomial step: `C(m+1, m-k) · (m-k) / (k+2) = C(m+1, m-k-1)` for `k < m` (exact division from
  `Nat.choose_succ_right_eq (m+1) (m-k-1) : (m+1).choose (m-k) * (m-k) = (m+1).choose (m-k-1) * (m+1-(m-k-1))`,
  `Nat.mul_div_cancel`), start `b = m+1 = C(m+1, m)` (`Nat.choose_succ_self_right`).
* `cfLag` invariant (induction on the list `us = (U.take (m+1)).drop k`, generalizing `k b`, with `b = C(m+1, m-k)`):
  the four components equal the partial sums over `k' ≥ k` (exact naturals); real bracket by `mul_le_mul_of_nonneg_left`.
* `(x)² ≤ max(a², b²)` for `a ≤ x ≤ b` (`sq_le_max` via `abs_le_max_abs_abs`, `sq_abs`); `cfDist a b = |a - b|` as
  reals (`Nat.sub` cases); `Nat.cast_max`, `Nat.cast_pow`.
* `U.take (m+1)` has length `m+1` (`cfUTab_length`, `m < K`), entries from `cfUTab_sound`.
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private theorem cflag_binom (m k : ℕ) (hk : k < m) :
    Nat.div (Nat.mul ((m + 1).choose (m - k)) (Nat.sub m k)) (k + 2) = (m + 1).choose (m - (k + 1)) := by
  have h := Nat.choose_succ_right_eq (m + 1) (m - k - 1)
  have e1 : m - k - 1 + 1 = m - k := by omega
  have e2 : m + 1 - (m - k - 1) = k + 2 := by omega
  have e3 : m - (k + 1) = m - k - 1 := by omega
  rw [e1, e2] at h
  show ((m + 1).choose (m - k) * (m - k)) / (k + 2) = _
  rw [h, e3]
  exact Nat.mul_div_cancel _ (by omega)

private theorem cflag_inv (m : ℕ) (x : ℕ → ℝ) : ∀ (us : List (ℕ × ℕ)) (k b : ℕ),
    k + us.length ≤ m + 1 → (us ≠ [] → b = (m + 1).choose (m - k)) →
    (∀ i < us.length, (((us.getD i (0, 0)).1 : ℕ) : ℝ) ≤ x (k + i) ∧ x (k + i) ≤ (((us.getD i (0, 0)).2 : ℕ) : ℝ)) →
    ((cfLag m us k b).1 : ℝ) - ((cfLag m us k b).2.2.2 : ℝ) ≤
        ∑ i ∈ Finset.range us.length, (-1 : ℝ) ^ (k + i) * (((m + 1).choose (m - (k + i)) : ℕ) : ℝ) * x (k + i) ∧
      ∑ i ∈ Finset.range us.length, (-1 : ℝ) ^ (k + i) * (((m + 1).choose (m - (k + i)) : ℕ) : ℝ) * x (k + i) ≤
        ((cfLag m us k b).2.1 : ℝ) - ((cfLag m us k b).2.2.1 : ℝ) := by
  intro us
  induction us with
  | nil => intro k b _ _ _; simp [cfLag]
  | cons u us ih =>
    intro k b hk hb hx
    have hlen : (u :: us).length = us.length + 1 := rfl
    rw [hlen] at hk hx ⊢
    have hb0 : b = (m + 1).choose (m - k) := hb (by simp)
    subst hb0
    have hbn : us ≠ [] → Nat.div (Nat.mul ((m + 1).choose (m - k)) (Nat.sub m k)) (k + 2) = (m + 1).choose (m - (k + 1)) := by
      intro hne
      have : 0 < us.length := List.length_pos_iff.mpr hne
      exact cflag_binom m k (by omega)
    have hx' : ∀ i < us.length, (((us.getD i (0, 0)).1 : ℕ) : ℝ) ≤ x (k + 1 + i) ∧
        x (k + 1 + i) ≤ (((us.getD i (0, 0)).2 : ℕ) : ℝ) := by
      intro i hi
      have := hx (i + 1) (by omega)
      have e : k + (i + 1) = k + 1 + i := by omega
      simpa [e] using this
    have IH := ih (k + 1) _ (by omega) hbn hx'
    have h0 := hx 0 (by omega)
    simp only [List.getD_cons_zero, Nat.add_zero] at h0
    rw [Finset.sum_range_succ']
    have hsum : ∑ i ∈ Finset.range us.length, (-1 : ℝ) ^ (k + (i + 1)) * (((m + 1).choose (m - (k + (i + 1))) : ℕ) : ℝ) * x (k + (i + 1))
        = ∑ i ∈ Finset.range us.length, (-1 : ℝ) ^ (k + 1 + i) * (((m + 1).choose (m - (k + 1 + i)) : ℕ) : ℝ) * x (k + 1 + i) := by
      apply Finset.sum_congr rfl
      intro i _
      have e : k + (i + 1) = k + 1 + i := by omega
      rw [e]
    rw [hsum]
    simp only [Nat.add_zero]
    generalize ((∑ i ∈ Finset.range us.length, (-1 : ℝ) ^ (k + 1 + i) * (((m + 1).choose (m - (k + 1 + i)) : ℕ) : ℝ) * x (k + 1 + i))) = S at IH ⊢
    obtain ⟨h1, h2⟩ := IH
    obtain ⟨hl, hh⟩ := h0
    have hbR : (0 : ℝ) ≤ (((m + 1).choose (m - k) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl' := mul_le_mul_of_nonneg_left hl hbR
    have hh' := mul_le_mul_of_nonneg_left hh hbR
    simp only [cfLag, Nat.succ_eq_add_one]
    generalize cfLag m us (k + 1) ((((m + 1).choose (m - k)).mul (m.sub k)).div (k + 2)) = r at h1 h2 ⊢
    by_cases hp : Nat.mod k 2 = 0
    · have hev : Even k := Nat.even_iff.mpr hp
      have hs : (-1 : ℝ) ^ k = 1 := hev.neg_one_pow
      rw [if_pos hp]
      simp only [Nat.mul_eq, Nat.add_eq]
      push_cast
      rw [hs]
      constructor
      · nlinarith
      · nlinarith
    · have hod : Odd k := Nat.odd_iff.mpr (by have hp' : ¬ k % 2 = 0 := hp; omega)
      have hs : (-1 : ℝ) ^ k = -1 := hod.neg_one_pow
      rw [if_neg hp]
      simp only [Nat.mul_eq, Nat.add_eq]
      push_cast
      rw [hs]
      constructor
      · nlinarith
      · nlinarith

private theorem cflag_dist (a b : ℕ) : ((cfDist a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold cfDist
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem cflag_sq (S A B : ℝ) (h1 : A ≤ S) (h2 : S ≤ B) : S ^ 2 ≤ max (|A| ^ 2) (|B| ^ 2) := by
  rw [sq_abs, sq_abs]
  rcases le_total 0 S with h | h
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

theorem cfQQ_sound (K m : ℕ) (hK : K ≤ 201) (hm : m < K) :
    (cfProjR m * 2 ^ 64 * cfsS) ^ 2 ≤ (cfQQ (cfUTab cfWList K) m : ℝ) := by
  have hU := cfUTab_length K
  have hlen : ((cfUTab cfWList K).take (m + 1)).length = m + 1 := by
    rw [List.length_take, hU]; omega
  have key := cflag_inv m (fun i => cfPp i / (i.factorial : ℝ) * 2 ^ 64 * cfsS)
    ((cfUTab cfWList K).take (m + 1)) 0 (m + 1) (by omega)
    (fun _ => by simp [Nat.choose_succ_self_right])
    (by
      intro i hi
      rw [hlen] at hi
      have e : ((cfUTab cfWList K).take (m + 1)).getD i (0, 0) = (cfUTab cfWList K).getD i (0, 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
      rw [e, Nat.zero_add]
      exact cfUTab_sound K i hK (by omega))
  rw [hlen] at key
  have hS : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ (0 + i) * (((m + 1).choose (m - (0 + i)) : ℕ) : ℝ) *
      (cfPp (0 + i) / ((0 + i).factorial : ℝ) * 2 ^ 64 * cfsS) = cfProjR m * 2 ^ 64 * cfsS := by
    unfold cfProjR
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.zero_add]
    ring
  rw [hS] at key
  obtain ⟨h1, h2⟩ := key
  have := cflag_sq _ _ _ h1 h2
  unfold cfQQ
  simp only [Nat.max_def, Nat.pow_eq]
  generalize cfLag m ((cfUTab cfWList K).take (m + 1)) 0 (m + 1) = r at h1 h2 this ⊢
  obtain ⟨a, b, c, d⟩ := r
  simp only at h1 h2 this ⊢
  rw [← cflag_dist a d, ← cflag_dist b c] at this
  split_ifs with h
  · have hh : ((cfDist a d : ℕ) : ℝ) ^ 2 ≤ ((cfDist b c : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
    rw [max_eq_right hh] at this
    push_cast
    exact this
  · have hh : ((cfDist b c : ℕ) : ℝ) ^ 2 ≤ ((cfDist a d : ℕ) : ℝ) ^ 2 := by exact_mod_cast (not_le.mp h).le
    rw [max_eq_left hh] at this
    push_cast
    exact this

end GwPaper.Cr
