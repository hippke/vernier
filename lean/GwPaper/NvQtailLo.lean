-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvExpIv
import GwPaper.NvArith
import GwPaper.NvQtailBracket

/-!
# Nv: lower end of the noncentral chi-square enclosure

`ivQtail p tn td ln ld J = some I` implies `I.1/2^p ≤ Σ_{j<J} p_j S_{j+1}` and
`(lower Poisson sum)/2^p ≤ Σ_{j<J} p_j`, with `t = tn/td`, `λ = ln/ld`, `p_j = poisW (λ/2) j`,
`S_j = chiSf j t`, `c_i = e^{-t/2}(t/2)^i/i!`.

Proof plan (pattern: GwQ5/Sound.lean `loop_sound`, which is the same recursion with one factor less).
* `qLoopLo_succ`: unfolding equation by `rfl`.
* `qLoopLo_sound`: induction on `n` generalizing `j P C F acc sP`. Step, with `S = 2^p`:
  - `acc' = acc + P*F/S`: `(P*F/S : ℕ)/S ≤ (P/S)(F/S) ≤ p_j S_{j+1}` (`natDiv_le`, `mul_le_mul`,
    `poisW_nonneg`), then `Finset.sum_range_succ`;
  - `sP' = sP + P`: `Finset.sum_range_succ`;
  - `P' = P*ln/(2 ld (j+1))`: `≤ (P/S)·(λ/2)/(j+1) ≤ p_{j+1}` (`GwQ5.poisW_succ` or its proof:
    `unfold poisW; rw [pow_succ, Nat.factorial_succ]; field_simp`);
  - `C' = C*tn/(2 td (j+2))`: `≤ c_{j+1}·(t/2)/(j+2) = c_{j+2}` (as `GwQ5.tau_succ`);
  - `F' = F + C'`: `S_{j+2} = S_{j+1} + c_{j+2}` (`GwQ1.chiSf`, `GwQ1.tailPoly_succ`, `mul_add`).
  Index bookkeeping: `j + (n+1) = (j+1) + n` (`by ring`).
* `ivQtail_lo`: unfold `ivQtail`; `split_ifs at h with hd`; `split at h` on the two `ivExp` results;
  `Option.some.inj`. Enclosures: `mem_ivRat` and `mem_ivExp` give `Et.1/2^p ≤ exp(-(t/2))` and
  `Em.1/2^p ≤ exp(-(λ/2)) = poisW (λ/2) 0` (rewrite `((-tn : ℤ) : ℝ)/((2*td : ℕ) : ℝ) = -((tn/td)/2)` by
  `push_cast; ring`). `Int.toNat` lower ends: `((z.toNat : ℕ) : ℝ) ≤ max z 0`, and the true values are `≥ 0`,
  so `(z.toNat)/2^p ≤ value` in both cases (`Int.toNat_of_nonneg` / `Int.toNat_eq_zero`).
  Start values: `Cl/S ≤ c_1 = e^{-t/2}·(t/2)`, `(etl + Cl)/S ≤ S_1 = e^{-t/2}(1 + t/2)` (`GwQ1.chiSf_one`).
  Apply `qLoopLo_sound` with `j = 0`, `acc = sP = 0` (empty sums), `0 + J = J`.
-/

open Real Finset GwQ1

namespace GwPaper.Nv

private lemma nvqlo_toNat_div (p : ℕ) {z : ℤ} {x : ℝ} (hx : 0 ≤ x) (h : (z : ℝ) / 2 ^ p ≤ x) :
    ((z.toNat : ℕ) : ℝ) / 2 ^ p ≤ x := by
  rcases le_or_gt 0 z with hz | hz
  · have e : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [e]; exact h
  · rw [Int.toNat_eq_zero.2 hz.le]; simpa using hx

private lemma nvqlo_poisW_succ (μ : ℝ) (j : ℕ) :
    poisW μ (j + 1) = poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
  unfold poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma nvqlo_c_succ (τ e : ℝ) (j : ℕ) :
    e * τ ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) =
      e * τ ^ (j + 1) / ((j + 1).factorial : ℝ) * τ / ((j + 2 : ℕ) : ℝ) := by
  rw [pow_succ, show j + 1 + 1 = (j + 1) + 1 from rfl, Nat.factorial_succ]
  push_cast
  field_simp

private lemma nvqlo_chiSf_succ (z : ℝ) (j : ℕ) :
    chiSf (j + 1 + 1) z = chiSf (j + 1) z +
      Real.exp (-(z / 2)) * (z / 2) ^ (j + 1 + 1) / (((j + 1 + 1).factorial : ℕ) : ℝ) := by
  unfold chiSf
  rw [tailPoly_succ (j + 1) z]
  ring

theorem qLoopLo_sound {p tn td ln ld : ℕ} (htd : 0 < td) (hld : 0 < ld) :
    ∀ n j P C F acc sP : ℕ,
      (P : ℝ) / 2 ^ p ≤ poisW ((ln : ℝ) / ld / 2) j →
      (C : ℝ) / 2 ^ p ≤ Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (j + 1) /
        ((j + 1).factorial : ℝ) →
      (F : ℝ) / 2 ^ p ≤ chiSf (j + 1) ((tn : ℝ) / td) →
      (acc : ℝ) / 2 ^ p ≤ ∑ i ∈ range j, poisW ((ln : ℝ) / ld / 2) i * chiSf (i + 1) ((tn : ℝ) / td) →
      (sP : ℝ) / 2 ^ p ≤ ∑ i ∈ range j, poisW ((ln : ℝ) / ld / 2) i →
      ((qLoopLo (sc p) tn td ln ld n j P C F acc sP).1 : ℝ) / 2 ^ p ≤
          ∑ i ∈ range (j + n), poisW ((ln : ℝ) / ld / 2) i * chiSf (i + 1) ((tn : ℝ) / td) ∧
        ((qLoopLo (sc p) tn td ln ld n j P C F acc sP).2 : ℝ) / 2 ^ p ≤
          ∑ i ∈ range (j + n), poisW ((ln : ℝ) / ld / 2) i := by
  intro n
  induction n with
  | zero =>
    intro j P C F acc sP _ _ _ hacc hsP
    exact ⟨hacc, hsP⟩
  | succ n ih =>
    intro j P C F acc sP hP hC hF hacc hsP
    have hS : (0 : ℝ) < 2 ^ p := by positivity
    have hμ : (0 : ℝ) ≤ (ln : ℝ) / ld / 2 := by positivity
    have hz : (0 : ℝ) ≤ (tn : ℝ) / td / 2 := by positivity
    have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hjp2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hP0 : (0 : ℝ) ≤ (P : ℝ) / 2 ^ p := by positivity
    have hF0 : (0 : ℝ) ≤ (F : ℝ) / 2 ^ p := by positivity
    have hpw := poisW_nonneg hμ j
    have heq : qLoopLo (sc p) tn td ln ld (n + 1) j P C F acc sP =
        qLoopLo (sc p) tn td ln ld n (j + 1) (P * ln / (2 * ld * (j + 1)))
          (C * tn / (2 * td * (j + 2))) (F + C * tn / (2 * td * (j + 2)))
          (acc + P * F / sc p) (sP + P) := rfl
    rw [heq, show j + (n + 1) = j + 1 + n by ring]
    apply ih
    · -- P'
      rw [nvqlo_poisW_succ]
      have h1 : (((P * ln / (2 * ld * (j + 1)) : ℕ) : ℝ)) ≤
          ((P * ln : ℕ) : ℝ) / ((2 * ld * (j + 1) : ℕ) : ℝ) := natDiv_le _ _
      calc (((P * ln / (2 * ld * (j + 1)) : ℕ) : ℝ)) / 2 ^ p
          ≤ (((P * ln : ℕ) : ℝ) / ((2 * ld * (j + 1) : ℕ) : ℝ)) / 2 ^ p :=
            div_le_div_of_nonneg_right h1 hS.le
        _ = (P : ℝ) / 2 ^ p * ((ln : ℝ) / ld / 2) / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ poisW ((ln : ℝ) / ld / 2) j * ((ln : ℝ) / ld / 2) / ((j + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hjp.le
            exact mul_le_mul_of_nonneg_right hP hμ
    · -- C'
      rw [nvqlo_c_succ]
      have h1 : (((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ)) ≤
          ((C * tn : ℕ) : ℝ) / ((2 * td * (j + 2) : ℕ) : ℝ) := natDiv_le _ _
      calc (((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ)) / 2 ^ p
          ≤ (((C * tn : ℕ) : ℝ) / ((2 * td * (j + 2) : ℕ) : ℝ)) / 2 ^ p :=
            div_le_div_of_nonneg_right h1 hS.le
        _ = (C : ℝ) / 2 ^ p * ((tn : ℝ) / td / 2) / ((j + 2 : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hjp2.le
            exact mul_le_mul_of_nonneg_right hC hz
    · -- F'
      rw [nvqlo_chiSf_succ]
      have hC' : (((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ)) / 2 ^ p ≤
          Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (j + 1 + 1) /
            (((j + 1 + 1).factorial : ℕ) : ℝ) := by
        rw [nvqlo_c_succ]
        have h1 : (((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ)) ≤
            ((C * tn : ℕ) : ℝ) / ((2 * td * (j + 2) : ℕ) : ℝ) := natDiv_le _ _
        calc (((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ)) / 2 ^ p
            ≤ (((C * tn : ℕ) : ℝ) / ((2 * td * (j + 2) : ℕ) : ℝ)) / 2 ^ p :=
              div_le_div_of_nonneg_right h1 hS.le
          _ = (C : ℝ) / 2 ^ p * ((tn : ℝ) / td / 2) / ((j + 2 : ℕ) : ℝ) := by
              push_cast; field_simp
          _ ≤ _ := by
              apply div_le_div_of_nonneg_right _ hjp2.le
              exact mul_le_mul_of_nonneg_right hC hz
      push_cast at hC' ⊢
      have : ((F : ℝ) + (C * tn / (2 * td * (j + 2)) : ℕ)) / 2 ^ p =
          (F : ℝ) / 2 ^ p + ((C * tn / (2 * td * (j + 2)) : ℕ) : ℝ) / 2 ^ p := by ring
      linarith
    · -- acc'
      rw [Finset.sum_range_succ]
      have h1 : (((P * F / sc p : ℕ) : ℝ)) ≤ ((P * F : ℕ) : ℝ) / ((sc p : ℕ) : ℝ) := natDiv_le _ _
      have h2 : (((P * F / sc p : ℕ) : ℝ)) / 2 ^ p ≤
          poisW ((ln : ℝ) / ld / 2) j * chiSf (j + 1) ((tn : ℝ) / td) := by
        calc (((P * F / sc p : ℕ) : ℝ)) / 2 ^ p
            ≤ (((P * F : ℕ) : ℝ) / ((sc p : ℕ) : ℝ)) / 2 ^ p :=
              div_le_div_of_nonneg_right h1 hS.le
          _ = (P : ℝ) / 2 ^ p * ((F : ℝ) / 2 ^ p) := by
              rw [sc_eq]; push_cast; field_simp
          _ ≤ _ := mul_le_mul hP hF hF0 hpw
      have : ((acc + P * F / sc p : ℕ) : ℝ) / 2 ^ p =
          (acc : ℝ) / 2 ^ p + (((P * F / sc p : ℕ) : ℝ)) / 2 ^ p := by
        push_cast; ring
      rw [this]
      linarith
    · -- sP'
      rw [Finset.sum_range_succ]
      have : ((sP + P : ℕ) : ℝ) / 2 ^ p = (sP : ℝ) / 2 ^ p + (P : ℝ) / 2 ^ p := by
        push_cast; ring
      rw [this]
      linarith

/-- The lower Poisson sum computed inside `ivQtail` (used by the upper end). -/
theorem ivQtail_lo {p tn td ln ld J : ℕ} {I : Iv} (h : ivQtail p tn td ln ld J = some I) :
    (I.1 : ℝ) / 2 ^ p ≤ ∑ j ∈ range J, poisW ((ln : ℝ) / ld / 2) j * chiSf (j + 1) ((tn : ℝ) / td) := by
  unfold ivQtail at h
  split_ifs at h with hd
  obtain ⟨htd, hld⟩ := hd
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  generalize hEt : ivExp p (ivRat p (-(tn : ℤ)) (2 * td)) = rEt at h
  generalize hEm : ivExp p (ivRat p (-(ln : ℤ)) (2 * ld)) = rEm at h
  cases rEt with
  | none => simp at h
  | some Et =>
  cases rEm with
  | none => simp at h
  | some Em =>
  have h := Option.some.inj h
  subst h
  have hz0 : (0 : ℝ) ≤ (tn : ℝ) / td / 2 := by positivity
  have hm0 : (0 : ℝ) ≤ (ln : ℝ) / ld / 2 := by positivity
  have hrt : (((-(tn : ℤ) : ℤ) : ℝ)) / (((2 * td : ℕ)) : ℝ) = -((tn : ℝ) / td / 2) := by
    push_cast; field_simp
  have hrm : (((-(ln : ℤ) : ℤ) : ℝ)) / (((2 * ld : ℕ)) : ℝ) = -((ln : ℝ) / ld / 2) := by
    push_cast; field_simp
  have hMt := mem_ivExp (mem_ivRat p (-(tn : ℤ)) (show 0 < 2 * td by omega)) hEt
  have hMm := mem_ivExp (mem_ivRat p (-(ln : ℤ)) (show 0 < 2 * ld by omega)) hEm
  rw [hrt] at hMt
  rw [hrm] at hMm
  have hEtl : (((Et.1.toNat : ℕ) : ℝ)) / 2 ^ p ≤ Real.exp (-((tn : ℝ) / td / 2)) :=
    nvqlo_toNat_div p (Real.exp_pos _).le hMt.1
  have hEml : (((Em.1.toNat : ℕ) : ℝ)) / 2 ^ p ≤ Real.exp (-((ln : ℝ) / ld / 2)) :=
    nvqlo_toNat_div p (Real.exp_pos _).le hMm.1
  set etl := Et.1.toNat with hetl
  have hCl : (((etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p ≤
      Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (0 + 1) / ((0 + 1).factorial : ℝ) := by
    have h1 : (((etl * tn / (2 * td) : ℕ) : ℝ)) ≤ ((etl * tn : ℕ) : ℝ) / ((2 * td : ℕ) : ℝ) :=
      natDiv_le _ _
    calc (((etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p
        ≤ (((etl * tn : ℕ) : ℝ) / ((2 * td : ℕ) : ℝ)) / 2 ^ p :=
          div_le_div_of_nonneg_right h1 hS.le
      _ = (etl : ℝ) / 2 ^ p * ((tn : ℝ) / td / 2) := by
          push_cast; field_simp
      _ ≤ Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) := mul_le_mul_of_nonneg_right hEtl hz0
      _ = _ := by simp
  have hFl : (((etl + etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p ≤ chiSf (0 + 1) ((tn : ℝ) / td) := by
    rw [zero_add, GwQ1.chiSf_one]
    have : (((etl + etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p =
        (etl : ℝ) / 2 ^ p + (((etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p := by
      push_cast; ring
    rw [this]
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hCl
    linarith
  have hPl : (((Em.1.toNat : ℕ) : ℝ)) / 2 ^ p ≤ poisW ((ln : ℝ) / ld / 2) 0 := by
    unfold poisW; simpa using hEml
  have key := (qLoopLo_sound (p := p) (tn := tn) (td := td) (ln := ln) (ld := ld) htd hld J 0
    Em.1.toNat (etl * tn / (2 * td)) (etl + etl * tn / (2 * td)) 0 0 hPl hCl hFl
    (by simp) (by simp)).1
  rw [zero_add] at key
  push_cast
  exact key

end GwPaper.Nv
