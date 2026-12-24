-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.NvQtailLo

/-!
# Nv: upper end of the noncentral chi-square enclosure and the combined statement

`ivQtail p tn td ln ld J = some I` implies `UBnd J t λ ≤ I.2/2^p`; together with the lower end and the
bracket: `I` encloses `Bnd J t λ`, `Qtail t λ` and `UBnd J t λ` (`t = tn/td`, `λ = ln/ld`).

Proof plan.
* `qLoopHi_sound`: as `qLoopLo_sound` with all inequalities reversed and `le_natDiv_succ` for the `+1`
  roundings; products: `p_j S_{j+1} ≤ (P/S)(F/S) ≤ (P*F/S + 1 : ℕ)/S` (`mul_le_mul` with
  `poisW_nonneg`, `chiSf_nonneg`).
* `ivQtail_hi`: unfold `ivQtail` as in `ivQtail_lo`. Upper ends of `exp` (`Int.toNat` of an upper end
  `z ≥ value ≥ 0` equals `z`: `Int.toNat_of_nonneg`). `qLoopHi_sound` at `j = 0` gives
  `T_J ≤ accHi/S`; `qLoopLo_sound` (second component) gives `sPlo/S ≤ P_J`. By `UBnd_eq`:
  `UBnd = T_J + 1 - P_J ≤ (accHi + (S - sPlo : ℕ))/S`, using `(S:ℝ) - sPlo ≤ ((S - sPlo : ℕ) : ℝ)`
  (cases `sPlo ≤ S`: `Nat.cast_sub`; otherwise the left side is negative and the right side `0`).
  `UBnd ≤ 1 = S/S` (`UBnd_le_one`). Hence `UBnd ≤ min(...)/S` (`Nat.cast_min`, `le_min`, `min_div_div_right`).
* `mem_ivQtail`: lower ends `ivQtail_lo` + `trunc_le_Bnd`/`trunc_le_Qtail`/`GwQ9.Qtail_le_UBnd`; upper ends
  `ivQtail_hi` + `GwQ1.Bnd_le_Qtail`, `GwQ9.Qtail_le_UBnd`. Non-negativity of `t, λ`: `div_nonneg`, casts.
-/

open Real Finset GwQ1

namespace GwPaper.Nv

private lemma nvqhi_toNat_ge (p : ℕ) {z : ℤ} {x : ℝ} (h : x ≤ (z : ℝ) / 2 ^ p) :
    x ≤ ((z.toNat : ℕ) : ℝ) / 2 ^ p := by
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  refine h.trans (div_le_div_of_nonneg_right ?_ hS.le)
  exact_mod_cast Int.self_le_toNat z

private lemma nvqhi_mul (p A M D : ℕ) (hD : 0 < D) {x r : ℝ} (hx : x ≤ (A : ℝ) / 2 ^ p)
    (hr : r = (M : ℝ) / D) (hr0 : 0 ≤ r) :
    x * r ≤ ((A * M / D + 1 : ℕ) : ℝ) / 2 ^ p := by
  have hS : (0 : ℝ) < 2 ^ p := by positivity
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  calc x * r ≤ (A : ℝ) / 2 ^ p * r := mul_le_mul_of_nonneg_right hx hr0
    _ = (((A * M : ℕ) : ℝ) / (D : ℝ)) / 2 ^ p := by rw [hr]; push_cast; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (le_natDiv_succ _ hD) hS.le

private lemma nvqhi_poisW_succ (μ : ℝ) (j : ℕ) :
    poisW μ (j + 1) = poisW μ j * (μ / ((j + 1 : ℕ) : ℝ)) := by
  unfold poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma nvqhi_c_succ (τ e : ℝ) (j : ℕ) :
    e * τ ^ (j + 1 + 1) / ((j + 1 + 1).factorial : ℝ) =
      e * τ ^ (j + 1) / ((j + 1).factorial : ℝ) * (τ / ((j + 2 : ℕ) : ℝ)) := by
  rw [pow_succ, show j + 1 + 1 = (j + 1) + 1 from rfl, Nat.factorial_succ]
  push_cast
  field_simp

private lemma nvqhi_chiSf_succ (z : ℝ) (j : ℕ) :
    chiSf (j + 1 + 1) z = chiSf (j + 1) z +
      Real.exp (-(z / 2)) * (z / 2) ^ (j + 1 + 1) / (((j + 1 + 1).factorial : ℕ) : ℝ) := by
  unfold chiSf
  rw [tailPoly_succ (j + 1) z]
  ring

theorem qLoopHi_sound {p tn td ln ld : ℕ} (htd : 0 < td) (hld : 0 < ld) :
    ∀ n j P C F acc : ℕ,
      poisW ((ln : ℝ) / ld / 2) j ≤ (P : ℝ) / 2 ^ p →
      Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
        (C : ℝ) / 2 ^ p →
      chiSf (j + 1) ((tn : ℝ) / td) ≤ (F : ℝ) / 2 ^ p →
      ∑ i ∈ range j, poisW ((ln : ℝ) / ld / 2) i * chiSf (i + 1) ((tn : ℝ) / td) ≤ (acc : ℝ) / 2 ^ p →
      ∑ i ∈ range (j + n), poisW ((ln : ℝ) / ld / 2) i * chiSf (i + 1) ((tn : ℝ) / td) ≤
        (qLoopHi (sc p) tn td ln ld n j P C F acc : ℝ) / 2 ^ p := by
  intro n
  induction n with
  | zero =>
    intro j P C F acc _ _ _ hacc
    exact hacc
  | succ n ih =>
    intro j P C F acc hP hC hF hacc
    have hS : (0 : ℝ) < 2 ^ p := by positivity
    have hμ : (0 : ℝ) ≤ (ln : ℝ) / ld / 2 := by positivity
    have hz : (0 : ℝ) ≤ (tn : ℝ) / td / 2 := by positivity
    have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hjp2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hP0 : (0 : ℝ) ≤ poisW ((ln : ℝ) / ld / 2) j := poisW_nonneg hμ j
    have hF0 : (0 : ℝ) ≤ chiSf (j + 1) ((tn : ℝ) / td) := chiSf_nonneg _ (by positivity)
    have hPc : (0 : ℝ) ≤ (P : ℝ) / 2 ^ p := by positivity
    have heq : qLoopHi (sc p) tn td ln ld (n + 1) j P C F acc =
        qLoopHi (sc p) tn td ln ld n (j + 1) (P * ln / (2 * ld * (j + 1)) + 1)
          (C * tn / (2 * td * (j + 2)) + 1) (F + (C * tn / (2 * td * (j + 2)) + 1))
          (acc + P * F / sc p + 1) := rfl
    have hC' : Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (j + 1 + 1) /
        (((j + 1 + 1).factorial : ℕ) : ℝ) ≤ (((C * tn / (2 * td * (j + 2)) + 1 : ℕ) : ℝ)) / 2 ^ p := by
      rw [nvqhi_c_succ]
      exact nvqhi_mul p C tn (2 * td * (j + 2)) (by positivity) hC
        (by push_cast; field_simp) (by positivity)
    rw [heq, show j + (n + 1) = j + 1 + n by ring]
    apply ih
    · rw [nvqhi_poisW_succ]
      exact nvqhi_mul p P ln (2 * ld * (j + 1)) (by positivity) hP
        (by push_cast; field_simp) (by positivity)
    · exact hC'
    · rw [nvqhi_chiSf_succ]
      have : ((F + (C * tn / (2 * td * (j + 2)) + 1) : ℕ) : ℝ) / 2 ^ p =
          (F : ℝ) / 2 ^ p + (((C * tn / (2 * td * (j + 2)) + 1 : ℕ) : ℝ)) / 2 ^ p := by
        push_cast; ring
      rw [this]
      push_cast at hC' ⊢
      linarith
    · rw [Finset.sum_range_succ]
      have h2 : poisW ((ln : ℝ) / ld / 2) j * chiSf (j + 1) ((tn : ℝ) / td) ≤
          (((P * F / sc p + 1 : ℕ) : ℝ)) / 2 ^ p := by
        calc poisW ((ln : ℝ) / ld / 2) j * chiSf (j + 1) ((tn : ℝ) / td)
            ≤ (P : ℝ) / 2 ^ p * ((F : ℝ) / 2 ^ p) := mul_le_mul hP hF hF0 hPc
          _ = (((P * F : ℕ) : ℝ) / ((sc p : ℕ) : ℝ)) / 2 ^ p := by
              rw [sc_eq]; push_cast; field_simp
          _ ≤ _ := div_le_div_of_nonneg_right (le_natDiv_succ _ (sc_pos p)) hS.le
      have : ((acc + P * F / sc p + 1 : ℕ) : ℝ) / 2 ^ p =
          (acc : ℝ) / 2 ^ p + (((P * F / sc p + 1 : ℕ) : ℝ)) / 2 ^ p := by
        push_cast; ring
      rw [this]
      linarith

private lemma nvqhi_toNat_div (p : ℕ) {z : ℤ} {x : ℝ} (hx : 0 ≤ x) (h : (z : ℝ) / 2 ^ p ≤ x) :
    ((z.toNat : ℕ) : ℝ) / 2 ^ p ≤ x := by
  rcases le_or_gt 0 z with hz | hz
  · have e : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    rw [e]; exact h
  · rw [Int.toNat_eq_zero.2 hz.le]; simpa using hx

theorem ivQtail_hi {p tn td ln ld J : ℕ} {I : Iv} (h : ivQtail p tn td ln ld J = some I) :
    GwQ9.UBnd J ((tn : ℝ) / td) ((ln : ℝ) / ld) ≤ (I.2 : ℝ) / 2 ^ p := by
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
    nvqhi_toNat_div p (Real.exp_pos _).le hMt.1
  have hEml : (((Em.1.toNat : ℕ) : ℝ)) / 2 ^ p ≤ Real.exp (-((ln : ℝ) / ld / 2)) :=
    nvqhi_toNat_div p (Real.exp_pos _).le hMm.1
  have hEth : Real.exp (-((tn : ℝ) / td / 2)) ≤ (((Et.2.toNat : ℕ) : ℝ)) / 2 ^ p :=
    nvqhi_toNat_ge p hMt.2
  have hEmh : Real.exp (-((ln : ℝ) / ld / 2)) ≤ (((Em.2.toNat : ℕ) : ℝ)) / 2 ^ p :=
    nvqhi_toNat_ge p hMm.2
  set etl := Et.1.toNat with hetl
  set eth := Et.2.toNat with heth
  -- lower loop (only the Poisson-sum component is needed)
  have hCl : (((etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p ≤
      Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (0 + 1) / ((0 + 1).factorial : ℝ) := by
    have h1 : (((etl * tn / (2 * td) : ℕ) : ℝ)) ≤ ((etl * tn : ℕ) : ℝ) / ((2 * td : ℕ) : ℝ) :=
      natDiv_le _ _
    calc (((etl * tn / (2 * td) : ℕ) : ℝ)) / 2 ^ p
        ≤ (((etl * tn : ℕ) : ℝ) / ((2 * td : ℕ) : ℝ)) / 2 ^ p :=
          div_le_div_of_nonneg_right h1 hS.le
      _ = (etl : ℝ) / 2 ^ p * ((tn : ℝ) / td / 2) := by
          push_cast; field_simp
      _ ≤ Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) :=
          mul_le_mul_of_nonneg_right hEtl hz0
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
  have keyL := (qLoopLo_sound (p := p) (tn := tn) (td := td) (ln := ln) (ld := ld) htd hld J 0
    Em.1.toNat (etl * tn / (2 * td)) (etl + etl * tn / (2 * td)) 0 0 hPl hCl hFl
    (by simp) (by simp)).2
  rw [zero_add] at keyL
  -- upper loop
  have hCh : Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (0 + 1) / ((0 + 1).factorial : ℝ) ≤
      (((eth * tn / (2 * td) + 1 : ℕ) : ℝ)) / 2 ^ p := by
    have : Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) ^ (0 + 1) / ((0 + 1).factorial : ℝ) =
        Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) := by simp
    rw [this]
    exact nvqhi_mul p eth tn (2 * td) (by positivity) hEth (by push_cast; field_simp) (by positivity)
  have hFh : chiSf (0 + 1) ((tn : ℝ) / td) ≤
      (((eth + (eth * tn / (2 * td) + 1) : ℕ) : ℝ)) / 2 ^ p := by
    rw [zero_add, GwQ1.chiSf_one]
    have : (((eth + (eth * tn / (2 * td) + 1) : ℕ) : ℝ)) / 2 ^ p =
        (eth : ℝ) / 2 ^ p + (((eth * tn / (2 * td) + 1 : ℕ) : ℝ)) / 2 ^ p := by
      push_cast; ring
    rw [this]
    have e : Real.exp (-((tn : ℝ) / td / 2)) * (1 + (tn : ℝ) / td / 2) =
        Real.exp (-((tn : ℝ) / td / 2)) + Real.exp (-((tn : ℝ) / td / 2)) * ((tn : ℝ) / td / 2) := by
      ring
    rw [e]
    simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hCh
    linarith
  have hPh : poisW ((ln : ℝ) / ld / 2) 0 ≤ (((Em.2.toNat : ℕ) : ℝ)) / 2 ^ p := by
    unfold poisW; simpa using hEmh
  have keyH := qLoopHi_sound (p := p) (tn := tn) (td := td) (ln := ln) (ld := ld) htd hld J 0
    Em.2.toNat (eth * tn / (2 * td) + 1) (eth + (eth * tn / (2 * td) + 1)) 0 hPh hCh hFh
    (by simp)
  rw [zero_add] at keyH
  -- combine
  generalize (qLoopLo (sc p) tn td ln ld J 0 Em.1.toNat (etl * tn / (2 * td))
    (etl + etl * tn / (2 * td)) 0 0).2 = L at keyL
  generalize qLoopHi (sc p) tn td ln ld J 0 Em.2.toNat (eth * tn / (2 * td) + 1)
    (eth + (eth * tn / (2 * td) + 1)) 0 = H at keyH
  have hU := UBnd_eq J ((tn : ℝ) / td) ((ln : ℝ) / ld)
  have hU1 := UBnd_le_one J (t := (tn : ℝ) / td) (lam := (ln : ℝ) / ld) (by positivity) (by positivity)
  have hSL : (sc p : ℝ) / 2 ^ p - (L : ℝ) / 2 ^ p ≤ ((sc p - L : ℕ) : ℝ) / 2 ^ p := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hS.le
    by_cases hL : L ≤ sc p
    · rw [Nat.cast_sub hL]
    · push Not at hL
      rw [Nat.sub_eq_zero_of_le hL.le]
      have : (sc p : ℝ) ≤ L := by exact_mod_cast hL.le
      simp; linarith
  have hsc : (sc p : ℝ) / 2 ^ p = 1 := by rw [sc_eq]; field_simp
  rw [Int.cast_natCast, Nat.cast_min, ← min_div_div_right hS.le]
  apply le_min
  · rw [sc_eq] at *
    rw [div_self hS.ne']; exact hU1
  · push_cast
    have : ((H : ℝ) + ((sc p - L : ℕ) : ℝ)) / 2 ^ p = (H : ℝ) / 2 ^ p + ((sc p - L : ℕ) : ℝ) / 2 ^ p := by
      ring
    rw [this]
    linarith

theorem mem_ivQtail {p tn td ln ld J : ℕ} {I : Iv} (h : ivQtail p tn td ln ld J = some I) :
    Mem p I (Qtail ((tn : ℝ) / td) ((ln : ℝ) / ld)) ∧
      Mem p I (Bnd J ((tn : ℝ) / td) ((ln : ℝ) / ld)) ∧
      Mem p I (GwQ9.UBnd J ((tn : ℝ) / td) ((ln : ℝ) / ld)) := by
  have ht : (0 : ℝ) ≤ (tn : ℝ) / td := by positivity
  have hl : (0 : ℝ) ≤ (ln : ℝ) / ld := by positivity
  have hlo := ivQtail_lo h
  have hhi := ivQtail_hi h
  have h1 := trunc_le_Bnd J ht hl
  have h2 := trunc_le_Qtail J ht hl
  have h3 := Bnd_le_Qtail J ht hl
  have h4 := GwQ9.Qtail_le_UBnd J ht hl
  have h5 : GwQ9.UBnd J ((tn : ℝ) / td) ((ln : ℝ) / ld) ≤ _ := hhi
  have h6 : Bnd J ((tn : ℝ) / td) ((ln : ℝ) / ld) ≤ GwQ9.UBnd J ((tn : ℝ) / td) ((ln : ℝ) / ld) :=
    h3.trans h4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end GwPaper.Nv
