-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.IcSqMain
import GwPaper.IcCapMean

/-!
# Ic: upper bound of the capped second moment `sqUp + lrUp² · chiSf 1 t` by the evaluator

Package `IcCapM2`. Notation: `λ = 2(a/B)`, `t = 2(tn/td)`, `τ = tn/td`, `S = 2^512`, `Q = 2^128`,
`e^{-τ} ≤ Ec/Q`.
* `ic_capOk_spec`: what `icCapOk tn td J a B = true` means (five natural-number inequalities).
* `ic_lrUp_sound`, `ic_lrUp_nonneg`: `0 ≤ lrUp λ t J ≤ icLrUp / S` when `a tn < (J+1)(J+2) B td` (i.e. `λt/4 < (J+1)(J+2)`).
* `ic_sqTail_sound`: the tail term of `sqUp` times `e^{-λ}` is `≤ icSqTail / (S Q²)` when `4 a tn < (J+2)(J+3) B td`.
* `ic_m2Up_sound`: `sqUp λ t J + lrUp λ t J ^ 2 · chiSf 1 t ≤ icM2Up / (S Q²)` when `icCapOk … = true`.

## Proof plan
* `ic_capOk_spec`: unfold `icCapOk`; `Bool.and_eq_true`, `Nat.blt_eq`, `Nat.ble_eq` (`simp` with these), `tauto`.
* `ic_lrUp_sound`: `ic_serUp_sum GwQ5.sP_pos` with the same `T j = e^{-λ/2}(λt/4)^j/(j!(j+1)!)` and ratio as in
  `ic_lrLo_sound` (IcCapMean), start `T 0 = e^{-a/B} ≤ icExpUp a B / S` (`ic_expUp_sound`). The second
  component bounds `T J = e^{-λ/2} z^J/(J!(J+1)!)`; the factor `1/(1 - z/((J+1)(J+2))) = W/(W - a tn)`,
  `W = (J+1)(J+2) B td` (`field_simp`, `Nat.cast_sub` with `a tn < W`); `GwQ5.le_div_succ` for the rounding.
  `lrUp λ t J = Σ_{j<J} T j + T J / (1 - z/((J+1)(J+2)))` (`unfold lrUp; ring`).
* `ic_lrUp_nonneg`: all terms nonnegative and `1 - z/((J+1)(J+2)) > 0`; `positivity` after `div_pos`.
* `ic_sqTail_sound`: `ic_serUp_sum GwQ5.sP_pos (fun _ => 4 a tn) (fun n => B td ((n+2)(n+3)))` with
  `y n = e^{-λ}(λt)^n/((n+1)!(n+2)!)`, `λt = 4 a tn/(B td)`; start `y 0 = e^{-λ}/2 ≤ (⌊e2/2⌋+1)/S`
  (`ic_e2_sound`, `GwQ5.le_div_succ`); then `e^{-λ}·8 e^{-τ} τ² (λt)^J/(…)/(1 - λt/((J+2)(J+3)))
  = 8 e^{-τ} τ² y_J H/(H - 4 a tn)`, `H = (J+2)(J+3) B td` (`field_simp`), and `mul_le_mul` with `hEc`.
* `ic_m2Up_sound`: unfold `sqUp` (`mul_add`): `e^{-λ}(Σ_n icT λ n (1 - chiSf (n+1) t)) + e^{-λ}·tail`
  (the summand of `sqUp` is `icT λ n * (1 - chiSf (n+1) t)` by `rfl`/`unfold icT`); `ic_sqMain_sound`
  (`tn < (J+2) td`, `1 ≤ J` from `ic_capOk_spec`), `ic_sqTail_sound`; for `lrUp² chiSf 1 t`:
  `pow_le_pow_left₀ (ic_lrUp_nonneg …) (ic_lrUp_sound …) 2`, `ic_S1hi_ge`, and
  `(u/S)² (h/Q) = (u u h Q / S)/(S Q²) ≤ (⌊u u h Q/S⌋+1)/(S Q²)` (`GwQ5.le_div_succ`). Unfold `icM2Up`,
  `Nat.cast_add`, `add_div`, `add_le_add`.
-/

open Real Finset

namespace GwPaper.Ik

private lemma icm_sQ_pos : 0 < GwQ9.sQ := by
  unfold GwQ9.sQ; rw [Nat.pow_eq]; positivity

theorem ic_capOk_spec {tn td J a B : ℕ} (h : icCapOk tn td J a B = true) :
    a * tn < (J + 1) * (J + 2) * B * td ∧ 2 * tn ≤ (J + 3) * td ∧
      4 * a * tn < (J + 2) * (J + 3) * B * td ∧ tn < (J + 2) * td ∧ 1 ≤ J := by
  simp only [icCapOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  tauto

/-- The sequence `T j = e^{-λ/2} (λt/4)^j/(j!(j+1)!)` and its ratio. -/
private lemma icm_T_rec (tn td a B : ℕ) (hB : 0 < B) (htd : 0 < td) {lam t : ℝ}
    (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td)) :
    ∀ i : ℕ, (fun j : ℕ => Real.exp (-(lam / 2)) * ((lam * t / 4) ^ j /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) (i + 1) =
      (fun j : ℕ => Real.exp (-(lam / 2)) * ((lam * t / 4) ^ j /
        ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) i * ((a * tn : ℕ) : ℝ) /
        ((B * td * ((i + 1) * (i + 2)) : ℕ) : ℝ) := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hz : lam * t / 4 = (a : ℝ) * tn / ((B : ℝ) * td) := by
    rw [hlam, ht]; field_simp; ring
  intro i
  simp only []
  rw [hz]
  push_cast
  rw [pow_succ]
  simp only [Nat.factorial_succ]
  push_cast
  have hi : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  field_simp
  ring

private lemma icm_z_lt (tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td)
    (hz : a * tn < (J + 1) * (J + 2) * B * td) {lam t : ℝ}
    (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td)) :
    lam * t / 4 < ((J : ℝ) + 1) * ((J : ℝ) + 2) := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hz' : (a : ℝ) * tn < ((J : ℝ) + 1) * ((J : ℝ) + 2) * B * td := by exact_mod_cast hz
  have e : lam * t / 4 = (a : ℝ) * tn / ((B : ℝ) * td) := by
    rw [hlam, ht]; field_simp; ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

theorem ic_lrUp_sound (tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) (hz : a * tn < (J + 1) * (J + 2) * B * td)
    {lam t : ℝ} (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td)) :
    lrUp lam t J ≤ (icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ) := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hz0 : (a : ℝ) * tn / ((B : ℝ) * td) = lam * t / 4 := by
    rw [hlam, ht]; field_simp; ring
  have hμ : lam / 2 = (a : ℝ) / B := by rw [hlam]; ring
  have hrec := icm_T_rec tn td a B hB htd hlam ht
  set T : ℕ → ℝ := fun j => Real.exp (-(lam / 2)) * ((lam * t / 4) ^ j /
    ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) with hT
  have hden : ∀ i, 0 < B * td * ((i + 1) * (i + 2)) := fun i => by positivity
  have hx : T 0 ≤ (icExpUp a B : ℝ) / (GwQ5.sP : ℝ) := by
    have := ic_expUp_sound a B hB
    simp only [hT]
    rw [hμ]
    simpa using this
  obtain ⟨h1, h2⟩ := ic_serUp_sum GwQ5.sP_pos (fun _ => a * tn)
    (fun j => B * td * ((j + 1) * (j + 2))) hden T hrec J _ hx
  set p := icSerUp (fun _ => a * tn) (fun j => B * td * ((j + 1) * (j + 2))) J 0 (icExpUp a B) 0 with hp
  have hzr := icm_z_lt tn td J a B hB htd hz hlam ht
  have hWpos : 0 < (J + 1) * (J + 2) * B * td := by positivity
  have hsub : 0 < (J + 1) * (J + 2) * B * td - a * tn := Nat.sub_pos_of_lt hz
  have hsub' : (0 : ℝ) < (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ) := by exact_mod_cast hsub
  have hcast : (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ) =
      ((J : ℝ) + 1) * ((J : ℝ) + 2) * B * td - (a : ℝ) * tn := by
    rw [Nat.cast_sub hz.le]; push_cast; ring
  have hfac : 1 / (1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2))) =
      (((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ) := by
    rw [hcast, ← hz0]
    push_cast
    have hJ1 : (0 : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 2) := by positivity
    have hne : ((J : ℝ) + 1) * ((J : ℝ) + 2) * B * td - (a : ℝ) * tn ≠ 0 := by
      rw [← hcast]; exact hsub'.ne'
    field_simp
  have hTJ : T J ≤ (p.2 : ℝ) / (GwQ5.sP : ℝ) := h2
  have hzn : 0 ≤ lam * t / 4 := by rw [hlam, ht]; positivity
  have hlr : lrUp lam t J = ∑ j ∈ range J, T j + T J / (1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2))) := by
    unfold lrUp
    simp only [hT]
    rw [mul_add, Finset.mul_sum]
    ring
  have hdiv : T J / (1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2))) =
      T J * ((((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ)) := by
    rw [← hfac]; ring
  have hW0 : (0 : ℝ) ≤ ((((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ)) := by positivity
  have hnat := GwQ5.le_div_succ (p.2 * ((J + 1) * (J + 2) * B * td))
    ((J + 1) * (J + 2) * B * td - a * tn) hsub
  push_cast at hnat
  have hlast : T J * ((((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ)) ≤
      (((p.2 * ((J + 1) * (J + 2) * B * td) / ((J + 1) * (J + 2) * B * td - a * tn) + 1 : ℕ) : ℝ)) /
        (GwQ5.sP : ℝ) := by
    calc T J * ((((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ))
        ≤ (p.2 : ℝ) / (GwQ5.sP : ℝ) * ((((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hTJ hW0
      _ = ((p.2 : ℝ) * (((J + 1) * (J + 2) * B * td : ℕ) : ℝ) /
        (((J + 1) * (J + 2) * B * td - a * tn : ℕ) : ℝ)) / (GwQ5.sP : ℝ) := by
          push_cast; field_simp
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hs'.le
          push_cast at hnat ⊢
          exact hnat
  have hdef : (icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ) =
      (p.1 : ℝ) / (GwQ5.sP : ℝ) +
        (((p.2 * ((J + 1) * (J + 2) * B * td) / ((J + 1) * (J + 2) * B * td - a * tn) + 1 : ℕ) : ℝ)) /
          (GwQ5.sP : ℝ) := by
    have : (icLrUp tn td J a B : ℝ) = (p.1 : ℝ) +
        (((p.2 * ((J + 1) * (J + 2) * B * td) / ((J + 1) * (J + 2) * B * td - a * tn) + 1 : ℕ) : ℝ)) := by
      simp only [icLrUp, hp]
      push_cast
      ring
    rw [this]; ring
  rw [hlr, hdef]
  rw [hdiv]
  exact add_le_add h1 hlast

theorem ic_lrUp_nonneg (tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) (hz : a * tn < (J + 1) * (J + 2) * B * td)
    {lam t : ℝ} (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td)) :
    0 ≤ lrUp lam t J := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hzr := icm_z_lt tn td J a B hB htd hz hlam ht
  have hz0 : 0 ≤ lam * t / 4 := by
    rw [hlam, ht]; positivity
  have hpos : 0 < 1 - (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2)) := by
    have hJ1 : (0 : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 2) := by positivity
    have : (lam * t / 4) / (((J : ℝ) + 1) * ((J : ℝ) + 2)) < 1 := by
      rw [div_lt_one hJ1]; exact hzr
    linarith
  unfold lrUp
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg
  · apply Finset.sum_nonneg; intro j _; positivity
  · apply div_nonneg (by positivity) hpos.le

theorem ic_sqTail_sound (Ec tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td)
    (hy : 4 * a * tn < (J + 2) * (J + 3) * B * td) {lam t : ℝ}
    (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    Real.exp (-lam) * (8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ J /
        (((J + 1).factorial : ℝ) * ((J + 2).factorial : ℝ)) / (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3)))) ≤
      (icSqTail Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have htd' : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icm_sQ_pos
  have hlt : lam * t = 4 * (a : ℝ) * tn / ((B : ℝ) * td) := by
    rw [hlam, ht]; field_simp; ring
  have hτ : t / 2 = (tn : ℝ) / td := by rw [ht]; ring
  set y : ℕ → ℝ := fun n => Real.exp (-lam) * ((lam * t) ^ n /
    (((n + 1).factorial : ℝ) * ((n + 2).factorial : ℝ))) with hy_def
  have hrec : ∀ i, y (i + 1) = y i * ((fun _ => 4 * a * tn : ℕ → ℕ) i : ℝ) /
      (((fun n => B * td * ((n + 2) * (n + 3)) : ℕ → ℕ) i : ℕ) : ℝ) := by
    intro i
    simp only [hy_def]
    rw [hlt]
    push_cast
    rw [pow_succ]
    simp only [Nat.factorial_succ]
    push_cast
    have hi : (0 : ℝ) < ((i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hi2 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    ring
  have hden : ∀ i, 0 < (fun n => B * td * ((n + 2) * (n + 3)) : ℕ → ℕ) i := fun i => by
    simp only []; positivity
  have hx : y 0 ≤ ((icE2 a B / 2 + 1 : ℕ) : ℝ) / (GwQ5.sP : ℝ) := by
    have h1 := ic_e2_sound a B hB
    rw [← hlam] at h1
    have h2 := GwQ5.le_div_succ (icE2 a B) 2 (by norm_num)
    simp only [hy_def]
    simp only [pow_zero]
    push_cast at h2 ⊢
    have h3 : Real.exp (-lam) / 2 ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) / 2 := by linarith
    calc Real.exp (-lam) * (1 / (1 * (2 : ℝ))) = Real.exp (-lam) / 2 := by ring
      _ ≤ (icE2 a B : ℝ) / (GwQ5.sP : ℝ) / 2 := h3
      _ = ((icE2 a B : ℝ) / 2) / (GwQ5.sP : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hs'.le
  obtain ⟨_, h2⟩ := ic_serUp_sum GwQ5.sP_pos (fun _ => 4 * a * tn)
    (fun n => B * td * ((n + 2) * (n + 3))) hden y hrec J _ hx
  set yJ := (icSerUp (fun _ => 4 * a * tn) (fun n => B * td * ((n + 2) * (n + 3))) J 0
    (icE2 a B / 2 + 1) 0).2 with hyJ
  set H : ℕ := (J + 2) * (J + 3) * B * td with hH
  have hsub : 0 < H - 4 * a * tn := Nat.sub_pos_of_lt hy
  have hcast : ((H - 4 * a * tn : ℕ) : ℝ) = (H : ℝ) - 4 * a * tn := by
    rw [Nat.cast_sub hy.le]; push_cast; ring
  have hsub' : (0 : ℝ) < ((H - 4 * a * tn : ℕ) : ℝ) := by exact_mod_cast hsub
  have hHr : (H : ℝ) = ((J : ℝ) + 2) * ((J : ℝ) + 3) * B * td := by simp only [hH]; push_cast; ring
  have hfac : 1 / (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3))) =
      (H : ℝ) / ((H - 4 * a * tn : ℕ) : ℝ) := by
    rw [hcast, hlt, hHr]
    have hJ1 : (0 : ℝ) < ((J : ℝ) + 2) * ((J : ℝ) + 3) := by positivity
    have hne : ((J : ℝ) + 2) * ((J : ℝ) + 3) * B * td - 4 * (a : ℝ) * tn ≠ 0 := by
      rw [← hHr, ← hcast]; exact hsub'.ne'
    field_simp
  have key : Real.exp (-lam) * (8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ J /
        (((J + 1).factorial : ℝ) * ((J + 2).factorial : ℝ)) / (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3)))) =
      8 * Real.exp (-((tn : ℝ) / td)) * ((tn : ℝ) / td) ^ 2 * y J *
        ((H : ℝ) / ((H - 4 * a * tn : ℕ) : ℝ)) := by
    rw [← hfac, hτ]
    simp only [hy_def]
    ring
  rw [key]
  have hyJ0 : 0 ≤ y J := by simp only [hy_def]; rw [hlt]; positivity
  have hnat := GwQ5.le_div_succ (8 * Ec * yJ * tn * tn * H * GwQ9.sQ)
    (td * td * (H - 4 * a * tn)) (by positivity)
  have hexp0 := Real.exp_pos (-((tn : ℝ) / td))
  calc 8 * Real.exp (-((tn : ℝ) / td)) * ((tn : ℝ) / td) ^ 2 * y J *
        ((H : ℝ) / ((H - 4 * a * tn : ℕ) : ℝ))
      ≤ 8 * ((Ec : ℝ) / (GwQ9.sQ : ℝ)) * ((tn : ℝ) / td) ^ 2 * ((yJ : ℝ) / (GwQ5.sP : ℝ)) *
        ((H : ℝ) / ((H - 4 * a * tn : ℕ) : ℝ)) := by
        have hhh : (0 : ℝ) ≤ (H : ℝ) / ((H - 4 * a * tn : ℕ) : ℝ) := by positivity
        apply mul_le_mul_of_nonneg_right _ hhh
        apply mul_le_mul _ h2 hyJ0 (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hEc (by norm_num)
    _ = ((8 * Ec * yJ * tn * tn * H * GwQ9.sQ : ℕ) : ℝ) / ((td * td * (H - 4 * a * tn) : ℕ) : ℝ) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
        push_cast
        field_simp
    _ ≤ ((8 * Ec * yJ * tn * tn * H * GwQ9.sQ / (td * td * (H - 4 * a * tn)) + 1 : ℕ) : ℝ) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) :=
        div_le_div_of_nonneg_right hnat (by positivity)
    _ = _ := by
        simp only [icSqTail, hyJ, hH]

theorem ic_m2Up_sound (Ec tn td J a B : ℕ) (hB : 0 < B) (htd : 0 < td) (hok : icCapOk tn td J a B = true)
    {lam t : ℝ} (hlam : lam = 2 * ((a : ℝ) / B)) (ht : t = 2 * ((tn : ℝ) / td))
    (hEc : Real.exp (-((tn : ℝ) / td)) ≤ (Ec : ℝ) / (GwQ9.sQ : ℝ)) :
    sqUp lam t J + lrUp lam t J ^ 2 * GwQ1.chiSf 1 t ≤
      (icM2Up Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
  obtain ⟨hz, _, hy, hτ, hJ⟩ := ic_capOk_spec hok
  have hs' : (0 : ℝ) < (GwQ5.sP : ℝ) := by exact_mod_cast GwQ5.sP_pos
  have hq' : (0 : ℝ) < (GwQ9.sQ : ℝ) := by exact_mod_cast icm_sQ_pos
  have h1 := ic_sqMain_sound Ec tn td J a B hB htd hJ hτ hlam ht hEc
  have h2 := ic_sqTail_sound Ec tn td J a B hB htd hy hlam ht hEc
  have h3 := ic_lrUp_sound tn td J a B hB htd hz hlam ht
  have h4 := ic_lrUp_nonneg tn td J a B hB htd hz hlam ht
  have h5 := ic_S1hi_ge Ec tn td htd ht hEc
  have h6 : lrUp lam t J ^ 2 ≤ ((icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ)) ^ 2 :=
    pow_le_pow_left₀ h4 h3 2
  have h7 : lrUp lam t J ^ 2 * GwQ1.chiSf 1 t ≤
      ((icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ)) ^ 2 * ((icS1hi Ec tn td : ℝ) / (GwQ9.sQ : ℝ)) :=
    mul_le_mul h6 h5 (GwQ1.chiSf_nonneg 1 (by rw [ht]; positivity)) (by positivity)
  have h8 := GwQ5.le_div_succ (icLrUp tn td J a B * icLrUp tn td J a B * icS1hi Ec tn td * GwQ9.sQ)
    GwQ5.sP GwQ5.sP_pos
  have e1 : sqUp lam t J = Real.exp (-lam) * ∑ n ∈ range J, icT lam n * (1 - GwQ1.chiSf (n + 1) t) +
      Real.exp (-lam) * (8 * Real.exp (-(t / 2)) * (t / 2) ^ 2 * (lam * t) ^ J /
        (((J + 1).factorial : ℝ) * ((J + 2).factorial : ℝ)) / (1 - lam * t / (((J : ℝ) + 2) * ((J : ℝ) + 3)))) := by
    unfold sqUp icT
    ring
  have h9 : ((icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ)) ^ 2 * ((icS1hi Ec tn td : ℝ) / (GwQ9.sQ : ℝ)) ≤
      ((icLrUp tn td J a B * icLrUp tn td J a B * icS1hi Ec tn td * GwQ9.sQ / GwQ5.sP + 1 : ℕ) : ℝ) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    have : ((icLrUp tn td J a B : ℝ) / (GwQ5.sP : ℝ)) ^ 2 * ((icS1hi Ec tn td : ℝ) / (GwQ9.sQ : ℝ)) =
        ((((icLrUp tn td J a B * icLrUp tn td J a B * icS1hi Ec tn td * GwQ9.sQ : ℕ) : ℝ) /
          (GwQ5.sP : ℝ))) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
      push_cast; field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h8 (by positivity)
  have e2 : (icM2Up Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) =
      (icSqMain Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) +
      (icSqTail Ec tn td J a B : ℝ) / ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) +
      ((icLrUp tn td J a B * icLrUp tn td J a B * icS1hi Ec tn td * GwQ9.sQ / GwQ5.sP + 1 : ℕ) : ℝ) /
        ((GwQ5.sP : ℝ) * ((GwQ9.sQ : ℝ) * (GwQ9.sQ : ℝ))) := by
    unfold icM2Up
    push_cast
    ring
  rw [e1, e2]
  linarith

end GwPaper.Ik
