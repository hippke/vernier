-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.AdtDefs
import GwExponent.Algebra.PipeMFFoot
import GwExponent.Algebra.PipeChernoff

/-!
# Footprint of a linear alarm (package `AdtLinFoot`, ADT Lemma 4.2)

Source: `ADT.md` Lemma 4.2; Pipe's `prodLaw_lin_tail` (Hoeffding) and `mf_mass` (frame at `k = 8` + Markov).

Statements (`p(x) = ⟨w, sgn x⟩ + b`, `η ≥ 0` the notes' `1/L`).
* `linBad_card`: `FrameBound μ 8 K8`, `η > 0`: `|linBad μ w η| ≤ |Θ| K8 / η¹⁶`.
* `linRate_bound`: for means `μ0` with `|μ0| ≤ 1` and `|⟨w, μ0⟩| ≤ η ‖w‖` (i.e. `θ ∉ linBad`, or the null `μ0 = 0`):
  `P_{μ0}(p ≥ t) ≤ linRate w b t η`.
* `alarmRate_bound`: the same for the non-designated outcome of `t ≤ p` with designated outcome `d`.
* `linRate_nonneg`, `alarmRate_nonneg`.

Proof plan.
* `linBad_card`: `w = 0` (`∑ w² = 0` ⇒ every `w i = 0`, `Finset.sum_eq_zero_iff_of_nonneg`): `linBad = ∅`. Else
  `w̃ = w / ‖w‖` has `∑ w̃² = 1` and `η ‖w‖ < |⟨w, μ⟩| ↔ η < |⟨w̃, μ⟩|` (`Finset.mul_sum`, `abs_div`, `lt_div_iff₀`);
  so `linBad μ w η = mfBad μ w̃ η`; `mf_mass` gives `mass (uniformPrior Θ) ≤ K8/η¹⁶`; `mass = card/|Θ|`
  (`Finset.sum_const`, `nsmul_eq_mul`), multiply by `|Θ|` (`Θ` empty: both sides `0`).
* `linRate_bound`: `w = 0`: the event is the constant `t ≤ b`; `evProb` of a constant is `[t ≤ b] ∑ prodLaw = [t ≤ b]`
  (`∑_x prodLaw μ0 x = 1`: `Fintype.prod_sum`-style factorisation, copy `prodLaw_sum'` of `Streaming/Truncate`).
  `w ≠ 0`, `t̃ = (t - b)/‖w‖`: if `t̃ ≤ η` the rate is `exp 0 = 1 ≥` any probability (`evProb ≤ ∑ prodLaw = 1`,
  `prodLaw ≥ 0` from `|μ0| ≤ 1`). Else the event equals `t̃ ≤ ⟨w̃, sgn x⟩` (`le_div_iff₀`), `prodLaw_lin_tail μ0 w̃`
  with `⟨w̃, μ0⟩ ≤ η < t̃`; `exp(-(t̃ - ⟨w̃,μ0⟩)²/2) ≤ exp(-(t̃ - η)²/2)` (`Real.exp_le_exp`, `pow_le_pow_left₀`), and
  `max 0 (t̃ - η) = t̃ - η`.
* `alarmRate_bound`: `d = false`: the event is `t ≤ p`, `linRate_bound`. `d = true`: the event `p < t` implies
  `-t ≤ ⟨-w, sgn x⟩ + (-b)`; monotonicity of `evProb` (`prodLaw ≥ 0`), `linRate_bound` for `-w` (`|⟨-w,μ0⟩| = |⟨w,μ0⟩|`,
  `∑ (-w)² = ∑ w²`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- A product of sign laws with means in `[-1, 1]` is nonnegative. -/
private lemma lin_prodLaw_nonneg (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) (x : ι → Bool) :
    0 ≤ prodLaw μ x := by
  refine Finset.prod_nonneg (fun j _ => ?_)
  have h := abs_le.mp (hμ j)
  have hs : sgn (x j) = 1 ∨ sgn (x j) = -1 := by
    unfold sgn
    split_ifs <;> simp
  rcases hs with hs | hs <;> rw [hs] <;> linarith [h.1, h.2]

/-- Product laws are normalised. -/
private lemma lin_prodLaw_sum (μ : ι → ℝ) : ∑ x, prodLaw μ x = 1 := by
  have h : ∑ x, prodLaw μ x = ∏ j, ∑ s : Bool, (1 + μ j * sgn s) / 2 :=
    (Fintype.prod_sum (fun j (s : Bool) => (1 + μ j * sgn s) / 2)).symm
  rw [h]
  refine Finset.prod_eq_one (fun j _ => ?_)
  rw [Fintype.sum_bool]
  simp only [sgn, if_true, if_false, Bool.false_eq_true]
  ring

/-- A Boolean event has probability at most `1` under a product law with means in `[-1, 1]`. -/
private lemma lin_evProb_le_one (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) (A : (ι → Bool) → Bool) :
    evProb (prodLaw μ) A ≤ 1 := by
  calc evProb (prodLaw μ) A ≤ ∑ x, prodLaw μ x := by
        unfold evProb
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact lin_prodLaw_nonneg μ hμ x
    _ = 1 := lin_prodLaw_sum μ

/-- Monotonicity of the probability of a Boolean event under a product law (nonnegative weights). -/
private lemma lin_evProb_mono (μ : ι → ℝ) (hμ : ∀ j, |μ j| ≤ 1) {A B : (ι → Bool) → Bool}
    (h : ∀ x, A x = true → B x = true) : evProb (prodLaw μ) A ≤ evProb (prodLaw μ) B := by
  unfold evProb
  apply Finset.sum_le_sum
  intro x _
  by_cases hA : A x = true
  · rw [if_pos hA, if_pos (h x hA)]
  · rw [if_neg hA]
    split_ifs
    · exact lin_prodLaw_nonneg μ hμ x
    · exact le_rfl

/-- A vector with `∑ w_i² = 0` is zero. -/
private lemma lin_eq_zero_of_sum_sq {w : ι → ℝ} (h : ∑ i, w i ^ 2 = 0) (i : ι) : w i = 0 := by
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp h i (Finset.mem_univ i)
  exact (pow_eq_zero_iff two_ne_zero).mp hsum

/-- Counting form of a prior-mass bound: `|E| ≤ |Θ| B` when the uniform prior mass of `E` is at most `B ≥ 0`. -/
private lemma lin_card_le_of_mass {Θ : Type*} [Fintype Θ] (E : Finset Θ) {B : ℝ} (hB : 0 ≤ B)
    (hm : mass (uniformPrior Θ) E ≤ B) : (E.card : ℝ) ≤ Fintype.card Θ * B := by
  simp only [mass, uniformPrior, Finset.sum_const, nsmul_eq_mul] at hm
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | hpos
  · have h1 : E.card ≤ Fintype.card Θ := Finset.card_le_univ E
    have h2 : E.card = 0 := by omega
    rw [h2, h0]
    simp
  · have hpos' : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast hpos
    have hid : (Fintype.card Θ : ℝ) * ((E.card : ℝ) * (1 / (Fintype.card Θ : ℝ))) = E.card := by
      field_simp
    calc (E.card : ℝ) = (Fintype.card Θ : ℝ) * ((E.card : ℝ) * (1 / (Fintype.card Θ : ℝ))) := hid.symm
      _ ≤ Fintype.card Θ * B := mul_le_mul_of_nonneg_left hm hpos'.le

theorem linBad_card (μ : Θ → ι → ℝ) {K8 : ℝ} (hF8 : FrameBound μ 8 K8) (hK8 : 0 ≤ K8) (w : ι → ℝ)
    {η : ℝ} (hη : 0 < η) : ((linBad μ w η).card : ℝ) ≤ Fintype.card Θ * (K8 / η ^ 16) := by
  classical
  have hB : 0 ≤ K8 / η ^ 16 := div_nonneg hK8 (pow_nonneg hη.le _)
  rcases eq_or_ne (∑ i, w i ^ 2) 0 with hS | hS
  · -- `w = 0`: the exceptional set is empty
    have hw0 : ∀ i, w i = 0 := lin_eq_zero_of_sum_sq hS
    have hE : linBad μ w η = ∅ := by
      simp [linBad, hw0]
    rw [hE, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hB
  · have hSpos : 0 < ∑ i, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (w i))) (Ne.symm hS)
    have hc : 0 < Real.sqrt (∑ i, w i ^ 2) := Real.sqrt_pos.mpr hSpos
    have hv : ∑ i, (w i / Real.sqrt (∑ j, w j ^ 2)) ^ 2 = 1 := by
      have hc2 : Real.sqrt (∑ j, w j ^ 2) ^ 2 = ∑ j, w j ^ 2 := Real.sq_sqrt hSpos.le
      rw [show ∑ i, (w i / Real.sqrt (∑ j, w j ^ 2)) ^ 2 = (∑ i, w i ^ 2) / Real.sqrt (∑ j, w j ^ 2) ^ 2 by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => div_pow _ _ _), hc2]
      exact div_self hSpos.ne'
    have hset : linBad μ w η = mfBad μ (fun i => w i / Real.sqrt (∑ j, w j ^ 2)) η := by
      unfold linBad mfBad
      apply Finset.filter_congr
      intro θ _
      have hsum : ∑ i, (w i / Real.sqrt (∑ j, w j ^ 2)) * μ θ i
          = (∑ i, w i * μ θ i) / Real.sqrt (∑ j, w j ^ 2) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      show η * Real.sqrt (∑ i, w i ^ 2) < |∑ i, w i * μ θ i| ↔
        η < |∑ i, (w i / Real.sqrt (∑ j, w j ^ 2)) * μ θ i|
      rw [hsum, abs_div, abs_of_pos hc, lt_div_iff₀ hc]
    rw [hset]
    exact lin_card_le_of_mass _ hB (mf_mass μ hF8 hK8 (fun i => w i / Real.sqrt (∑ j, w j ^ 2)) hv.le hη)

theorem linRate_nonneg (w : ι → ℝ) (b t η : ℝ) : 0 ≤ linRate w b t η := by
  unfold linRate
  split_ifs <;> positivity

theorem alarmRate_nonneg (w : ι → ℝ) (b t η : ℝ) (d : Bool) : 0 ≤ alarmRate w b t η d := by
  unfold alarmRate
  split_ifs
  · exact linRate_nonneg _ _ _ _
  · exact linRate_nonneg _ _ _ _

theorem linRate_bound (μ0 : ι → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) (w : ι → ℝ) (b t : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hθ : |∑ i, w i * μ0 i| ≤ η * Real.sqrt (∑ i, w i ^ 2)) :
    evProb (prodLaw μ0) (fun x => decide (t ≤ ∑ i, w i * sgn (x i) + b)) ≤ linRate w b t η := by
  rcases eq_or_ne (∑ i, w i ^ 2) 0 with hS | hS
  · -- `w = 0`: the event is the constant `t ≤ b`
    have hw0 : ∀ i, w i = 0 := lin_eq_zero_of_sum_sq hS
    have hev : (fun x : ι → Bool => decide (t ≤ ∑ i, w i * sgn (x i) + b)) = fun _ => decide (t ≤ b) := by
      funext x
      simp [hw0]
    rw [hev]
    unfold linRate
    rw [if_pos hS]
    by_cases htb : t ≤ b
    · simp [evProb, htb, lin_prodLaw_sum]
    · simp [evProb, htb]
  · have hSpos : 0 < ∑ i, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (w i))) (Ne.symm hS)
    set c := Real.sqrt (∑ i, w i ^ 2) with hc_def
    have hc : 0 < c := Real.sqrt_pos.mpr hSpos
    have hc2 : c ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt hSpos.le
    have hv : ∑ i, (w i / c) ^ 2 = 1 := by
      rw [show ∑ i, (w i / c) ^ 2 = (∑ i, w i ^ 2) / c ^ 2 by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => div_pow _ _ _), hc2]
      exact div_self hSpos.ne'
    unfold linRate
    rw [if_neg hS]
    -- rescale the threshold and the weights by `1/c`
    have hfun : (fun x : ι → Bool => decide (t ≤ ∑ i, w i * sgn (x i) + b)) =
        fun x => decide ((t - b) / c ≤ ∑ i, (w i / c) * sgn (x i)) := by
      funext x
      apply decide_eq_decide.mpr
      have hs : ∑ i, (w i / c) * sgn (x i) = (∑ i, w i * sgn (x i)) / c := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hs, div_le_div_iff_of_pos_right hc]
      constructor <;> intro h <;> linarith
    rw [hfun]
    have ha : ∑ i, (w i / c) * μ0 i = (∑ i, w i * μ0 i) / c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have ha_abs : |∑ i, (w i / c) * μ0 i| ≤ η := by
      rw [ha, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      exact hθ
    rcases le_or_gt ((t - b) / c) η with hle | hlt
    · -- the threshold is below `η`: the rate is `1`
      rw [max_eq_left (by linarith)]
      refine (lin_evProb_le_one μ0 hμ _).trans (le_of_eq ?_)
      norm_num
    · rw [max_eq_right (by linarith)]
      have ht : ∑ i, (w i / c) * μ0 i ≤ (t - b) / c :=
        ((le_abs_self _).trans ha_abs).trans hlt.le
      have hmain := prodLaw_lin_tail μ0 (fun i => w i / c) hμ hv.le ((t - b) / c) ht
      refine hmain.trans (Real.exp_le_exp.mpr ?_)
      have ha' : ∑ i, (w i / c) * μ0 i ≤ η := (le_abs_self _).trans ha_abs
      have h1 : 0 ≤ (t - b) / c - η := by linarith
      have h2 : (t - b) / c - η ≤ (t - b) / c - ∑ i, (w i / c) * μ0 i := by linarith
      have h3 := pow_le_pow_left₀ h1 h2 2
      linarith

theorem alarmRate_bound (μ0 : ι → ℝ) (hμ : ∀ i, |μ0 i| ≤ 1) (w : ι → ℝ) (b t : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hθ : |∑ i, w i * μ0 i| ≤ η * Real.sqrt (∑ i, w i ^ 2)) (d : Bool) :
    evProb (prodLaw μ0) (fun x => decide (t ≤ ∑ i, w i * sgn (x i) + b) != d) ≤ alarmRate w b t η d := by
  cases d
  · -- the non-designated outcome is the event `t ≤ p`
    unfold alarmRate
    rw [if_neg Bool.false_ne_true]
    have hfun : (fun x : ι → Bool => decide (t ≤ ∑ i, w i * sgn (x i) + b) != false) =
        fun x => decide (t ≤ ∑ i, w i * sgn (x i) + b) := by
      funext x
      simp
    rw [hfun]
    exact linRate_bound μ0 hμ w b t hη hθ
  · -- the non-designated outcome is `p < t`, contained in `-t ≤ ⟨-w, sgn x⟩ + (-b)`
    unfold alarmRate
    rw [if_pos rfl]
    have hθ' : |∑ i, -w i * μ0 i| ≤ η * Real.sqrt (∑ i, (-w i) ^ 2) := by
      have e1 : ∑ i, -w i * μ0 i = -∑ i, w i * μ0 i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have e2 : ∑ i, (-w i) ^ 2 = ∑ i, w i ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)
      rw [e1, e2, abs_neg]
      exact hθ
    have hmono : evProb (prodLaw μ0) (fun x => decide (t ≤ ∑ i, w i * sgn (x i) + b) != true) ≤
        evProb (prodLaw μ0) (fun x => decide (-t ≤ ∑ i, -w i * sgn (x i) + -b)) := by
      apply lin_evProb_mono μ0 hμ
      intro x hx
      by_cases h : t ≤ ∑ i, w i * sgn (x i) + b
      · simp [h] at hx
      · simp only [decide_eq_true_eq]
        have hsum : ∑ i, -w i * sgn (x i) = -∑ i, w i * sgn (x i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum]
        linarith [not_le.mp h]
    exact hmono.trans (linRate_bound μ0 hμ (fun i => -w i) (-b) (-t) hη hθ')

end GwExponent.Algebra
