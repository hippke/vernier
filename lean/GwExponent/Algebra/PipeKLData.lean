-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.PipeTV
import GwExponent.Streaming.Pinsker

/-!
# KL data processing onto an event, and `η ≤ √(κ/2)` (package `PipeKLData`)

Source: COMPOSE.md Def. 1.1 ("Pinsker: η ≤ √(κ/2)"; "kl(α‖π) ≤ κ (convexity)") and Cor. 2.2 (b) ("Lemma 1.2b applied
to H"), which needs the data-processing inequality for the indicator of an event.

Statements.
* `klFin_ge_klBin`: for probability vectors with `p a = 0 → q a = 0` and any `S`,
  `klBin (q(S)) (p(S)) ≤ klFin q p`.
* `tvFin_le_sqrt_kl`: `tvFin q p ≤ √(klFin q p / 2)` (same hypotheses).
* `decoupKL_eq_avg`: `κ(F) = ∑_θ ρ_θ KL(P₀^F ‖ P_θ^F)` for `ρ ≥ 0`.
* `decoup_le_sqrt_kl`: `η(F) ≤ √(κ(F)/2)` when the joint laws are probability vectors with
  `jointPlanted = 0 → jointNull = 0`.

Proof plan.
* `klFin_ge_klBin`: copy `term_ge` and `logsum_ge` (private, `GwExponent/Streaming/Pinsker.lean` lines 20-61);
  split `klFin q p = ∑_S + ∑_{Sᶜ}` (`Finset.sum_add_sum_compl`). Cases: `p(S) = 0` (then `q(S) = 0`, `klBin 0 0 = 0`,
  and `∑_{Sᶜ}` is the whole KL `≥ 0` by `logsum_ge` on `univ`); `p(S) = 1` (then `p(Sᶜ) = 0`, `q(Sᶜ) = 0`, `q(S) = 1`,
  `klBin 1 1 = 0`); otherwise `logsum_ge` on `S` and on `Sᶜ` (masses `1 - q(S)`, `1 - p(S)`), and unfold `klBin`.
  Note `logsum_ge` there is stated with the roles `(p, q)` = (first, second) argument of `klFin`.
* `tvFin_le_sqrt_kl`: `tvFin_le_of_forall` with `c = √(klFin q p / 2)`; for each `S`,
  `pinsker_fin q p … S` gives `(q(S) - p(S))² ≤ klFin q p / 2`, then `Real.le_sqrt` / `Real.abs_le_sqrt`;
  `Finset.sum_sub_distrib`.
* `decoupKL_eq_avg`: `Fintype.sum_prod_type`; for `ρ θ > 0` the factor cancels inside the log
  (`mul_div_mul_left`), for `ρ θ = 0` both sides vanish; `Finset.mul_sum`.
* `decoup_le_sqrt_kl`: `tvFin_symm` and `tvFin_le_sqrt_kl` on `Θ × O`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Tangent-line bound for one term (copy of the private `term_ge` of `Streaming/Pinsker.lean`):
`p log r + p - r q ≤ p log (p/q)` for `r > 0`. -/
private lemma kl_term_ge (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0)
    (hr : 0 < r) : p * Real.log r + p - r * q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    have : 0 ≤ r * q := by positivity
    simp only [zero_mul, zero_add]
    linarith
  · have hq' : 0 < q := by
      rcases hq.eq_or_lt with h0 | h0
      · exact absurd (hpq h0.symm) h.ne'
      · exact h0
    have hy : 0 < r * q / p := by positivity
    have hlog : Real.log (p / q) = Real.log r - Real.log (r * q / p) := by
      rw [← Real.log_div hr.ne' hy.ne']
      congr 1
      field_simp
    have hy1 : Real.log (r * q / p) ≤ r * q / p - 1 := Real.log_le_sub_one_of_pos hy
    have hpy : p * (r * q / p) = r * q := by field_simp
    rw [hlog]
    nlinarith [mul_le_mul_of_nonneg_left hy1 h.le]

/-- Log-sum inequality on a finite set `S` of positive `q`-mass (copy of the private `logsum_ge`
of `Streaming/Pinsker.lean`). -/
private lemma kl_logsum_ge {α : Type*} [Fintype α] (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hpq : ∀ a, q a = 0 → p a = 0) (S : Finset α)
    (hQ : 0 < ∑ a ∈ S, q a) :
    (∑ a ∈ S, p a) * Real.log ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) ≤
      ∑ a ∈ S, p a * Real.log (p a / q a) := by
  have hP0 : 0 ≤ ∑ a ∈ S, p a := Finset.sum_nonneg fun a _ => hp a
  rcases hP0.eq_or_lt with hP | hP
  · have hz : ∀ a ∈ S, p a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 hP.symm
    rw [← hP, zero_mul]
    exact Finset.sum_nonneg fun a ha => by rw [hz a ha, zero_mul]
  · have hr : 0 < (∑ a ∈ S, p a) / (∑ a ∈ S, q a) := div_pos hP hQ
    have key := Finset.sum_le_sum fun a (_ : a ∈ S) =>
      kl_term_ge (p a) (q a) ((∑ a ∈ S, p a) / (∑ a ∈ S, q a)) (hp a) (hq a) (hpq a) hr
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at key
    have hrQ : (∑ a ∈ S, p a) / (∑ a ∈ S, q a) * (∑ a ∈ S, q a) = ∑ a ∈ S, p a :=
      div_mul_cancel₀ _ hQ.ne'
    linarith

/-- Data processing onto the indicator of an event: `kl(q(S) ‖ p(S)) ≤ KL(q ‖ p)`.
Proof: split `klFin` over `S` and `Sᶜ` and apply the log-sum inequality to both parts;
the degenerate cases `p(S) ∈ {0, 1}` are handled directly, since `klBin 0 0 = klBin 1 1 = 0`. -/
theorem klFin_ge_klBin {α : Type*} [Fintype α] (q p : α → ℝ) (hq : IsProb q) (hp : IsProb p)
    (habs : ∀ a, p a = 0 → q a = 0) (S : Finset α) :
    klBin (∑ a ∈ S, q a) (∑ a ∈ S, p a) ≤ klFin q p := by
  classical
  have hK0 : 0 ≤ klFin q p := by
    have h := kl_logsum_ge q p hq.1 hp.1 habs Finset.univ (by rw [hp.2]; norm_num)
    rw [hq.2, hp.2] at h
    unfold klFin
    simpa using h
  have hK : klFin q p = ∑ a ∈ S, q a * Real.log (q a / p a) +
      ∑ a ∈ Sᶜ, q a * Real.log (q a / p a) := by
    unfold klFin
    rw [Finset.sum_add_sum_compl]
  have hPc : ∑ a ∈ Sᶜ, p a = 1 - ∑ a ∈ S, p a := by
    have := Finset.sum_add_sum_compl S p
    linarith [hp.2]
  have hQc : ∑ a ∈ Sᶜ, q a = 1 - ∑ a ∈ S, q a := by
    have := Finset.sum_add_sum_compl S q
    linarith [hq.2]
  have hP0 : 0 ≤ ∑ a ∈ S, p a := Finset.sum_nonneg fun a _ => hp.1 a
  rcases hP0.eq_or_lt with hb | hb
  · -- `p(S) = 0` forces `q(S) = 0`, and `klBin 0 0 = 0`
    have hz : ∀ a ∈ S, p a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp.1 a).1 hb.symm
    have ha : ∑ a ∈ S, q a = 0 :=
      Finset.sum_eq_zero fun a ha => habs a (hz a ha)
    rw [← hb, ha]
    have h00 : klBin 0 0 = 0 := by simp [klBin]
    linarith
  · rcases (show ∑ a ∈ S, p a ≤ 1 by
      have := Finset.sum_add_sum_compl S p
      linarith [hp.2, Finset.sum_nonneg fun a (_ : a ∈ Sᶜ) => hp.1 a]).eq_or_lt with hb1 | hb1
    · -- `p(S) = 1` forces `q(Sᶜ) = 0`, so `q(S) = 1`, and `klBin 1 1 = 0`
      have hzc : ∑ a ∈ Sᶜ, p a = 0 := by linarith [hPc]
      have hz : ∀ a ∈ Sᶜ, p a = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp.1 a).1 hzc
      have hqc : ∑ a ∈ Sᶜ, q a = 0 :=
        Finset.sum_eq_zero fun a ha => habs a (hz a ha)
      have hqS : ∑ a ∈ S, q a = 1 := by linarith [hQc]
      rw [hqS, hb1]
      have h11 : klBin 1 1 = 0 := by simp [klBin]
      linarith
    · -- generic case: log-sum inequality on `S` and on `Sᶜ`
      have h1 := kl_logsum_ge q p hq.1 hp.1 habs S hb
      have h2 := kl_logsum_ge q p hq.1 hp.1 habs Sᶜ (by rw [hPc]; linarith)
      rw [hPc, hQc] at h2
      unfold klBin
      linarith

/-- Total variation is at most `√(KL/2)`: `tvFin_le_of_forall` with Pinsker on each event `S`. -/
theorem tvFin_le_sqrt_kl {α : Type*} [Fintype α] (q p : α → ℝ) (hq : IsProb q) (hp : IsProb p)
    (habs : ∀ a, p a = 0 → q a = 0) :
    tvFin q p ≤ Real.sqrt (klFin q p / 2) := by
  refine tvFin_le_of_forall q p (by rw [hq.2, hp.2]) ?_
  intro S
  have h := pinsker_fin q p hq.1 hp.1 habs hq.2 hp.2 S
  rw [Finset.sum_sub_distrib]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)

variable {Θ Ω O : Type*} [Fintype Θ] [Fintype Ω] [Fintype O] [DecidableEq O]

theorem decoupKL_eq_avg (ρ : Θ → ℝ) (hρ : ∀ θ, 0 ≤ ρ θ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O) :
    decoupKL ρ P P0 F = ∑ θ, ρ θ * klFin (pushLaw P0 F) (pushLaw (P θ) F) := by
  simp only [decoupKL, klFin, jointNull, jointPlanted]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hθ : ρ θ = 0
  · simp [hθ]
  · rw [mul_div_mul_left _ _ hθ, mul_assoc]

theorem decoup_le_sqrt_kl (ρ : Θ → ℝ) (P : Θ → Ω → ℝ) (P0 : Ω → ℝ) (F : Ω → O)
    (hJ1 : IsProb (jointPlanted ρ P F)) (hJ0 : IsProb (jointNull ρ P0 F))
    (habs : ∀ a, jointPlanted ρ P F a = 0 → jointNull ρ P0 F a = 0) :
    decoupDist ρ P P0 F ≤ Real.sqrt (decoupKL ρ P P0 F / 2) := by
  unfold decoupDist decoupKL
  rw [tvFin_symm]
  exact tvFin_le_sqrt_kl _ _ hJ0 hJ1 habs

end GwExponent.Algebra
