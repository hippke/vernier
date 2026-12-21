-- SPDX-License-Identifier: GPL-3.0-or-later
import Mathlib

/-!
# The hitting lemma for adaptive search (finite model)

Target B of the adaptive hitting bound. 
-/

open Finset

set_option linter.unusedSectionVars false

namespace Hitting

/-- A real function on a finite type that is a probability mass function. -/
def IsPMF {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- A deterministic adaptive prober: from the free information and the list of (cell, label) pairs seen so far,
it chooses the next cell to probe. -/
structure Prober (N : ℕ) (Φ Y : Type*) where
  next : Φ → List (Fin N × Y) → Fin N

variable {N : ℕ} {Φ Y : Type*}

/-- The transcript after `k` probes, when the free information is `f` and the label configuration is `y`. -/
def history (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) : ℕ → List (Fin N × Y)
  | 0 => []
  | k + 1 => history P f y k ++ [(P.next f (history P f y k), y (P.next f (history P f y k)))]

/-- The cell probed at step `k` (counting from 0). -/
def cellAt (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (k : ℕ) : Fin N := P.next f (history P f y k)

/-- The set of cells probed in the first `C` steps. -/
def probed (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (C : ℕ) : Finset (Fin N) :=
  (range C).image (cellAt P f y)

/-- Law of the label configuration under H1 given `U = u`: independent labels, `Q1` at `u`, `Q0` elsewhere. -/
def labelLaw (Q0 Q1 : Y → ℝ) (u : Fin N) (y : Fin N → Y) : ℝ := ∏ v, (if v = u then Q1 else Q0) (y v)

/-- Law of the label configuration under H0: all labels independent with law `Q0`. -/
def nullLaw (Q0 : Y → ℝ) (y : Fin N → Y) : ℝ := ∏ v, Q0 (y v)

/-- Likelihood ratio of the free information. -/
noncomputable def LR (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (u : Fin N) (f : Φ) : ℝ := R u f / R0 f

/-- Sum of the `C` largest entries (for nonnegative `a`): maximum over subsets of size at most `C`. -/
noncomputable def topSum (C : ℕ) (a : Fin N → ℝ) : ℝ :=
  ((univ : Finset (Fin N)).powerset.filter (fun s => s.card ≤ C)).sup' ⟨∅, by simp⟩
    (fun s => ∑ u ∈ s, a u)

/-- Total variation distance of two functions on a finite type (finite formula). -/
noncomputable def tvDist [Fintype Φ] (p q : Φ → ℝ) : ℝ := (1 / 2) * ∑ f, |p f - q f|

/-- Law of the free information under H1 (mixture over the uniform planted cell). -/
noncomputable def mixF (R : Fin N → Φ → ℝ) (f : Φ) : ℝ := (N : ℝ)⁻¹ * ∑ u, R u f

variable [Fintype Φ] [Fintype Y]

/-- P1(hit): probability under H1 that the planted cell is among the first `C` probed cells. -/
noncomputable def hitProb (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (Q0 Q1 : Y → ℝ) (C : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * ∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0)

/-- P1(LR_U(F) ≥ l). -/
noncomputable def tailProb (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (l : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0)

/-- E1[ψ(F, transcript)]. -/
noncomputable def E1test (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (Q0 Q1 : Y → ℝ) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C)

/-- E0[ψ(F, transcript)]. -/
noncomputable def E0test (P : Prober N Φ Y) (R0 : Φ → ℝ) (Q0 : Y → ℝ) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  ∑ f, R0 f * ∑ y, nullLaw Q0 y * ψ f (history P f y C)

/-! ## The run does not depend on the label of an unprobed cell -/

omit [Fintype Φ] in
lemma history_update_of_not_mem (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (u : Fin N) (z : Y) (C : ℕ)
    (h : u ∉ probed P f y C) : ∀ k ≤ C, history P f (Function.update y u z) k = history P f y k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    have hc : P.next f (history P f y k) ≠ u := by
      intro hcu
      apply h
      simp only [probed, mem_image, mem_range]
      exact ⟨k, by omega, hcu⟩
    simp only [history, ih', Function.update_of_ne hc]

omit [Fintype Φ] in
lemma probed_update_of_not_mem (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (u : Fin N) (z : Y) (C : ℕ)
    (h : u ∉ probed P f y C) : probed P f (Function.update y u z) C = probed P f y C := by
  unfold probed
  apply image_congr
  intro k hk
  simp only [coe_range, Set.mem_Iio] at hk
  simp only [cellAt, history_update_of_not_mem P f y u z C h k (by omega)]

omit [Fintype Φ] in
lemma mem_probed_update_iff (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (u : Fin N) (z : Y) (C : ℕ) :
    u ∈ probed P f (Function.update y u z) C ↔ u ∈ probed P f y C := by
  constructor
  · intro h
    by_contra h'
    rw [probed_update_of_not_mem P f y u z C h'] at h
    exact h' h
  · intro h
    by_contra h'
    have := probed_update_of_not_mem P f (Function.update y u z) u (y u) C h'
    rw [Function.update_idem, Function.update_eq_self] at this
    rw [← this] at h'
    exact h' h

omit [Fintype Φ] in
lemma history_update_of_not_mem' (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (u : Fin N) (z : Y) (C : ℕ)
    (h : u ∉ probed P f y C) : history P f (Function.update y u z) C = history P f y C :=
  history_update_of_not_mem P f y u z C h C le_rfl

/-! ## Change of measure for functions blind to the label of cell `u` -/

variable [DecidableEq Y]

lemma sum_swap_coord (u : Fin N) (p q : Y → ℝ) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (T : (Fin N → Y) → ℝ) (hT : ∀ y z, T (Function.update y u z) = T y) :
    ∑ y, p (y u) * T y = ∑ y, q (y u) * T y := by
  let e : (Fin N → Y) × Y → (Fin N → Y) × Y := fun x => (Function.update x.1 u x.2, x.1 u)
  have he : Function.Involutive e := by
    intro x
    simp [e, Function.update_idem, Function.update_eq_self]
  let F : (Fin N → Y) × Y → ℝ := fun x => q (x.1 u) * p x.2 * T x.1
  have hsum := Equiv.sum_comp (Function.Involutive.toPerm e he) F
  have lhs : ∑ x, F (e x) = ∑ y, p (y u) * T y := by
    rw [Fintype.sum_prod_type]
    simp only [F, e, Function.Involutive.coe_toPerm, Function.update_self, hT]
    calc ∑ y, ∑ z, q z * p (y u) * T y = ∑ y, (∑ z, q z) * (p (y u) * T y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun z _ => ?_; ring
      _ = _ := by simp [hq]
  have rhs : ∑ x, F x = ∑ y, q (y u) * T y := by
    rw [Fintype.sum_prod_type]
    simp only [F]
    calc ∑ y, ∑ z, q (y u) * p z * T y = ∑ y, (∑ z, p z) * (q (y u) * T y) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun z _ => ?_; ring
      _ = _ := by simp [hp]
  simp only [Function.Involutive.coe_toPerm] at hsum
  rw [← lhs, ← rhs, hsum]

lemma labelLaw_eq (Q0 Q1 : Y → ℝ) (u : Fin N) (y : Fin N → Y) :
    labelLaw Q0 Q1 u y = Q1 (y u) * ∏ v ∈ univ.erase u, Q0 (y v) := by
  unfold labelLaw
  rw [← mul_prod_erase univ _ (mem_univ u)]
  simp only [if_true]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  simp [ne_of_mem_erase hv]

lemma nullLaw_eq (Q0 : Y → ℝ) (u : Fin N) (y : Fin N → Y) :
    nullLaw Q0 y = Q0 (y u) * ∏ v ∈ univ.erase u, Q0 (y v) := by
  unfold nullLaw
  rw [← mul_prod_erase univ _ (mem_univ u)]

lemma rest_update (Q0 : Y → ℝ) (u : Fin N) (y : Fin N → Y) (z : Y) :
    ∏ v ∈ univ.erase u, Q0 (Function.update y u z v) = ∏ v ∈ univ.erase u, Q0 (y v) := by
  refine prod_congr rfl fun v hv => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hv)]

/-- Change of measure: a function of the labels that ignores the label of cell `u` has the same expectation
under H1 given `U = u` as under H0. -/
lemma sum_labelLaw_eq (Q0 Q1 : Y → ℝ) (hQ0 : ∑ a, Q0 a = 1) (hQ1 : ∑ a, Q1 a = 1) (u : Fin N)
    (H : (Fin N → Y) → ℝ) (hH : ∀ y z, H (Function.update y u z) = H y) :
    ∑ y, labelLaw Q0 Q1 u y * H y = ∑ y, nullLaw Q0 y * H y := by
  have := sum_swap_coord u Q1 Q0 hQ1 hQ0 (fun y => (∏ v ∈ univ.erase u, Q0 (y v)) * H y)
    (fun y z => by simp only [rest_update, hH])
  simp only [labelLaw_eq, nullLaw_eq Q0 u, mul_assoc] at this ⊢
  exact this

lemma nullLaw_nonneg (Q0 : Y → ℝ) (hQ0 : ∀ a, 0 ≤ Q0 a) (y : Fin N → Y) : 0 ≤ nullLaw Q0 y :=
  prod_nonneg fun v _ => hQ0 _

lemma labelLaw_nonneg (Q0 Q1 : Y → ℝ) (hQ0 : ∀ a, 0 ≤ Q0 a) (hQ1 : ∀ a, 0 ≤ Q1 a) (u : Fin N)
    (y : Fin N → Y) : 0 ≤ labelLaw Q0 Q1 u y :=
  prod_nonneg fun v _ => by split_ifs <;> simp [hQ0, hQ1]

lemma sum_nullLaw (Q0 : Y → ℝ) (hQ0 : ∑ a, Q0 a = 1) : ∑ y : Fin N → Y, nullLaw Q0 y = 1 := by
  unfold nullLaw
  rw [← Fintype.prod_sum (fun (_ : Fin N) a => Q0 a)]
  simp [hQ0]

/-! ## The hit probability given (u, f) equals a null-label probability -/

/-- `g P Q0 C u f` = probability under H0 labels that cell `u` is probed within `C` steps given `F = f`. -/
noncomputable def gHit (P : Prober N Φ Y) (Q0 : Y → ℝ) (C : ℕ) (u : Fin N) (f : Φ) : ℝ :=
  ∑ y, nullLaw Q0 y * (if u ∈ probed P f y C then 1 else 0)

lemma hit_given_eq (P : Prober N Φ Y) (Q0 Q1 : Y → ℝ) (hQ0 : ∑ a, Q0 a = 1) (hQ1 : ∑ a, Q1 a = 1)
    (C : ℕ) (u : Fin N) (f : Φ) :
    ∑ y, labelLaw Q0 Q1 u y * (if u ∈ probed P f y C then 1 else 0) = gHit P Q0 C u f :=
  sum_labelLaw_eq Q0 Q1 hQ0 hQ1 u _ fun y z => by simp only [mem_probed_update_iff]

lemma hitProb_eq (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (Q0 Q1 : Y → ℝ) (hQ0 : ∑ a, Q0 a = 1)
    (hQ1 : ∑ a, Q1 a = 1) (C : ℕ) :
    hitProb P R Q0 Q1 C = (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * gHit P Q0 C u f := by
  unfold hitProb
  simp only [hit_given_eq P Q0 Q1 hQ0 hQ1]

lemma gHit_nonneg (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : ∀ a, 0 ≤ Q0 a) (C : ℕ) (u : Fin N) (f : Φ) :
    0 ≤ gHit P Q0 C u f :=
  sum_nonneg fun y _ => mul_nonneg (nullLaw_nonneg Q0 hQ0 y) (by split_ifs <;> norm_num)

lemma gHit_le_one (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : IsPMF Q0) (C : ℕ) (u : Fin N) (f : Φ) :
    gHit P Q0 C u f ≤ 1 := by
  calc gHit P Q0 C u f ≤ ∑ y : Fin N → Y, nullLaw Q0 y := by
        refine sum_le_sum fun y _ => ?_
        have := nullLaw_nonneg Q0 hQ0.1 y
        split_ifs <;> simp [this]
    _ = 1 := sum_nullLaw Q0 hQ0.2

lemma sum_gHit (P : Prober N Φ Y) (Q0 : Y → ℝ) (C : ℕ) (f : Φ) :
    ∑ u, gHit P Q0 C u f = ∑ y, nullLaw Q0 y * ((probed P f y C).card : ℝ) := by
  unfold gHit
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  congr 1
  simp

omit [Fintype Φ] in
lemma card_probed_le (P : Prober N Φ Y) (f : Φ) (y : Fin N → Y) (C : ℕ) : (probed P f y C).card ≤ C :=
  card_image_le.trans (by simp)

lemma sum_gHit_le (P : Prober N Φ Y) (Q0 : Y → ℝ) (hQ0 : IsPMF Q0) (C : ℕ) (f : Φ) :
    ∑ u, gHit P Q0 C u f ≤ C := by
  rw [sum_gHit]
  calc ∑ y, nullLaw Q0 y * ((probed P f y C).card : ℝ) ≤ ∑ y : Fin N → Y, nullLaw Q0 y * C :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card_probed_le P f y C)
          (nullLaw_nonneg Q0 hQ0.1 y)
    _ = C := by rw [← sum_mul, sum_nullLaw Q0 hQ0.2, one_mul]

/-! ## B1: uninformative free information -/

/-- **B1** (inequality). If the free information is uninformative (`R u = R0` for all `u`; constant `F` is a
special case), any adaptive prober hits the planted cell within `C` probes with probability at most `C / N`. -/
theorem hitProb_le_of_uninformative (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hR0 : IsPMF R0) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (hR : ∀ u, R u = R0) (C : ℕ) :
    hitProb P R Q0 Q1 C ≤ C / N := by
  rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2, sum_comm]
  simp only [hR, ← mul_sum]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ f, R0 f * ∑ u, gHit P Q0 C u f ≤ ∑ f, R0 f * C :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (sum_gHit_le P Q0 hQ0 C f) (hR0.1 f)
    _ = C := by rw [← sum_mul, hR0.2, one_mul]

/-- **B1** (equality). If moreover the prober never repeats a cell within the first `C` probes, the hit
probability is exactly `C / N`. -/
theorem hitProb_eq_of_uninformative (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hR0 : IsPMF R0) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (hR : ∀ u, R u = R0) (C : ℕ)
    (hdistinct : ∀ f y, (probed P f y C).card = C) :
    hitProb P R Q0 Q1 C = C / N := by
  rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2, sum_comm]
  simp only [hR, ← mul_sum, sum_gHit, hdistinct]
  rw [div_eq_inv_mul]
  congr 1
  simp only [← sum_mul, sum_nullLaw Q0 hQ0.2, one_mul, hR0.2]

/-! ## B2: top-C sum of likelihood ratios -/

lemma le_topSum (C : ℕ) (a : Fin N → ℝ) (s : Finset (Fin N)) (hs : s.card ≤ C) :
    ∑ u ∈ s, a u ≤ topSum C a :=
  le_sup' (fun s => ∑ u ∈ s, a u) (by simp [hs])

/-- Sanity check of the definition of `topSum`: for `C ≤ N` there is a set of exactly `C` cells whose entries
dominate every entry outside it and whose sum is `topSum C a` (so `topSum` is the sum of the `C` largest entries). -/
lemma exists_topSet (C : ℕ) (hC : C ≤ N) (a : Fin N → ℝ) :
    ∃ s : Finset (Fin N), s.card = C ∧ (∀ u ∈ s, ∀ v ∉ s, a v ≤ a u) ∧
      ∀ t : Finset (Fin N), t.card = C → ∑ u ∈ t, a u ≤ ∑ u ∈ s, a u := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image (powersetCard C (univ : Finset (Fin N)))
    (fun s => ∑ u ∈ s, a u) (powersetCard_nonempty.mpr (by simpa using hC))
  rw [mem_powersetCard] at hs
  refine ⟨s, hs.2, ?_, fun t ht => hmax t (mem_powersetCard.mpr ⟨subset_univ _, ht⟩)⟩
  intro u hu v hv
  have hcard : (insert v (s.erase u)).card = C := by
    rw [card_insert_of_notMem (by simp [hv]), card_erase_of_mem hu]
    have : 0 < s.card := card_pos.mpr ⟨u, hu⟩
    omega
  have h1 := hmax (insert v (s.erase u)) (mem_powersetCard.mpr ⟨subset_univ _, hcard⟩)
  rw [sum_insert (by simp [hv])] at h1
  have h2 := sum_erase_add s a hu
  linarith

/-- Fractional knapsack: a fractional selection of total mass at most `C` collects at most `topSum C a`. -/
lemma sum_mul_le_topSum (C : ℕ) (a g : Fin N → ℝ) (ha : ∀ u, 0 ≤ a u) (hg0 : ∀ u, 0 ≤ g u)
    (hg1 : ∀ u, g u ≤ 1) (hgC : ∑ u, g u ≤ C) : ∑ u, a u * g u ≤ topSum C a := by
  by_cases hCN : N ≤ C
  · calc ∑ u, a u * g u ≤ ∑ u, a u :=
          sum_le_sum fun u _ => by nlinarith [ha u, hg1 u]
      _ ≤ topSum C a := le_topSum C a univ (by simpa using hCN)
  rw [not_le] at hCN
  obtain ⟨s, hs, hdom, -⟩ := exists_topSet C hCN.le a
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · -- `C = 0`: all `g u = 0`.
    have hg : ∀ u, g u = 0 := by
      intro u
      have : ∑ u, g u = 0 := le_antisymm (by simpa [hC0] using hgC) (sum_nonneg fun u _ => hg0 u)
      exact (sum_eq_zero_iff_of_nonneg fun u _ => hg0 u).1 this u (mem_univ u)
    calc ∑ u, a u * g u = 0 := by simp [hg]
      _ = ∑ u ∈ (∅ : Finset (Fin N)), a u := by simp
      _ ≤ topSum C a := le_topSum C a ∅ (by simp)
  have hne : s.Nonempty := card_pos.mp (by omega)
  set m := s.inf' hne a with hm
  have hm0 : 0 ≤ m := le_inf' hne a fun u _ => ha u
  have hmle : ∀ u ∈ s, m ≤ a u := fun u hu => inf'_le a hu
  have hlem : ∀ v ∉ s, a v ≤ m := fun v hv => le_inf' hne a fun u hu => hdom u hu v hv
  have h1 : ∑ u ∈ sᶜ, a u * g u ≤ m * ∑ u ∈ sᶜ, g u := by
    rw [mul_sum]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hlem v (mem_compl.1 hv)) (hg0 v)
  have h2 : m * ∑ u ∈ s, (1 - g u) ≤ ∑ u ∈ s, a u * (1 - g u) := by
    rw [mul_sum]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hmle u hu) (by linarith [hg1 u])
  have h3 : ∑ u ∈ s, (1 - g u) = C - ∑ u ∈ s, g u := by
    rw [sum_sub_distrib]; simp [hs]
  have h4 : ∑ u ∈ s, a u * (1 - g u) = ∑ u ∈ s, a u - ∑ u ∈ s, a u * g u := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
  have h5 := sum_add_sum_compl s (fun u => a u * g u)
  have h6 := sum_add_sum_compl s g
  have h7 : m * (∑ u, g u - C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0 (by linarith)
  rw [h3, h4] at h2
  have h8 : ∑ u, a u * g u ≤ ∑ u ∈ s, a u := by nlinarith
  exact h8.trans (le_topSum C a s hs.le)

lemma topSum_nonneg (C : ℕ) (a : Fin N → ℝ) : 0 ≤ topSum C a := by
  have := le_topSum C a ∅ (by simp)
  simpa using this

omit [Fintype Φ] in
lemma R_eq_R0_mul_LR (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hac : ∀ u f, R0 f = 0 → R u f = 0) (u : Fin N)
    (f : Φ) : R u f = R0 f * LR R R0 u f := by
  unfold LR
  by_cases h : R0 f = 0
  · simp [h, hac u f h]
  · field_simp

/-- **B2**. P1(hit) ≤ E_{R0}[sum of the C largest LR_u(F)] / N. -/
theorem hitProb_le_topSum (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0) (hac : ∀ u f, R0 f = 0 → R u f = 0)
    (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) :
    hitProb P R Q0 Q1 C ≤ (∑ f, R0 f * topSum C (fun u => LR R R0 u f)) / N := by
  rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2, sum_comm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun f _ => ?_
  have hLR : ∀ u, 0 ≤ LR R R0 u f := fun u => div_nonneg ((hR u).1 f) (hR0.1 f)
  calc ∑ u, R u f * gHit P Q0 C u f = R0 f * ∑ u, LR R R0 u f * gHit P Q0 C u f := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [R_eq_R0_mul_LR R R0 hac u f]; ring
    _ ≤ R0 f * topSum C (fun u => LR R R0 u f) :=
        mul_le_mul_of_nonneg_left
          (sum_mul_le_topSum C _ _ hLR (gHit_nonneg P Q0 hQ0.1 C · f) (gHit_le_one P Q0 hQ0 C · f)
            (sum_gHit_le P Q0 hQ0 C f)) (hR0.1 f)

/-! ## B3: threshold form -/

/-- **B3**. For every `l ≥ 0`: P1(hit) ≤ P1(LR_U(F) ≥ l) + C l / N. -/
theorem hitProb_le_tail (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0) (hac : ∀ u f, R0 f = 0 → R u f = 0)
    (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    hitProb P R Q0 Q1 C ≤ tailProb R R0 l + C * l / N := by
  rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2]
  unfold tailProb
  have key : ∀ u f, R u f * gHit P Q0 C u f ≤
      R u f * (if l ≤ LR R R0 u f then 1 else 0) + l * R0 f * gHit P Q0 C u f := by
    intro u f
    have hg0 := gHit_nonneg P Q0 hQ0.1 C u f
    have hg1 := gHit_le_one P Q0 hQ0 C u f
    have hRu := (hR u).1 f
    have hR0f := hR0.1 f
    split_ifs with hlr
    · nlinarith [mul_nonneg (mul_nonneg hl hR0f) hg0]
    · rw [not_le] at hlr
      rw [R_eq_R0_mul_LR R R0 hac u f]
      nlinarith [mul_le_mul_of_nonneg_left hlr.le (mul_nonneg hR0f hg0)]
  have hsum : ∑ u, ∑ f, R u f * gHit P Q0 C u f ≤
      ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) + C * l := by
    calc ∑ u, ∑ f, R u f * gHit P Q0 C u f ≤ ∑ u, ∑ f, (R u f * (if l ≤ LR R R0 u f then 1 else 0)
          + l * R0 f * gHit P Q0 C u f) := sum_le_sum fun u _ => sum_le_sum fun f _ => key u f
      _ = ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) +
          ∑ f, l * R0 f * ∑ u, gHit P Q0 C u f := by
          simp only [sum_add_distrib, mul_sum]
          rw [sum_comm (f := fun u f => l * R0 f * gHit P Q0 C u f)]
      _ ≤ ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) + ∑ f, l * R0 f * C := by
          gcongr with f
          · exact mul_nonneg hl (hR0.1 f)
          · exact sum_gHit_le P Q0 hQ0 C f
      _ = _ := by
          rw [← sum_mul, ← mul_sum, hR0.2]; ring
  have hCl : (C : ℝ) * l / N = (N : ℝ)⁻¹ * (C * l) := by rw [div_eq_inv_mul]
  rw [hCl, ← mul_add]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

/-! ## B4: tests -/

lemma sum_sub_mul_le_tv (p q φ : Φ → ℝ) (hp : ∑ f, p f = 1) (hq : ∑ f, q f = 1)
    (hφ0 : ∀ f, 0 ≤ φ f) (hφ1 : ∀ f, φ f ≤ 1) : ∑ f, (p f - q f) * φ f ≤ tvDist p q := by
  have h0 : ∑ f, (p f - q f) * (1 / 2) = 0 := by
    rw [← sum_mul, sum_sub_distrib, hp, hq]; ring
  have : ∑ f, (p f - q f) * φ f = ∑ f, (p f - q f) * (φ f - 1 / 2) := by
    rw [show ∑ f, (p f - q f) * (φ f - 1 / 2) = ∑ f, (p f - q f) * φ f - ∑ f, (p f - q f) * (1 / 2) by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun f _ => by ring, h0, sub_zero]
  rw [this, tvDist, mul_sum]
  refine sum_le_sum fun f _ => ?_
  have h1 : |φ f - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hφ0 f], by linarith [hφ1 f]⟩
  calc (p f - q f) * (φ f - 1 / 2) ≤ |(p f - q f) * (φ f - 1 / 2)| := le_abs_self _
    _ = |p f - q f| * |φ f - 1 / 2| := abs_mul _ _
    _ ≤ |p f - q f| * (1 / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 1 / 2 * |p f - q f| := by ring

/-- **B4**. Any test `ψ ∈ [0,1]` of the free information and the transcript of `C` probes satisfies
E1[ψ] − E0[ψ] ≤ TV(law of F under H1, R0) + P1(hit). -/
theorem test_advantage_le (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (Q0 Q1 : Y → ℝ)
    (hN : 0 < N) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) :
    E1test P R Q0 Q1 C ψ - E0test P R0 Q0 C ψ ≤ tvDist (mixF R) R0 + hitProb P R Q0 Q1 C := by
  set φ : Φ → ℝ := fun f => ∑ y, nullLaw Q0 y * ψ f (history P f y C) with hφ
  have hφ0 : ∀ f, 0 ≤ φ f := fun f =>
    sum_nonneg fun y _ => mul_nonneg (nullLaw_nonneg Q0 hQ0.1 y) (hψ0 _ _)
  have hφ1 : ∀ f, φ f ≤ 1 := fun f => by
    calc φ f ≤ ∑ y : Fin N → Y, nullLaw Q0 y :=
          sum_le_sum fun y _ => mul_le_of_le_one_right (nullLaw_nonneg Q0 hQ0.1 y) (hψ1 _ _)
      _ = 1 := sum_nullLaw Q0 hQ0.2
  -- per (u, f): E[ψ | u, f] ≤ g(u, f) + φ(f)
  have key : ∀ u f, ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C) ≤ gHit P Q0 C u f + φ f := by
    intro u f
    let H : (Fin N → Y) → ℝ := fun y => if u ∈ probed P f y C then 0 else ψ f (history P f y C)
    have hH : ∀ y z, H (Function.update y u z) = H y := by
      intro y z
      simp only [H, mem_probed_update_iff]
      split_ifs with h
      · rfl
      · rw [history_update_of_not_mem' P f y u z C h]
    have hsplit : ∀ y, ψ f (history P f y C) ≤ (if u ∈ probed P f y C then 1 else 0) + H y := by
      intro y
      simp only [H]
      split_ifs
      · simpa using hψ1 f _
      · simp
    have hHle : ∀ y, H y ≤ ψ f (history P f y C) := by
      intro y; simp only [H]; split_ifs
      · exact hψ0 _ _
      · exact le_rfl
    calc ∑ y, labelLaw Q0 Q1 u y * ψ f (history P f y C)
        ≤ ∑ y, labelLaw Q0 Q1 u y * ((if u ∈ probed P f y C then 1 else 0) + H y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsplit y)
            (labelLaw_nonneg Q0 Q1 hQ0.1 hQ1.1 u y)
      _ = gHit P Q0 C u f + ∑ y, nullLaw Q0 y * H y := by
          simp only [mul_add, sum_add_distrib]
          rw [hit_given_eq P Q0 Q1 hQ0.2 hQ1.2, sum_labelLaw_eq Q0 Q1 hQ0.2 hQ1.2 u H hH]
      _ ≤ gHit P Q0 C u f + φ f := by
          have hle : ∑ y, nullLaw Q0 y * H y ≤ φ f :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hHle y) (nullLaw_nonneg Q0 hQ0.1 y)
          linarith
  have hE1 : E1test P R Q0 Q1 C ψ ≤ hitProb P R Q0 Q1 C + ∑ f, mixF R f * φ f := by
    unfold E1test
    rw [hitProb_eq P R Q0 Q1 hQ0.2 hQ1.2]
    have : ∑ f, mixF R f * φ f = (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * φ f := by
      simp only [mixF, mul_assoc, ← mul_sum, sum_mul]
      rw [sum_comm]
    rw [this, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (key u f) ((hR u).1 f)
  have hmix : ∑ f, mixF R f = 1 := by
    simp only [mixF, ← mul_sum]
    rw [sum_comm]
    simp only [fun u => (hR u).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have htv := sum_sub_mul_le_tv (mixF R) R0 φ hmix hR0.2 hφ0 hφ1
  have hE0 : E0test P R0 Q0 C ψ = ∑ f, R0 f * φ f := rfl
  have : ∑ f, (mixF R f - R0 f) * φ f = ∑ f, mixF R f * φ f - ∑ f, R0 f * φ f := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun f _ => by ring
  linarith

end Hitting
