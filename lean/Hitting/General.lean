-- SPDX-License-Identifier: GPL-3.0-or-later
import Hitting.Basic

/-!
# The hitting lemma under the general H-CI hypothesis

Here the label configuration may have an arbitrary joint law, which may depend on the free information `F`:
`L1 u f` is the law of the labels under H1 given `U = u, F = f`, `L0 f` the law under H0 given `F = f`.
The only assumption (H-CI, `HCI`) is that, given `F = f`, the labels of all cells other than the planted cell
`u` have the same joint law under H1 (given `U = u`) as under H0: every function of the labels that ignores the
label of `u` has the same expectation. Labels of non-planted cells may be correlated with each other and with
`F`, and the planted label may depend on everything. The independent model of `Hitting.Basic` is an instance
(`hci_product`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Hitting

variable {N : ℕ} {Φ Y : Type*} [Fintype Φ] [Fintype Y] [DecidableEq Y]

/-- Hypothesis H-CI (general form). -/
def HCI (L1 : Fin N → Φ → (Fin N → Y) → ℝ) (L0 : Φ → (Fin N → Y) → ℝ) : Prop :=
  ∀ (u : Fin N) (f : Φ) (H : (Fin N → Y) → ℝ), (∀ y z, H (Function.update y u z) = H y) →
    ∑ y, L1 u f y * H y = ∑ y, L0 f y * H y

/-- The independent-label model of `Hitting.Basic` satisfies H-CI. -/
theorem hci_product (Q0 Q1 : Y → ℝ) (hQ0 : IsPMF Q0) (hQ1 : IsPMF Q1) :
    HCI (Φ := Φ) (fun u _ y => labelLaw (N := N) Q0 Q1 u y) (fun _ y => nullLaw Q0 y) :=
  fun u _ H hH => sum_labelLaw_eq Q0 Q1 hQ0.2 hQ1.2 u H hH

/-- P1(hit) in the general model. -/
noncomputable def hitProbG (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (L1 : Fin N → Φ → (Fin N → Y) → ℝ)
    (C : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * ∑ y, L1 u f y * (if u ∈ probed P f y C then 1 else 0)

/-- E1[ψ(F, transcript)] in the general model. -/
noncomputable def E1testG (P : Prober N Φ Y) (R : Fin N → Φ → ℝ) (L1 : Fin N → Φ → (Fin N → Y) → ℝ)
    (C : ℕ) (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * ∑ y, L1 u f y * ψ f (history P f y C)

/-- E0[ψ(F, transcript)] in the general model. -/
noncomputable def E0testG (P : Prober N Φ Y) (R0 : Φ → ℝ) (L0 : Φ → (Fin N → Y) → ℝ) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) : ℝ :=
  ∑ f, R0 f * ∑ y, L0 f y * ψ f (history P f y C)

/-- Probability under H0 labels (given `F = f`) that cell `u` is probed within `C` steps. -/
noncomputable def gHitG (P : Prober N Φ Y) (L0 : Φ → (Fin N → Y) → ℝ) (C : ℕ) (u : Fin N) (f : Φ) : ℝ :=
  ∑ y, L0 f y * (if u ∈ probed P f y C then 1 else 0)

section
variable (P : Prober N Φ Y) (L1 : Fin N → Φ → (Fin N → Y) → ℝ) (L0 : Φ → (Fin N → Y) → ℝ)

lemma hitProbG_eq (R : Fin N → Φ → ℝ) (hci : HCI L1 L0) (C : ℕ) :
    hitProbG P R L1 C = (N : ℝ)⁻¹ * ∑ u, ∑ f, R u f * gHitG P L0 C u f := by
  unfold hitProbG gHitG
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun f _ => ?_
  rw [hci u f _ fun y z => by simp only [mem_probed_update_iff]]

lemma gHitG_nonneg (hL0 : ∀ f, IsPMF (L0 f)) (C : ℕ) (u : Fin N) (f : Φ) : 0 ≤ gHitG P L0 C u f :=
  sum_nonneg fun y _ => mul_nonneg ((hL0 f).1 y) (by split_ifs <;> norm_num)

lemma gHitG_le_one (hL0 : ∀ f, IsPMF (L0 f)) (C : ℕ) (u : Fin N) (f : Φ) : gHitG P L0 C u f ≤ 1 := by
  calc gHitG P L0 C u f ≤ ∑ y, L0 f y := by
        refine sum_le_sum fun y _ => ?_
        have := (hL0 f).1 y
        split_ifs <;> simp [this]
    _ = 1 := (hL0 f).2

lemma sum_gHitG_le (hL0 : ∀ f, IsPMF (L0 f)) (C : ℕ) (f : Φ) : ∑ u, gHitG P L0 C u f ≤ C := by
  have : ∑ u, gHitG P L0 C u f = ∑ y, L0 f y * ((probed P f y C).card : ℝ) := by
    unfold gHitG
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    congr 1
    simp
  rw [this]
  calc ∑ y, L0 f y * ((probed P f y C).card : ℝ) ≤ ∑ y, L0 f y * C :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by exact_mod_cast card_probed_le P f y C)
          ((hL0 f).1 y)
    _ = C := by rw [← sum_mul, (hL0 f).2, one_mul]

/-- **B1** (general H-CI). Uninformative free information: P1(hit) ≤ C / N. -/
theorem hitProbG_le_of_uninformative (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hR0 : IsPMF R0)
    (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (hR : ∀ u, R u = R0) (C : ℕ) :
    hitProbG P R L1 C ≤ C / N := by
  rw [hitProbG_eq P L1 L0 R hci, sum_comm]
  simp only [hR, ← mul_sum]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ f, R0 f * ∑ u, gHitG P L0 C u f ≤ ∑ f, R0 f * C :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (sum_gHitG_le P L0 hL0 C f) (hR0.1 f)
    _ = C := by rw [← sum_mul, hR0.2, one_mul]

/-- **B2** (general H-CI). P1(hit) ≤ E_{R0}[sum of the C largest LR_u(F)] / N. -/
theorem hitProbG_le_topSum (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0)
    (hac : ∀ u f, R0 f = 0 → R u f = 0) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ) :
    hitProbG P R L1 C ≤ (∑ f, R0 f * topSum C (fun u => LR R R0 u f)) / N := by
  rw [hitProbG_eq P L1 L0 R hci, sum_comm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun f _ => ?_
  have hLR : ∀ u, 0 ≤ LR R R0 u f := fun u => div_nonneg ((hR u).1 f) (hR0.1 f)
  calc ∑ u, R u f * gHitG P L0 C u f = R0 f * ∑ u, LR R R0 u f * gHitG P L0 C u f := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [R_eq_R0_mul_LR R R0 hac u f]; ring
    _ ≤ R0 f * topSum C (fun u => LR R R0 u f) :=
        mul_le_mul_of_nonneg_left
          (sum_mul_le_topSum C _ _ hLR (gHitG_nonneg P L0 hL0 C · f) (gHitG_le_one P L0 hL0 C · f)
            (sum_gHitG_le P L0 hL0 C f)) (hR0.1 f)

/-- **B3** (general H-CI). For every `l ≥ 0`: P1(hit) ≤ P1(LR_U(F) ≥ l) + C l / N. -/
theorem hitProbG_le_tail (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0)
    (hac : ∀ u f, R0 f = 0 → R u f = 0) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ) (l : ℝ)
    (hl : 0 ≤ l) :
    hitProbG P R L1 C ≤ tailProb R R0 l + C * l / N := by
  rw [hitProbG_eq P L1 L0 R hci]
  unfold tailProb
  have key : ∀ u f, R u f * gHitG P L0 C u f ≤
      R u f * (if l ≤ LR R R0 u f then 1 else 0) + l * R0 f * gHitG P L0 C u f := by
    intro u f
    have hg0 := gHitG_nonneg P L0 hL0 C u f
    have hg1 := gHitG_le_one P L0 hL0 C u f
    have hRu := (hR u).1 f
    have hR0f := hR0.1 f
    split_ifs with hlr
    · nlinarith [mul_nonneg (mul_nonneg hl hR0f) hg0]
    · rw [not_le] at hlr
      rw [R_eq_R0_mul_LR R R0 hac u f]
      nlinarith [mul_le_mul_of_nonneg_left hlr.le (mul_nonneg hR0f hg0)]
  have hsum : ∑ u, ∑ f, R u f * gHitG P L0 C u f ≤
      ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) + C * l := by
    calc ∑ u, ∑ f, R u f * gHitG P L0 C u f ≤ ∑ u, ∑ f, (R u f * (if l ≤ LR R R0 u f then 1 else 0)
          + l * R0 f * gHitG P L0 C u f) := sum_le_sum fun u _ => sum_le_sum fun f _ => key u f
      _ = ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) +
          ∑ f, l * R0 f * ∑ u, gHitG P L0 C u f := by
          simp only [sum_add_distrib, mul_sum]
          rw [sum_comm (f := fun u f => l * R0 f * gHitG P L0 C u f)]
      _ ≤ ∑ u, ∑ f, R u f * (if l ≤ LR R R0 u f then 1 else 0) + ∑ f, l * R0 f * C := by
          gcongr with f
          · exact mul_nonneg hl (hR0.1 f)
          · exact sum_gHitG_le P L0 hL0 C f
      _ = _ := by
          rw [← sum_mul, ← mul_sum, hR0.2]; ring
  have hCl : (C : ℝ) * l / N = (N : ℝ)⁻¹ * (C * l) := by rw [div_eq_inv_mul]
  rw [hCl, ← mul_add]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

/-- **B4** (general H-CI). Any test `ψ ∈ [0,1]` of the free information and the transcript of `C` probes
satisfies E1[ψ] − E0[ψ] ≤ TV(law of F under H1, R0) + P1(hit). -/
theorem test_advantageG_le (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hN : 0 < N) (hR : ∀ u, IsPMF (R u))
    (hR0 : IsPMF R0) (hL1 : ∀ u f y, 0 ≤ L1 u f y) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ)
    (ψ : Φ → List (Fin N × Y) → ℝ) (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) :
    E1testG P R L1 C ψ - E0testG P R0 L0 C ψ ≤ tvDist (mixF R) R0 + hitProbG P R L1 C := by
  set φ : Φ → ℝ := fun f => ∑ y, L0 f y * ψ f (history P f y C) with hφ
  have hφ0 : ∀ f, 0 ≤ φ f := fun f =>
    sum_nonneg fun y _ => mul_nonneg ((hL0 f).1 y) (hψ0 _ _)
  have hφ1 : ∀ f, φ f ≤ 1 := fun f => by
    calc φ f ≤ ∑ y, L0 f y :=
          sum_le_sum fun y _ => mul_le_of_le_one_right ((hL0 f).1 y) (hψ1 _ _)
      _ = 1 := (hL0 f).2
  have key : ∀ u f, ∑ y, L1 u f y * ψ f (history P f y C) ≤ gHitG P L0 C u f + φ f := by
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
    calc ∑ y, L1 u f y * ψ f (history P f y C)
        ≤ ∑ y, L1 u f y * ((if u ∈ probed P f y C then 1 else 0) + H y) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsplit y) (hL1 u f y)
      _ = gHitG P L0 C u f + ∑ y, L0 f y * H y := by
          simp only [mul_add, sum_add_distrib]
          rw [hci u f _ fun y z => by simp only [mem_probed_update_iff], hci u f H hH]
          rfl
      _ ≤ gHitG P L0 C u f + φ f := by
          have hle : ∑ y, L0 f y * H y ≤ φ f :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hHle y) ((hL0 f).1 y)
          linarith
  have hE1 : E1testG P R L1 C ψ ≤ hitProbG P R L1 C + ∑ f, mixF R f * φ f := by
    unfold E1testG
    rw [hitProbG_eq P L1 L0 R hci]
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
  have hE0 : E0testG P R0 L0 C ψ = ∑ f, R0 f * φ f := rfl
  have : ∑ f, (mixF R f - R0 f) * φ f = ∑ f, mixF R f * φ f - ∑ f, R0 f * φ f := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun f _ => by ring
  linarith

/-- **B3 + B4 combined** (general H-CI): for every `l ≥ 0` and every test `ψ ∈ [0,1]`,
E1[ψ] − E0[ψ] ≤ TV + P1(LR_U(F) ≥ l) + C l / N. -/
theorem test_advantageG_le_tail (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (hN : 0 < N) (hR : ∀ u, IsPMF (R u))
    (hR0 : IsPMF R0) (hac : ∀ u f, R0 f = 0 → R u f = 0) (hL1 : ∀ u f y, 0 ≤ L1 u f y)
    (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ) (ψ : Φ → List (Fin N × Y) → ℝ)
    (hψ0 : ∀ f t, 0 ≤ ψ f t) (hψ1 : ∀ f t, ψ f t ≤ 1) (l : ℝ) (hl : 0 ≤ l) :
    E1testG P R L1 C ψ - E0testG P R0 L0 C ψ ≤ tvDist (mixF R) R0 + (tailProb R R0 l + C * l / N) := by
  have h1 := test_advantageG_le P L1 L0 R R0 hN hR hR0 hL1 hL0 hci C ψ hψ0 hψ1
  have h2 := hitProbG_le_tail P L1 L0 R R0 hR hR0 hac hL0 hci C l hl
  linarith

end

end Hitting
