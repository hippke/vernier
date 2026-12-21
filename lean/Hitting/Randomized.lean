-- SPDX-License-Identifier: GPL-3.0-or-later
import Hitting.General

/-!
# Randomised probers

A randomised prober is a deterministic prober that also reads a private seed `w : W` with law `ν`, independent of
`U`, `F` and the labels. Formally it is a `Prober N (W × Φ) Y` whose free information is the pair `(w, f)` with
H1 law `ν w · R u f` (`seeded ν (R u)`) and H0 law `ν w · R0 f`. The bounds below are stated with the right-hand
sides of the *unseeded* model (`R`, `R0`), so the seed buys nothing. The test may also read the seed.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Hitting

variable {N : ℕ} {Φ Y W : Type*} [Fintype Φ] [Fintype Y] [DecidableEq Y] [Fintype W]

/-- Law of (seed, free information): product of the seed law `ν` and `p`. -/
def seeded (ν : W → ℝ) (p : Φ → ℝ) : W × Φ → ℝ := fun x => ν x.1 * p x.2

lemma isPMF_seeded {ν : W → ℝ} {p : Φ → ℝ} (hν : IsPMF ν) (hp : IsPMF p) : IsPMF (seeded ν p) := by
  refine ⟨fun x => mul_nonneg (hν.1 _) (hp.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [seeded, ← mul_sum, hp.2, mul_one, hν.2]

lemma hci_seeded {L1 : Fin N → Φ → (Fin N → Y) → ℝ} {L0 : Φ → (Fin N → Y) → ℝ} (hci : HCI L1 L0) :
    HCI (fun u (x : W × Φ) => L1 u x.2) (fun x => L0 x.2) :=
  fun u x H hH => hci u x.2 H hH

lemma LR_seeded (ν : W → ℝ) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ) (u : Fin N) (w : W) (f : Φ) (hw : ν w ≠ 0) :
    LR (fun u => seeded ν (R u)) (seeded ν R0) u (w, f) = LR R R0 u f := by
  simp only [LR, seeded]
  rw [mul_div_mul_left _ _ hw]

variable (P : Prober N (W × Φ) Y) (L1 : Fin N → Φ → (Fin N → Y) → ℝ) (L0 : Φ → (Fin N → Y) → ℝ)
  (ν : W → ℝ) (R : Fin N → Φ → ℝ) (R0 : Φ → ℝ)

/-- **B1** for randomised probers: uninformative free information gives P1(hit) ≤ C / N. -/
theorem hitProbG_rand_le_of_uninformative (hν : IsPMF ν) (hR0 : IsPMF R0) (hL0 : ∀ f, IsPMF (L0 f))
    (hci : HCI L1 L0) (hR : ∀ u, R u = R0) (C : ℕ) :
    hitProbG P (fun u => seeded ν (R u)) (fun u x => L1 u x.2) C ≤ C / N :=
  hitProbG_le_of_uninformative P _ (fun x => L0 x.2) _ (seeded ν R0) (isPMF_seeded hν hR0)
    (fun x => hL0 x.2) (hci_seeded hci) (fun u => by rw [hR u]) C

/-- **B2** for randomised probers. -/
theorem hitProbG_rand_le_topSum (hν : IsPMF ν) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0)
    (hac : ∀ u f, R0 f = 0 → R u f = 0) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ) :
    hitProbG P (fun u => seeded ν (R u)) (fun u x => L1 u x.2) C ≤
      (∑ f, R0 f * topSum C (fun u => LR R R0 u f)) / N := by
  have hac' : ∀ u x, seeded ν R0 x = 0 → seeded ν (R u) x = 0 := by
    intro u x h
    rcases mul_eq_zero.1 h with h | h
    · simp [seeded, h]
    · simp [seeded, hac u _ h]
  refine (hitProbG_le_topSum P _ (fun x => L0 x.2) _ (seeded ν R0) (fun u => isPMF_seeded hν (hR u))
    (isPMF_seeded hν hR0) hac' (fun x => hL0 x.2) (hci_seeded hci) C).trans (le_of_eq ?_)
  congr 1
  rw [Fintype.sum_prod_type]
  have hterm : ∀ w f, seeded ν R0 (w, f) * topSum C (fun u => LR (fun u => seeded ν (R u)) (seeded ν R0) u (w, f))
      = ν w * (R0 f * topSum C (fun u => LR R R0 u f)) := by
    intro w f
    by_cases hw : ν w = 0
    · simp [seeded, hw]
    · rw [show (fun u => LR (fun u => seeded ν (R u)) (seeded ν R0) u (w, f)) = fun u => LR R R0 u f from
        funext fun u => LR_seeded ν R R0 u w f hw]
      simp only [seeded]; ring
  simp only [hterm, ← mul_sum, ← sum_mul, hν.2, one_mul]

/-- **B3** for randomised probers. -/
theorem hitProbG_rand_le_tail (hν : IsPMF ν) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0)
    (hac : ∀ u f, R0 f = 0 → R u f = 0) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ) (l : ℝ)
    (hl : 0 ≤ l) :
    hitProbG P (fun u => seeded ν (R u)) (fun u x => L1 u x.2) C ≤ tailProb R R0 l + C * l / N := by
  have hac' : ∀ u x, seeded ν R0 x = 0 → seeded ν (R u) x = 0 := by
    intro u x h
    rcases mul_eq_zero.1 h with h | h
    · simp [seeded, h]
    · simp [seeded, hac u _ h]
  refine (hitProbG_le_tail P _ (fun x => L0 x.2) _ (seeded ν R0) (fun u => isPMF_seeded hν (hR u))
    (isPMF_seeded hν hR0) hac' (fun x => hL0 x.2) (hci_seeded hci) C l hl).trans (le_of_eq ?_)
  congr 1
  unfold tailProb
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ w f, seeded ν (R u) (w, f) *
      (if l ≤ LR (fun u => seeded ν (R u)) (seeded ν R0) u (w, f) then 1 else 0)
      = ν w * (R u f * (if l ≤ LR R R0 u f then 1 else 0)) := by
    intro w f
    by_cases hw : ν w = 0
    · simp [seeded, hw]
    · rw [LR_seeded ν R R0 u w f hw]
      simp only [seeded]; ring
  simp only [hterm, ← mul_sum, ← sum_mul, hν.2, one_mul]

lemma tvDist_seeded (hν : IsPMF ν) :
    tvDist (mixF (fun u => seeded ν (R u))) (seeded ν R0) = tvDist (mixF R) R0 := by
  unfold tvDist
  congr 1
  rw [Fintype.sum_prod_type]
  have hterm : ∀ w f, |mixF (fun u => seeded ν (R u)) (w, f) - seeded ν R0 (w, f)| =
      ν w * |mixF R f - R0 f| := by
    intro w f
    have : mixF (fun u => seeded ν (R u)) (w, f) - seeded ν R0 (w, f) = ν w * (mixF R f - R0 f) := by
      simp only [mixF, seeded, ← mul_sum]; ring
    rw [this, abs_mul, abs_of_nonneg (hν.1 w)]
  simp only [hterm, ← mul_sum, ← sum_mul, hν.2, one_mul]

/-- **B4** for randomised probers (the test may also read the seed). -/
theorem test_advantageG_rand_le (hN : 0 < N) (hν : IsPMF ν) (hR : ∀ u, IsPMF (R u)) (hR0 : IsPMF R0)
    (hL1 : ∀ u f y, 0 ≤ L1 u f y) (hL0 : ∀ f, IsPMF (L0 f)) (hci : HCI L1 L0) (C : ℕ)
    (ψ : W × Φ → List (Fin N × Y) → ℝ) (hψ0 : ∀ x t, 0 ≤ ψ x t) (hψ1 : ∀ x t, ψ x t ≤ 1) :
    E1testG P (fun u => seeded ν (R u)) (fun u x => L1 u x.2) C ψ - E0testG P (seeded ν R0) (fun x => L0 x.2) C ψ
      ≤ tvDist (mixF R) R0 + hitProbG P (fun u => seeded ν (R u)) (fun u x => L1 u x.2) C := by
  rw [← tvDist_seeded ν R R0 hν]
  exact test_advantageG_le P _ (fun x => L0 x.2) _ (seeded ν R0) hN (fun u => isPMF_seeded hν (hR u))
    (isPMF_seeded hν hR0) (fun u x y => hL1 u x.2 y) (fun x => hL0 x.2) (hci_seeded hci) C ψ hψ0 hψ1

end Hitting
