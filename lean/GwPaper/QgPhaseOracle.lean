-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgClassicalRun
import GwPaper.QgBennett

/-!
# The Bennett circuit is the phase oracle on embedded states (package `QgPhaseOracle`)

Statement. If `C` computes `f` (`Computes C f o fl`), then for every input-register state `φ`
`(bennett C o fl).toQ.run (embed fl φ) = embed fl (phaseOr f φ)`:
with the flag in `|−⟩` and all other ancillas `0`, the `2 G + 1` classical gates act as `|x⟩ ↦ (-1)^{f x} |x⟩`
(phase kickback).  Also `embed` is linear and isometric.

Source: design target (2) (oracle cost O(G) via Bennett uncompute); the quantum-search notes, sect. 2 ("phase flip and uncomputation").

Proof plan.
1. Pointwise at `y` (`PiLp.ext`): by `CCircuit.run_toQ_apply` and `bennett_reverse`, the left side at `y` is
   `embed fl φ (B y)` with `B = (bennett C o fl).act`.
2. If `y` is not clean (`∃ a ≠ fl, y (inr a) = true`), neither is `B y` (`bennett_clean_iff`): both sides are `0`
   (`embed` definition, `if_neg`).
3. If `y` is clean, `y = Sum.elim x (clean fl b)` with `x = inPart y`, `b = y (inr fl)`; by `bennett_act`,
   `B y = Sum.elim x (clean fl (b xor f x))`, so the left side is `φ x · s(b xor f x) / √2` with `s(true) = -1`,
   `s(false) = 1`, and `s(b xor c) = (if c then -1 else 1) · s(b)` (`cases b; cases c; simp`).  The right side is
   `(if f x then -1 else 1) · φ x · s(b) / √2`.  `ring`.
4. `embed_add`, `embed_smul`: pointwise, `split_ifs`, `ring`.  `norm_embed`: `EuclideanSpace.norm_eq`; the clean strings
   are in bijection with `(Fin n → Bool) × Bool` and `|s(b)/√2|² = 1/2`, two flag values give `∑_x |φ x|²`.
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

theorem embed_add (fl : A) (φ χ : InSpace n) : embed fl (φ + χ) = embed fl φ + embed fl χ := by
  ext y
  simp only [embed, PiLp.add_apply]
  split_ifs <;> simp [add_mul] <;> ring

theorem embed_smul (fl : A) (c : ℂ) (φ : InSpace n) : embed fl (c • φ) = c • embed fl φ := by
  ext y
  simp only [embed, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_assoc]

private theorem qgpo_clean_elim (fl : A) (x : Fin n → Bool) (b : Bool) :
    (∀ a, a ≠ fl → (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) (Sum.inr a) = false) := by
  intro a ha
  simp [clean, Function.update_apply, ha]

private theorem qgpo_sq (b : Bool) :
    ‖((if b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ))‖ ^ 2 = 1 / 2 := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  cases b <;> simp [norm_inv, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt h2]

private theorem qgpo_embed_pos (fl : A) (φ : InSpace n) (y : Fin n ⊕ A → Bool)
    (hy : ∀ a, a ≠ fl → y (Sum.inr a) = false) :
    embed fl φ y = φ (inPart y) * ((if y (Sum.inr fl) then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
  simp only [embed]
  rw [if_pos hy]

private theorem qgpo_embed_neg (fl : A) (φ : InSpace n) (y : Fin n ⊕ A → Bool)
    (hy : ¬ ∀ a, a ≠ fl → y (Sum.inr a) = false) : embed fl φ y = 0 := by
  simp only [embed]
  rw [if_neg hy]

private def qgpoE (fl : A) (p : (Fin n → Bool) × Bool) : Fin n ⊕ A → Bool :=
  Sum.elim p.1 (clean fl p.2)

theorem norm_embed (fl : A) (φ : InSpace n) : ‖embed fl φ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  -- map from (input, flag) to basis strings
  have hesimp : ∀ p, qgpoE (n := n) fl p = Sum.elim p.1 (clean fl p.2) := fun p => rfl
  have he : Function.Injective (qgpoE (n := n) fl) := by
    intro p q h
    have h1 : p.1 = q.1 := by
      funext i; have := congrFun h (Sum.inl i); simpa [hesimp] using this
    have h2 : p.2 = q.2 := by
      have := congrFun h (Sum.inr fl); simpa [hesimp, clean] using this
    exact Prod.ext h1 h2
  have hsupp : ∀ y, y ∉ Finset.univ.image (qgpoE (n := n) fl) → ‖embed fl φ y‖ ^ 2 = 0 := by
    intro y hy
    have hnc : ¬ (∀ a, a ≠ fl → y (Sum.inr a) = false) := by
      intro hc
      apply hy
      refine Finset.mem_image.mpr ⟨(inPart y, y (Sum.inr fl)), Finset.mem_univ _, ?_⟩
      rw [hesimp]
      funext w
      cases w with
      | inl i => simp [hesimp, inPart]
      | inr c =>
        by_cases h : c = fl
        · subst h; simp [hesimp, clean]
        · simp [hesimp, clean, Function.update_apply, h, hc c h]
    rw [qgpo_embed_neg fl φ y hnc]; simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (qgpoE (n := n) fl))) (fun y _ hy => hsupp y hy),
    Finset.sum_image (fun p _ q _ h => he h)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hemb : ∀ b : Bool, ‖embed fl φ (qgpoE fl (x, b))‖ ^ 2 = ‖φ x‖ ^ 2 / 2 := by
    intro b
    have hc := qgpo_clean_elim (A := A) fl x b
    have : embed fl φ (qgpoE fl (x, b)) = φ x * ((if b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
      have h1 : (qgpoE fl (x, b)) = Sum.elim x (clean fl b) := rfl
      rw [h1, qgpo_embed_pos fl φ _ hc]
      have hin : inPart (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) = x := by
        funext i; simp [inPart]
      have hfl : (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) (Sum.inr fl) = b := by
        simp [clean]
      rw [hin, hfl]
    rw [this, norm_mul, mul_pow, qgpo_sq]; ring
  simp only [Fintype.sum_bool, hemb]
  ring

theorem run_bennett_embed {C : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {o fl : A}
    (hC : Computes C f o fl) (φ : InSpace n) :
    (bennett C o fl).toQ.run (embed fl φ) = embed fl (phaseOr f φ) := by
  ext y
  rw [CCircuit.run_toQ_apply, bennett_reverse]
  by_cases hy : (∀ a, a ≠ fl → y (Sum.inr a) = false)
  · have hzeq : y = Sum.elim (inPart y) (clean fl (y (Sum.inr fl))) := by
      funext w
      cases w with
      | inl i => simp [inPart]
      | inr c =>
        by_cases h : c = fl
        · subst h; simp [clean]
        · simp [clean, Function.update_apply, h, hy c h]
    have hB := bennett_act hC (inPart y) (y (Sum.inr fl))
    rw [← hzeq] at hB
    have hcl := (bennett_clean_iff hC y).mpr hy
    rw [hB]
    have hcl2 : (∀ a, a ≠ fl → (Sum.elim (inPart y) (clean fl (xor (y (Sum.inr fl)) (f (inPart y)))) : Fin n ⊕ A → Bool) (Sum.inr a) = false) :=
      qgpo_clean_elim fl _ _
    have hin : inPart (Sum.elim (inPart y) (clean fl (xor (y (Sum.inr fl)) (f (inPart y)))) : Fin n ⊕ A → Bool) = inPart y := by
      funext i; simp [inPart]
    have hfl : (Sum.elim (inPart y) (clean fl (xor (y (Sum.inr fl)) (f (inPart y)))) : Fin n ⊕ A → Bool) (Sum.inr fl)
        = xor (y (Sum.inr fl)) (f (inPart y)) := by simp [clean]
    rw [qgpo_embed_pos fl _ _ hcl2, qgpo_embed_pos fl _ _ hy, hin, hfl]
    simp only [phaseOr]
    cases hb : y (Sum.inr fl) <;> cases hf : f (inPart y) <;> simp
  · have hnc := mt (bennett_clean_iff hC y).mp hy
    rw [qgpo_embed_neg fl _ _ hy]
    exact qgpo_embed_neg fl _ _ (by simpa using hnc)

end GwPaper.Qg
