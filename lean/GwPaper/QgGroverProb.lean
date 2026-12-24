-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgGroverState
import GwPaper.QgGroverAbstract

/-!
# Success probability of the Grover circuit (package `QgGroverProb`)

Statement. If `Cf` computes `f`, `Cz` computes `zeroPred`, and `0 < t < 2^n` inputs are marked (`t = markedCount f`),
then measuring after `j` iterations gives a marked input with probability exactly `sin²((2j+1)θ)`,
`θ = arcsin √(t / 2^n)` (`groverAngle t (2^n)`).

Source: Boyer, Brassard, Høyer, Tapp (1998), sect. 3, eq. for `k_j, l_j`; the quantum-search notes, sect. 2.

Proof plan.
1. In `InSpace n`: `g = t^{-1/2} ∑_{f x} e_x`, `b = (N-t)^{-1/2} ∑_{¬f x} e_x` (`N = 2^n`), as explicit
   `WithLp.toLp` functions.  `‖g‖ = ‖b‖ = 1`, `⟨g, b⟩ = 0` (`EuclideanSpace.norm_eq`, `PiLp.inner_apply`,
   disjoint supports, `markedCount`, `Finset.sum_boole`/`Finset.card_filter`).
2. `unif n = sin θ · g + cos θ · b` with `sin θ = √(t/N)` (`Real.sin_arcsin`, `0 ≤ √(t/N) ≤ 1`) and
   `cos θ = √(1 - t/N)` (`Real.cos_arcsin`); pointwise: `√(t/N) t^{-1/2} = N^{-1/2}` (`Real.sqrt_div`, field_simp).
3. `O := phaseOr f` as a linear map (`LinearMap.mk`, pointwise), `O g = -g`, `O b = b`.
4. `grover_rotation` gives `G^[j] (unif n) = sin((2j+1)θ) g + cos((2j+1)θ) b`; `run_groverCircuit` gives the state
   `embed fl (±(…))`.
5. `probGood_embed`: `probGood f (embed fl φ) = ∑_x [f x] |φ x|²` — the clean strings with input `x` are the two
   flag values with weight `1/2` each (`Fintype.sum_equiv` / split the sum over `y` into clean and non-clean strings;
   non-clean terms vanish).  For `φ = ±(c_g g + c_b b)` the marked part is `c_g² ‖g‖² = sin²((2j+1)θ)`
   (`|(-1)^j|² = 1`, `Complex.normSq` of real casts).
-/

namespace GwPaper.Qg

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

private theorem qggp_clean_elim (fl : A) (x : Fin n → Bool) (b : Bool) :
    (∀ a, a ≠ fl → (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) (Sum.inr a) = false) := by
  intro a ha
  simp [clean, Function.update_apply, ha]

private theorem qggp_sq (b : Bool) :
    ‖((if b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ))‖ ^ 2 = 1 / 2 := by
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  cases b <;> simp [norm_inv, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt h2]

private def qggpE (fl : A) (p : (Fin n → Bool) × Bool) : Fin n ⊕ A → Bool :=
  Sum.elim p.1 (clean fl p.2)

theorem probGood_embed (f : (Fin n → Bool) → Bool) (fl : A) (φ : InSpace n) :
    probGood f (embed fl φ) = ∑ x, if f x then ‖φ x‖ ^ 2 else 0 := by
  unfold probGood
  have hesimp : ∀ p, qggpE (n := n) fl p = Sum.elim p.1 (clean fl p.2) := fun p => rfl
  have he : Function.Injective (qggpE (n := n) fl) := by
    intro p q h
    have h1 : p.1 = q.1 := by
      funext i; have := congrFun h (Sum.inl i); simpa [hesimp] using this
    have h2 : p.2 = q.2 := by
      have := congrFun h (Sum.inr fl); simpa [hesimp, clean] using this
    exact Prod.ext h1 h2
  have hsupp : ∀ y, y ∉ Finset.univ.image (qggpE (n := n) fl) →
      (if f (inPart y) then ‖embed fl φ y‖ ^ 2 else 0) = 0 := by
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
    have : embed fl φ y = 0 := by
      simp only [embed]; rw [if_neg hnc]
    rw [this]; simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (qggpE (n := n) fl)))
    (fun y _ hy => hsupp y hy), Finset.sum_image (fun p _ q _ h => he h)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hemb : ∀ b : Bool, ‖embed fl φ (qggpE fl (x, b))‖ ^ 2 = ‖φ x‖ ^ 2 / 2 := by
    intro b
    have hc := qggp_clean_elim (A := A) fl x b
    have hin : inPart (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) = x := by
      funext i; simp [inPart]
    have hfl : (Sum.elim x (clean fl b) : Fin n ⊕ A → Bool) (Sum.inr fl) = b := by
      simp [clean]
    have : embed fl φ (qggpE fl (x, b)) = φ x * ((if b then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℂ)) := by
      have h1 : (qggpE fl (x, b)) = Sum.elim x (clean fl b) := rfl
      rw [h1]
      simp only [embed]
      rw [if_pos hc, hin, hfl]
    rw [this, norm_mul, mul_pow, qggp_sq]; ring
  have hin : ∀ b : Bool, inPart (qggpE (n := n) fl (x, b)) = x := by
    intro b; funext i; simp [inPart, qggpE]
  simp only [Fintype.sum_bool, hemb, hin]
  split_ifs <;> ring

private noncomputable def qggpG (f : (Fin n → Bool) → Bool) : InSpace n :=
  WithLp.toLp 2 (fun x => if f x then (((Real.sqrt (markedCount f : ℝ))⁻¹ : ℝ) : ℂ) else 0)

private noncomputable def qggpB (f : (Fin n → Bool) → Bool) : InSpace n :=
  WithLp.toLp 2 (fun x => if f x then 0 else (((Real.sqrt ((2 : ℝ) ^ n - markedCount f))⁻¹ : ℝ) : ℂ))

private theorem qggp_sum_marked (f : (Fin n → Bool) → Bool) (c : ℝ) :
    ∑ x, (if f x then c else 0) = (markedCount f : ℝ) * c := by
  rw [← Finset.sum_filter]
  simp [markedCount]

private theorem qggp_sum_unmarked (f : (Fin n → Bool) → Bool) (c : ℝ) :
    ∑ x, (if f x then 0 else c) = ((2 : ℝ) ^ n - markedCount f) * c := by
  have h : ∀ x, (if f x then (0 : ℝ) else c) = c - (if f x then c else 0) := by
    intro x; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, qggp_sum_marked]
  simp
  ring

private theorem qggp_norm_g (f : (Fin n → Bool) → Bool) (ht0 : 0 < markedCount f) :
    ‖qggpG f‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ x, ‖(qggpG f) x‖ ^ 2 = if f x then ((markedCount f : ℝ))⁻¹ else 0 := by
    intro x
    simp only [qggpG]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  simp only [h, qggp_sum_marked]
  have : (markedCount f : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [mul_inv_cancel₀ this]; simp

private theorem qggp_norm_b (f : (Fin n → Bool) → Bool) (ht1 : markedCount f < 2 ^ n) :
    ‖qggpB f‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hlt : (markedCount f : ℝ) < 2 ^ n := by exact_mod_cast ht1
  have h : ∀ x, ‖(qggpB f) x‖ ^ 2 = if f x then 0 else (((2 : ℝ) ^ n - markedCount f))⁻¹ := by
    intro x
    simp only [qggpB]
    split_ifs
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by linarith)]
  simp only [h, qggp_sum_unmarked]
  have : ((2 : ℝ) ^ n - markedCount f) ≠ 0 := by linarith
  rw [mul_inv_cancel₀ this]; simp

private theorem qggp_inner_gb (f : (Fin n → Bool) → Bool) : inner ℂ (qggpG f) (qggpB f) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  simp only [qggpG, qggpB]
  split_ifs <;> simp

private noncomputable def qggpO (f : (Fin n → Bool) → Bool) : InSpace n →ₗ[ℂ] InSpace n where
  toFun := phaseOr f
  map_add' a b := by
    ext x; simp only [phaseOr, PiLp.add_apply]; ring
  map_smul' c a := by
    ext x; simp only [phaseOr, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem qggp_Og (f : (Fin n → Bool) → Bool) : qggpO f (qggpG f) = -qggpG f := by
  ext x
  simp only [qggpO, LinearMap.coe_mk, AddHom.coe_mk, phaseOr, qggpG, PiLp.neg_apply]
  split_ifs <;> simp

private theorem qggp_Ob (f : (Fin n → Bool) → Bool) : qggpO f (qggpB f) = qggpB f := by
  ext x
  simp only [qggpO, LinearMap.coe_mk, AddHom.coe_mk, phaseOr, qggpB]
  split_ifs <;> simp

private theorem qggp_unif (f : (Fin n → Bool) → Bool) (ht0 : 0 < markedCount f)
    (ht1 : markedCount f < 2 ^ n) :
    unif n = (Real.sin (groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpG f +
      (Real.cos (groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpB f := by
  have hlt : (markedCount f : ℝ) < 2 ^ n := by exact_mod_cast ht1
  have hpos : (0 : ℝ) < markedCount f := by exact_mod_cast ht0
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hq0 : (0 : ℝ) ≤ (markedCount f : ℝ) / ((2 ^ n : ℕ) : ℝ) := by positivity
  have hq1 : (markedCount f : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ 1 := by
    push_cast; rw [div_le_one hN]; exact hlt.le
  have hs : Real.sin (groverAngle (markedCount f) (2 ^ n)) =
      Real.sqrt ((markedCount f : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
    unfold groverAngle
    apply Real.sin_arcsin
    · exact le_trans (by norm_num) (Real.sqrt_nonneg _)
    · rw [Real.sqrt_le_one]; exact hq1
  have hc : Real.cos (groverAngle (markedCount f) (2 ^ n)) =
      Real.sqrt (1 - (markedCount f : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
    unfold groverAngle
    rw [Real.cos_arcsin, Real.sq_sqrt hq0]
  rw [hs, hc]
  push_cast
  have hsq : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr hN
  have hsq1 : (0 : ℝ) < Real.sqrt (markedCount f : ℝ) := Real.sqrt_pos.mpr hpos
  have hsq2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n - markedCount f) := Real.sqrt_pos.mpr (by linarith)
  have e1 : Real.sqrt ((markedCount f : ℝ) / (2 ^ n)) * (Real.sqrt (markedCount f : ℝ))⁻¹
      = (Real.sqrt (2 ^ n))⁻¹ := by
    rw [Real.sqrt_div hpos.le]; field_simp
  have e2 : Real.sqrt (1 - (markedCount f : ℝ) / (2 ^ n)) *
      (Real.sqrt ((2 : ℝ) ^ n - markedCount f))⁻¹ = (Real.sqrt (2 ^ n))⁻¹ := by
    rw [show 1 - (markedCount f : ℝ) / (2 ^ n) = ((2 : ℝ) ^ n - markedCount f) / 2 ^ n by
      field_simp, Real.sqrt_div (by linarith)]
    field_simp
  ext x
  simp only [unif, qggpG, qggpB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hx : f x
  · simp only [hx, if_true, mul_zero, add_zero]
    have := congrArg (fun r : ℝ => (r : ℂ)) e1
    push_cast at this ⊢
    exact this.symm
  · simp only [hx, if_false, mul_zero, zero_add]
    have := congrArg (fun r : ℝ => (r : ℂ)) e2
    push_cast at this
    simpa [hx] using this.symm

theorem grover_prob {Cf Cz : CCircuit (Fin n ⊕ A)} {f : (Fin n → Bool) → Bool} {of oz fl : A}
    (hf : Computes Cf f of fl) (hz : Computes Cz zeroPred oz fl)
    (ht0 : 0 < markedCount f) (ht1 : markedCount f < 2 ^ n) (j : ℕ) :
    probGood f ((groverCircuit Cf Cz of oz fl j).run (ket (zeroStr _))) =
      Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 := by
  rw [run_groverCircuit hf hz, probGood_embed]
  have hrot := grover_rotation (qggpG f) (qggpB f) (qggp_norm_g f ht0) (qggp_norm_b f ht1)
    (qggp_inner_gb f) (groverAngle (markedCount f) (2 ^ n)) (qggpO f) (qggp_Og f) (qggp_Ob f) j
  rw [← qggp_unif f ht0 ht1] at hrot
  have hrot' : (fun v => reflAbout (unif n) (phaseOr f v))^[j] (unif n) =
      (Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpG f +
      (Real.cos ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpB f := hrot
  rw [hrot']
  have hpos : (0 : ℝ) < markedCount f := by exact_mod_cast ht0
  have hc : ‖((-1 : ℂ) ^ j)‖ = 1 := by simp
  have h : ∀ x, (if f x then ‖(((-1 : ℂ) ^ j) • ((Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpG f +
      (Real.cos ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) : ℂ) • qggpB f)) x‖ ^ 2 else 0) =
      if f x then Real.sin ((2 * j + 1) * groverAngle (markedCount f) (2 ^ n)) ^ 2 * (markedCount f : ℝ)⁻¹
      else 0 := by
    intro x
    by_cases hx : f x
    · simp only [hx, if_true, qggpG, qggpB, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, mul_zero,
        add_zero, norm_mul, hc, one_mul, if_false]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp [hx]
  simp only [h, qggp_sum_marked]
  field_simp

end GwPaper.Qg
