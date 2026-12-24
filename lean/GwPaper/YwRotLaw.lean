-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the rotation map induces the product of the pair laws `qRot` (package)

Averaging `rotAvg` over the product sign law with means `a` gives exactly the product over the pairs `l` of the
pair laws `qRot (..) (a (l,0)) (a (l,1))` (`yw_rotAvg_law`). No approximation.

Proof plan. Unfold `expect`, `rotAvg`, `rotVec`, `prodLaw`, `qRot`. Reindex `CIdx m = Fin (m³) × Fin 2` as pairs:
`(CIdx m → Bool) ≃ (Fin (m³) → Bool × Bool)` (`Equiv.curry` and `Fin 2 → Bool ≃ Bool × Bool`,
`Fintype.prod_prod_type`); then the sum over `x` and `ω` of a product over pairs factorises
(`Fintype.prod_sum` twice, `Finset.sum_comm`, `Finset.sum_fiberwise` over the output `v`), and the pair factor
is the definition of `qRot`. Powers: `((2^r)^3·4)^(m³) = ∏_l (2^r 2^r 2^r 4)` (`Finset.prod_const`,
`Finset.card_univ`, `Fintype.card_fin`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

theorem yw_rotAvg_law (m : ℕ) (δ : ℝ × ℝ × ℝ) (ρ₀ : ℝ) (r : ℕ) (a : CIdx m → ℝ) (f : (CIdx m → Bool) → ℝ) :
    expect (prodLaw a) (rotAvg m δ ρ₀ r f) =
      ∑ v : CIdx m → Bool, f v * ∏ l : Fin (m ^ 3),
        qRot (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) r (negB (Real.cos (cphaseR m δ l)))
          (negB (Real.sin (cphaseR m δ l))) (a (l, 0)) (a (l, 1)) (v (l, 0), v (l, 1)) := by
  classical
  set W : ℝ := (2 : ℝ) ^ r * 2 ^ r * 2 ^ r * 4 with hW
  let pu : Fin (m ^ 3) → Bool × Bool → ℝ := fun l u =>
    (1 + a (l, 0) * sgn u.1) / 2 * ((1 + a (l, 1) * sgn u.2) / 2)
  let ro : Fin (m ^ 3) → Bool × Bool → RotRand r → Bool × Bool := fun l u w =>
    rotOne (rotTauP m δ r l) (rotTauK m δ ρ₀ r l) (negB (Real.cos (cphaseR m δ l)))
      (negB (Real.sin (cphaseR m δ l))) u w
  let e : (CIdx m → Bool) ≃ (Fin (m ^ 3) → Bool × Bool) :=
    { toFun := fun x l => (x (l, 0), x (l, 1))
      invFun := fun y j => if j.2 = 0 then (y j.1).1 else (y j.1).2
      left_inv := by
        intro x; funext ⟨l, c⟩; fin_cases c <;> simp
      right_inv := by
        intro y; funext l; ext <;> simp }
  have h1 : ∀ x, prodLaw a x = ∏ l, pu l (e x l) := by
    intro x
    unfold prodLaw
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    simp [Fin.prod_univ_two, pu, e]
    ring
  have h2 : ∀ x ω, rotVec m δ ρ₀ r x ω = e.symm (fun l => ro l (e x l) (ω l)) := by
    intro x ω
    funext ⟨l, c⟩
    fin_cases c <;> simp [rotVec, ro, e]
  have h3 : ∀ v x, (∑ ω : Fin (m ^ 3) → RotRand r, if rotVec m δ ρ₀ r x ω = v then (1 : ℝ) else 0) =
      ∏ l, ∑ w : RotRand r, if ro l (e x l) w = e v l then (1 : ℝ) else 0 := by
    intro v x
    have : ∀ ω : Fin (m ^ 3) → RotRand r, (if rotVec m δ ρ₀ r x ω = v then (1 : ℝ) else 0) =
        ∏ l, if ro l (e x l) (ω l) = e v l then (1 : ℝ) else 0 := by
      intro ω
      rw [Finset.prod_boole, h2]
      have : (e.symm (fun l => ro l (e x l) (ω l)) = v) ↔ ∀ l, ro l (e x l) (ω l) = e v l := by
        rw [Equiv.symm_apply_eq, funext_iff]
      simp only [this, Finset.mem_univ, true_implies]
    simp_rw [this]
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  have h4 : ∀ (f : (CIdx m → Bool) → ℝ),
      (∑ x, prodLaw a x * ((∑ ω : Fin (m ^ 3) → RotRand r, f (rotVec m δ ρ₀ r x ω)) / W ^ (m ^ 3))) =
      ∑ v, f v * ∑ x, prodLaw a x * ((∑ ω : Fin (m ^ 3) → RotRand r, if rotVec m δ ρ₀ r x ω = v then (1 : ℝ) else 0) / W ^ (m ^ 3)) := by
    intro f
    have hs : ∀ x, (∑ ω : Fin (m ^ 3) → RotRand r, f (rotVec m δ ρ₀ r x ω)) =
        ∑ v, f v * ∑ ω : Fin (m ^ 3) → RotRand r, if rotVec m δ ρ₀ r x ω = v then (1 : ℝ) else 0 := by
      intro x
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      simp [mul_ite]
    have key : ∀ (p : (CIdx m → Bool) → ℝ) (C : (CIdx m → Bool) → (CIdx m → Bool) → ℝ) (Z : ℝ),
        ∑ x, p x * ((∑ v, f v * C x v) / Z) = ∑ v, f v * ∑ x, p x * (C x v / Z) := by
      intro p C Z
      simp_rw [Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x _ => ?_))
      ring
    simp_rw [hs]
    exact key _ _ _
  unfold expect rotAvg
  rw [h4 f]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  let K : Fin (m ^ 3) → Bool × Bool → ℝ := fun l u =>
    pu l u * ((∑ w : RotRand r, if ro l u w = e v l then (1 : ℝ) else 0) / W)
  have h5 : ∀ x, prodLaw a x * ((∑ ω : Fin (m ^ 3) → RotRand r,
      if rotVec m δ ρ₀ r x ω = v then (1 : ℝ) else 0) / W ^ (m ^ 3)) = ∏ l, K l (e x l) := by
    intro x
    rw [h1, h3]
    show _ = ∏ l, (pu l (e x l) * ((∑ w : RotRand r, if ro l (e x l) w = e v l then (1 : ℝ) else 0) / W))
    rw [Finset.prod_mul_distrib (f := fun l => pu l (e x l))
      (g := fun l => (∑ w : RotRand r, if ro l (e x l) w = e v l then (1 : ℝ) else 0) / W),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [h5]
  rw [Equiv.sum_comp e (fun y => ∏ l, K l (y l))]
  have h6 := Finset.prod_univ_sum (fun _ : Fin (m ^ 3) => (Finset.univ : Finset (Bool × Bool))) K
  rw [Fintype.piFinset_univ] at h6
  rw [← h6]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  simp only [K, qRot, pu, ro, Finset.sum_div]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rfl

end GwPaper.Yw
