-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetDefs

/-!
# The universal ROABP computes its cube function (package `DetROABPEval`)

* `univ_bwd`: for `k ≥ 1`, a layer `t` with `t + k = N` and `p` canonical at `t`:
  `bwd (sgn ∘ x) k (t, p) = f (merge)`, `merge i = p i` if `i` is read before `t`, else `x i`.
* `univROABP_cubeFun`: `(univROABP f i0).cubeFun = f`.
Checked by literal simulation for `N ≤ 3`: `det_numerics/out_test_univ_roabp.txt`.

Source: brief of part Det, item 2 (b).

Notation: `N = card ι`, `e = Fintype.equivFin ι`, `y = fun i => sgn (x i)`, `vt = univVar i0 t = e.symm t` (`t < N`).

Proof plan (`univ_bwd`, induction on `k`, generalising `t` and `p`).
* `k = 0`: excluded by `1 ≤ k`. Write `k = k' + 1`; `ROABP.bwd` unfolds to
  `∑_w lab (t,p) w (y vt) * bwd y k' w` (`ROABP.bwd`, the layer of `(t,p)` is `t`, `var = univVar i0`).
* Case `k' = 0` (`t + 1 = N`): `bwd y 0 w = if w = snk then 1 else 0`; `Finset.sum_eq_single snk` (other terms vanish
  by the indicator); `lab (t,p) snk` is the last-layer branch of `univLab` (`h1 : canon ∧ t + 1 = N`, `¬ N < N`,
  `snk.2 = fun _ => false`) so the value is `f(update p vt true)/2 (1 + y vt) + f(update p vt false)/2 (1 - y vt)`
  (`Polynomial.eval_add`, `eval_mul`, `eval_C`, `eval_X`, `eval_one`, `eval_sub`). Case on `x vt`
  (`sgn`, `norm_num`): it equals `f (update p vt (x vt))`. Finally `update p vt (x vt) = merge` (`funext i`; if `i = vt`
  then `e i = t`, not `< t`, value `x vt`; if `e i < t` then `i ≠ vt` and the value is `p i`; if `e i > t`, i.e. `e i ≥ N`:
  impossible, `Fin.is_lt`) (`Function.update_apply`, `Equiv.apply_symm_apply`, `omega`).
* Case `k' ≥ 1` (`t + 1 < N`): only `w₁ = (t+1, update p vt true)` and `w₀ = (t+1, update p vt false)` have nonzero
  labels (`Finset.sum_eq_add` / `Finset.sum_subset` on `{w₀, w₁}`, `w₀ ≠ w₁` since they differ at `vt`); labels
  evaluate to `(1 ± y vt)/2`; both `w_b` are canonical at `t + 1` (`univCanon`: positions `≥ t+1` are not `vt` and `p`
  is `false` there); the induction hypothesis gives `f(merge_{t+1}(update p vt b))`; case on `x vt` as above;
  `merge_{t+1}(update p vt (x vt)) = merge_t p` (`funext`, same case split on `e i` vs `t`).
* `univROABP_cubeFun`: `funext x`; `ROABP.cubeFun`, `ROABP.vfun`: `bwd y (N - 0) (0, false)`; `N ≥ 1` from
  `Fintype.card_pos` (`⟨i0⟩`); apply `univ_bwd` with `t = 0`, `k = N` (canonical: `p = false`); `merge = x`
  (nothing is read before `0`: `Nat.not_lt_zero`).
-/

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The variable read at layer `t < card ι` is `(equivFin ι).symm ⟨t, h⟩`. -/
private theorem univVar_eq (i0 : ι) {t : ℕ} (h : t < Fintype.card ι) :
    univVar i0 t = (Fintype.equivFin ι).symm ⟨t, h⟩ := by
  unfold univVar
  rw [dif_pos h]

/-- Setting the variable `vt` read at position `t` keeps `p` canonical at `t + 1`, as `p` is `false` after `t`. -/
private theorem univCanon_update_succ {t : ℕ} {p : ι → Bool} (vt : ι)
    (he : ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) = t) (hp : univCanon t p) (b : Bool) :
    univCanon (t + 1) (Function.update p vt b) := by
  intro i hi
  by_cases hiv : i = vt
  · rw [hiv, he] at hi
    omega
  · rw [Function.update_of_ne hiv]
    exact hp i (Nat.le_trans (Nat.le_succ t) hi)

/-- The two bits of `vt` give distinct points. -/
private theorem update_true_ne_false (p : ι → Bool) (vt : ι) :
    Function.update p vt true ≠ Function.update p vt false := by
  intro h
  have := congrFun h vt
  simp at this

/-- Edge label into the sink from the last layer. -/
private theorem univLab_last (f : (ι → Bool) → ℝ) (i0 : ι) (t : Fin (Fintype.card ι + 1)) (p : ι → Bool)
    (hp : univCanon (t : ℕ) p) (hs : (t : ℕ) + 1 = Fintype.card ι) :
    (univROABP f i0).lab (t, p) (univROABP f i0).snk =
      Polynomial.C (f (Function.update p (univVar i0 (t : ℕ)) true) / 2) * (1 + Polynomial.X) +
        Polynomial.C (f (Function.update p (univVar i0 (t : ℕ)) false) / 2) * (1 - Polynomial.X) := by
  show univLab f i0 (t, p) (Fin.last _, fun _ => false) = _
  unfold univLab
  dsimp only
  rw [if_pos ⟨hp, by simp [hs]⟩, if_neg (by simp), if_pos rfl]

/-- Edge labels from `(t, p)` to the two successors `(t+1, update p vt b)`, when `t + 1 < N`. -/
private theorem univLab_succ_true (f : (ι → Bool) → ℝ) (i0 : ι) (t : Fin (Fintype.card ι + 1)) (p : ι → Bool)
    (t' : Fin (Fintype.card ι + 1)) (ht' : (t' : ℕ) = (t : ℕ) + 1) (hp : univCanon (t : ℕ) p)
    (hlt : (t' : ℕ) < Fintype.card ι) :
    (univROABP f i0).lab (t, p) (t', Function.update p (univVar i0 (t : ℕ)) true) =
      Polynomial.C ((1 : ℝ) / 2) + Polynomial.C ((1 : ℝ) / 2) * Polynomial.X := by
  show univLab f i0 (t, p) (t', _) = _
  unfold univLab
  dsimp only
  rw [if_pos ⟨hp, ht'.symm⟩, if_pos hlt, if_pos rfl]

private theorem univLab_succ_false (f : (ι → Bool) → ℝ) (i0 : ι) (t : Fin (Fintype.card ι + 1)) (p : ι → Bool)
    (t' : Fin (Fintype.card ι + 1)) (ht' : (t' : ℕ) = (t : ℕ) + 1) (hp : univCanon (t : ℕ) p)
    (hlt : (t' : ℕ) < Fintype.card ι) :
    (univROABP f i0).lab (t, p) (t', Function.update p (univVar i0 (t : ℕ)) false) =
      Polynomial.C ((1 : ℝ) / 2) - Polynomial.C ((1 : ℝ) / 2) * Polynomial.X := by
  show univLab f i0 (t, p) (t', _) = _
  unfold univLab
  dsimp only
  rw [if_pos ⟨hp, ht'.symm⟩, if_pos hlt, if_neg (update_true_ne_false p _).symm, if_pos rfl]

/-- Two-point evaluation of the layer sum (the algebra behind the induction step). -/
private theorem two_point_comb (F : Bool → ℝ) (c : Bool) :
    (Polynomial.C ((1 : ℝ) / 2) + Polynomial.C ((1 : ℝ) / 2) * Polynomial.X).eval (sgn c) * F true +
      (Polynomial.C ((1 : ℝ) / 2) - Polynomial.C ((1 : ℝ) / 2) * Polynomial.X).eval (sgn c) * F false = F c := by
  cases c <;> simp [sgn] <;> ring

/-- Main induction: the backward sum of `k + 1` steps from a canonical layer `t` with `t + (k + 1) = N`. -/
private theorem univ_bwd_aux (f : (ι → Bool) → ℝ) (i0 : ι) (x : ι → Bool) (k : ℕ) :
    ∀ (t : Fin (Fintype.card ι + 1)) (p : ι → Bool), (t : ℕ) + (k + 1) = Fintype.card ι →
      univCanon (t : ℕ) p →
      (univROABP f i0).bwd (fun i => sgn (x i)) (k + 1) (t, p) =
        f (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) then p i else x i) := by
  induction k with
  | zero =>
    intro t p htk hp
    have h : (t : ℕ) < Fintype.card ι := by omega
    obtain ⟨vt, hvt⟩ : ∃ vt : ι, vt = (Fintype.equivFin ι).symm ⟨t, h⟩ := ⟨_, rfl⟩
    have hvar : univVar i0 (t : ℕ) = vt := by rw [univVar_eq i0 h, hvt]
    have he : ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) = t := by
      rw [hvt, Equiv.apply_symm_apply]
    have hv : (univROABP f i0).var ((univROABP f i0).lay (t, p)) = vt := hvar
    simp only [ROABP.bwd]
    rw [Fintype.sum_eq_single (univROABP f i0).snk (fun w hw => by simp [hw])]
    rw [if_pos rfl, mul_one, univLab_last f i0 t p hp (by omega), hvar, hv]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hm : (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) then p i else x i) =
        Function.update p vt (x vt) := by
      funext i
      by_cases hiv : i = vt
      · rw [hiv, Function.update_self, if_neg (show ¬ ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) by omega)]
      · rw [Function.update_of_ne hiv]
        have hne : ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) ≠ t := by
          intro heq
          apply hiv
          apply (Fintype.equivFin ι).injective
          apply Fin.ext
          rw [he]
          exact heq
        rw [if_pos (show ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) by
          have := (Fintype.equivFin ι i).isLt
          omega)]
    rw [hm]
    cases x vt <;> simp [sgn] <;> ring
  | succ k ih =>
    intro t p htk hp
    have h : (t : ℕ) < Fintype.card ι := by omega
    obtain ⟨vt, hvt⟩ : ∃ vt : ι, vt = (Fintype.equivFin ι).symm ⟨t, h⟩ := ⟨_, rfl⟩
    have hvar : univVar i0 (t : ℕ) = vt := by rw [univVar_eq i0 h, hvt]
    have he : ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) = t := by
      rw [hvt, Equiv.apply_symm_apply]
    obtain ⟨t', ht'⟩ : ∃ t' : Fin (Fintype.card ι + 1), (t' : ℕ) = (t : ℕ) + 1 :=
      ⟨⟨(t : ℕ) + 1, by omega⟩, rfl⟩
    have hlt : (t' : ℕ) < Fintype.card ι := by omega
    have hne : ((t', Function.update p vt true) : UnivV ι) ≠ (t', Function.update p vt false) := by
      intro heq
      exact update_true_ne_false p vt (Prod.mk.inj heq).2
    have hv : (univROABP f i0).var ((univROABP f i0).lay (t, p)) = vt := hvar
    rw [ROABP.bwd]
    dsimp only
    rw [Fintype.sum_eq_add _ _ hne]
    · have I1 := ih t' (Function.update p vt true) (by omega)
        (by rw [ht']; exact univCanon_update_succ vt he hp true)
      have I0 := ih t' (Function.update p vt false) (by omega)
        (by rw [ht']; exact univCanon_update_succ vt he hp false)
      have L1 := univLab_succ_true f i0 t p t' ht' hp hlt
      have L0 := univLab_succ_false f i0 t p t' ht' hp hlt
      rw [hvar] at L1 L0
      rw [L1, L0, hv, I1, I0, ht']
      have hM : (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) + 1 then
          Function.update p vt (x vt) i else x i) =
          (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) then p i else x i) := by
        funext i
        by_cases hiv : i = vt
        · rw [hiv, Function.update_self,
            if_pos (show ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) + 1 by omega),
            if_neg (show ¬ ((Fintype.equivFin ι vt : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) by omega)]
        · rw [Function.update_of_ne hiv]
          have hne' : ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) ≠ (t : ℕ) := by
            intro heq
            apply hiv
            apply (Fintype.equivFin ι).injective
            apply Fin.ext
            rw [he]
            exact heq
          by_cases hlt' : ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ)
          · rw [if_pos (show ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) + 1 by omega),
              if_pos hlt']
          · rw [if_neg (show ¬ ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) + 1 by omega),
              if_neg hlt']
      have hc := two_point_comb (fun b => f (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) <
        (t : ℕ) + 1 then Function.update p vt b i else x i)) (x vt)
      beta_reduce at hc
      rw [hM] at hc
      exact hc
    · intro w hw
      have hlab0 : (univROABP f i0).lab (t, p) w = 0 := by
        show univLab f i0 (t, p) w = 0
        unfold univLab
        dsimp only
        by_cases hA : univCanon (t : ℕ) p ∧ (t : ℕ) + 1 = (w.1 : ℕ)
        · have hw1 : w.1 = t' := Fin.ext (by rw [ht']; exact hA.2.symm)
          have hw2 : w.2 ≠ Function.update p vt true := fun h2 => hw.1 (Prod.ext hw1 h2)
          have hw3 : w.2 ≠ Function.update p vt false := fun h2 => hw.2 (Prod.ext hw1 h2)
          rw [if_pos hA, if_pos (show (w.1 : ℕ) < Fintype.card ι by rw [hw1]; exact hlt), hvar,
            if_neg hw2, if_neg hw3]
        · rw [if_neg hA]
      rw [hlab0, Polynomial.eval_zero, zero_mul]

theorem univ_bwd (f : (ι → Bool) → ℝ) (i0 : ι) (x : ι → Bool) (k : ℕ) (hk : 1 ≤ k)
    (t : Fin (Fintype.card ι + 1)) (p : ι → Bool) (htk : (t : ℕ) + k = Fintype.card ι)
    (hp : univCanon (t : ℕ) p) :
    (univROABP f i0).bwd (fun i => sgn (x i)) k (t, p) =
      f (fun i => if ((Fintype.equivFin ι i : Fin (Fintype.card ι)) : ℕ) < (t : ℕ) then p i else x i) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact univ_bwd_aux f i0 x k' t p htk hp

theorem univROABP_cubeFun (f : (ι → Bool) → ℝ) (i0 : ι) : (univROABP f i0).cubeFun = f := by
  funext x
  have : Nonempty ι := ⟨i0⟩
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h := univ_bwd f i0 x (Fintype.card ι) hN 0 (fun _ => false) (by simp) (fun _ _ => rfl)
  show (univROABP f i0).bwd (fun i => sgn (x i)) (Fintype.card ι - 0) (0, fun _ => false) = f x
  rw [Nat.sub_zero, h]
  congr 1

end GwExponent.Algebra
