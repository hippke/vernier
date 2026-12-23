-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Walsh

/-!
# ROABP basics: positions, independence, one-layer Walsh recursion (package `ROABPStep`)

For a well-formed ROABP:
* `pos` is injective and `pos (var t) = t` for `t < N`;
* `vfun v` depends only on the variables read at layers `≥ lay v`;
* one-layer Walsh recursion at a vertex `v` with `lay v < N` reading `i = var (lay v)`:
  `f̂_v(S) = ∑_{w ∈ next layer} α_{vw} f̂_w(S)` if `i ∉ S`, and `∑_w β_{vw} f̂_w(S \ {i})` if `i ∈ S`,
  with `α = (P(1) + P(-1))/2`, `β = (P(1) - P(-1))/2` for the edge polynomial `P = lab v w`;
* at the last layer `vfun v` is the constant `[v = snk]`.

Source: LOWER.md Cor. 2.2, proof ("on the cube each univariate label reduces to α + βX"; read-once).

Proof plan.
1. `pos_var`, `pos_injective`: unfold `ROABP.pos`, `Nat.find_eq_iff`, read-once part of `WF`;
   unread variables map to `N + equivFin i` (`Fintype.equivFin` injective), which is `≥ N`.
2. `vfun_indep`: induction on `k = N - lay v` (`ROABP.bwd`); edges go to the next layer (`WF`), and
   `eval` of `lab v w` at `sgn (x (var (lay v)))` agrees for `x, x'`.
3. Edge reduction on `±1`: `P.eval s = α + s β` for `s = sgn b` (case split on `b`).
   `vfun v x = ∑_w (α_{vw} + sgn(xᵢ) β_{vw}) vfun w x` (`bwd` succ case, `N - lay v = (N - lay w) + 1`
   for `lab v w ≠ 0`; other `w` have `lab v w = 0`, `Polynomial.eval_zero`).
4. Walsh of `g` and `χ_i g` when `g` does not depend on `xᵢ`: pair `x` with `Function.update x i (!x i)`
   (an involution on `ι → Bool`, `Equiv.sum_comp`), giving `f̂(S) = 0` if `i ∈ S` and `walsh (χ_i g) S = walsh g (S Δ {i})`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-! ### Helpers: signs, positions, backward sums -/

/-- `sgn b * sgn b = 1`. -/
private lemma roabp_sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

/-- `sgn (!b) = - sgn b`. -/
private lemma roabp_sgn_not (b : Bool) : sgn (!b) = - sgn b := by
  cases b <;> simp [sgn]

/-- Evaluation of a univariate polynomial at `sgn b`: `p(±1) = α ± β`. -/
private lemma roabp_eval_sgn (p : Polynomial ℝ) (b : Bool) :
    p.eval (sgn b) = (p.eval 1 + p.eval (-1)) / 2 + sgn b * ((p.eval 1 - p.eval (-1)) / 2) := by
  cases b <;> simp [sgn] <;> ring

/-- Unread variables have position `N + equivFin i`. -/
private lemma roabp_pos_unread (P : ROABP ι V) (i : ι) (h : ¬ ∃ t, t < P.N ∧ P.var t = i) :
    P.pos i = P.N + (Fintype.equivFin ι i : ℕ) := by
  unfold ROABP.pos
  rw [dif_neg h]

/-- Backward path sums depend only on the signs at layers `[lay v, lay v + k)`. -/
private lemma roabp_bwd_congr (P : ROABP ι V) (hP : P.WF) (k : ℕ) :
    ∀ (v : V) (y y' : ι → ℝ),
      (∀ t, P.lay v ≤ t → t < P.lay v + k → y (P.var t) = y' (P.var t)) →
      P.bwd y k v = P.bwd y' k v := by
  induction k with
  | zero =>
    intro v y y' _
    simp [ROABP.bwd]
  | succ k ih =>
    intro v y y' h
    simp only [ROABP.bwd]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hl : P.lab v w = 0
    · simp [hl]
    · obtain ⟨hv, hw⟩ := hP.2.2.1 v w hl
      rw [h (P.lay v) le_rfl (by omega)]
      rw [ih w y y' (fun t ht1 ht2 => h t (by omega) (by omega))]

/-- Recursion at a vertex of a layer below `N`, with the edge polynomials evaluated at `sgn (x i)`. -/
private lemma roabp_vfun_eq_sum (P : ROABP ι V) (hP : P.WF) (v : V) (hv : P.lay v < P.N)
    (x : ι → Bool) :
    P.vfun v x = ∑ w, (P.lab v w).eval (sgn (x (P.var (P.lay v)))) * P.vfun w x := by
  have hk : P.N - P.lay v = (P.N - P.lay v - 1) + 1 := by omega
  unfold ROABP.vfun
  rw [hk]
  simp only [ROABP.bwd]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hl : P.lab v w = 0
  · simp [hl]
  · have hw := (hP.2.2.1 v w hl).2
    have hkw : P.N - P.lay w = P.N - P.lay v - 1 := by omega
    rw [hkw]

/-! ### Helpers: Walsh coefficients -/

/-- Linearity of `walsh` in the function (sum). -/
private lemma roabp_wal_add (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => f x + g x) S = walsh f S + walsh g S := by
  simp only [walsh, GwExponent.Streaming.expect]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Linearity of `walsh` in the function (scalar). -/
private lemma roabp_wal_smul (c : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => c * f x) S = c * walsh f S := by
  simp only [walsh, GwExponent.Streaming.expect]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

/-- Linearity of `walsh` in the function (finite sum). -/
private lemma roabp_wal_sum {κ : Type*} (s : Finset κ) (g : κ → (ι → Bool) → ℝ) (S : Finset ι) :
    walsh (fun x => ∑ w ∈ s, g w x) S = ∑ w ∈ s, walsh (g w) S := by
  simp only [walsh, GwExponent.Streaming.expect, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Multiplying by a sign of coordinate `i` shifts the Walsh index: `S ↦ S \ {i}` or `S ∪ {i}`. -/
private lemma roabp_wal_mul_sgn (f : (ι → Bool) → ℝ) (i : ι) (S : Finset ι) :
    walsh (fun x => sgn (x i) * f x) S =
      if i ∈ S then walsh f (S.erase i) else walsh f (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    simp only [walsh, GwExponent.Streaming.expect]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hc : sgn (x i) * chi S x = chi (S.erase i) x := by
      have h : sgn (x i) * ∏ j ∈ S.erase i, sgn (x j) = ∏ j ∈ S, sgn (x j) :=
        Finset.mul_prod_erase S (fun j => sgn (x j)) hi
      unfold chi
      rw [← h, ← mul_assoc, roabp_sgn_sq, one_mul]
    linear_combination (GwExponent.Streaming.nullLaw x * f x) * hc
  · rw [if_neg hi]
    simp only [walsh, GwExponent.Streaming.expect]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hc : sgn (x i) * chi S x = chi (insert i S) x := by
      unfold chi
      rw [Finset.prod_insert hi]
    linear_combination (GwExponent.Streaming.nullLaw x * f x) * hc

/-- Flipping the sign of a coordinate `i` in the support of `S` changes the sign of `χ_S`. -/
private lemma roabp_chi_update (S : Finset ι) (i : ι) (hi : i ∈ S) (x : ι → Bool) :
    chi S (Function.update x i (!x i)) = - chi S x := by
  have hprod : ∏ j ∈ S.erase i, sgn (Function.update x i (!x i) j) = ∏ j ∈ S.erase i, sgn (x j) :=
    Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have h1 : sgn (Function.update x i (!x i) i) * ∏ j ∈ S.erase i, sgn (Function.update x i (!x i) j)
      = ∏ j ∈ S, sgn (Function.update x i (!x i) j) :=
    Finset.mul_prod_erase S (fun j => sgn (Function.update x i (!x i) j)) hi
  have h2 : sgn (x i) * ∏ j ∈ S.erase i, sgn (x j) = ∏ j ∈ S, sgn (x j) :=
    Finset.mul_prod_erase S (fun j => sgn (x j)) hi
  have hneg : sgn (Function.update x i (!x i) i) = - sgn (x i) := by
    rw [Function.update_self, roabp_sgn_not]
  unfold chi
  rw [← h1, ← h2, hprod, hneg]
  ring

/-- The fair law does not depend on the point. -/
private lemma roabp_nullLaw_const (y z : ι → Bool) : nullLaw y = nullLaw z := by
  simp [nullLaw, prodLaw]

/-- A function independent of coordinate `i` has vanishing Walsh coefficients at sets containing `i`. -/
theorem ROABP.walsh_eq_zero_of_indep (g : (ι → Bool) → ℝ) (i : ι)
    (hg : ∀ x b, g (Function.update x i b) = g x) (S : Finset ι) (hi : i ∈ S) : walsh g S = 0 := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x => Function.update x i (!x i)
      invFun := fun x => Function.update x i (!x i)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have key : ∑ x, nullLaw (Function.update x i (!x i)) *
        (g (Function.update x i (!x i)) * chi S (Function.update x i (!x i)))
      = ∑ x, nullLaw x * (g x * chi S x) :=
    Equiv.sum_comp e (fun x => nullLaw x * (g x * chi S x))
  have h2 : ∑ x, nullLaw (Function.update x i (!x i)) *
        (g (Function.update x i (!x i)) * chi S (Function.update x i (!x i)))
      = - ∑ x, nullLaw x * (g x * chi S x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [roabp_nullLaw_const (Function.update x i (!x i)) x, hg x (!x i), roabp_chi_update S i hi x]
    ring
  simp only [walsh, GwExponent.Streaming.expect]
  linarith

/-- The Walsh transform of the constant `1` is `[S = ∅]`. -/
private lemma roabp_walsh_one (S : Finset ι) :
    walsh (fun _ : ι → Bool => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    rw [if_pos rfl]
    simp only [walsh, GwExponent.Streaming.expect, chi, Finset.prod_empty, mul_one]
    have hnl : ∀ y : ι → Bool, nullLaw y = ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
      intro y
      simp [nullLaw, prodLaw, Finset.prod_const, Finset.card_univ]
    simp only [hnl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    field_simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [if_neg hS]
    exact ROABP.walsh_eq_zero_of_indep (fun _ : ι → Bool => (1 : ℝ)) j (fun _ _ => rfl) S hj

/-! ### The frozen package statements -/

theorem ROABP.pos_var (P : ROABP ι V) (hP : P.WF) (t : ℕ) (ht : t < P.N) : P.pos (P.var t) = t := by
  have hex : ∃ s, s < P.N ∧ P.var s = P.var t := ⟨t, ht, rfl⟩
  unfold ROABP.pos
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  exact hP.2.2.2 _ _ hs.1 ht hs.2

theorem ROABP.pos_injective (P : ROABP ι V) (hP : P.WF) : Function.Injective P.pos := by
  intro i j hij
  by_cases hi : ∃ t, t < P.N ∧ P.var t = i <;> by_cases hj : ∃ s, s < P.N ∧ P.var s = j
  · obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨s, hs, rfl⟩ := hj
    rw [ROABP.pos_var P hP t ht, ROABP.pos_var P hP s hs] at hij
    subst hij
    rfl
  · obtain ⟨t, ht, rfl⟩ := hi
    rw [ROABP.pos_var P hP t ht, roabp_pos_unread P j hj] at hij
    omega
  · obtain ⟨s, hs, rfl⟩ := hj
    rw [roabp_pos_unread P i hi, ROABP.pos_var P hP s hs] at hij
    omega
  · rw [roabp_pos_unread P i hi, roabp_pos_unread P j hj] at hij
    have h2 : (Fintype.equivFin ι i : ℕ) = (Fintype.equivFin ι j : ℕ) := by omega
    exact (Fintype.equivFin ι).injective (Fin.ext h2)

theorem ROABP.vfun_indep (P : ROABP ι V) (hP : P.WF) (v : V) (x x' : ι → Bool)
    (hx : ∀ t, P.lay v ≤ t → t < P.N → x (P.var t) = x' (P.var t)) : P.vfun v x = P.vfun v x' := by
  unfold ROABP.vfun
  refine roabp_bwd_congr P hP _ v _ _ (fun t h1 h2 => ?_)
  have ht : t < P.N := by omega
  show sgn (x (P.var t)) = sgn (x' (P.var t))
  rw [hx t h1 ht]

/-- A vertex `w` strictly after layer `lay v` does not see the variable read at `lay v`. -/
private lemma roabp_vfun_update (P : ROABP ι V) (hP : P.WF) (v w : V) (hv : P.lay v < P.N)
    (hlt : P.lay v < P.lay w) (x : ι → Bool) (b : Bool) :
    P.vfun w (Function.update x (P.var (P.lay v)) b) = P.vfun w x := by
  apply ROABP.vfun_indep P hP w
  intro t h1 h2
  have hne : P.var t ≠ P.var (P.lay v) := by
    intro h
    have := hP.2.2.2 t (P.lay v) h2 hv h
    omega
  exact Function.update_of_ne hne b x

theorem ROABP.walsh_vfun_step (P : ROABP ι V) (hP : P.WF) (v : V) (hv : P.lay v < P.N)
    (S : Finset ι) :
    walsh (P.vfun v) S =
      ∑ w ∈ univ.filter (fun w => P.lay w = P.lay v + 1),
        (if P.var (P.lay v) ∈ S then
          ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2 * walsh (P.vfun w) (S.erase (P.var (P.lay v)))
        else
          ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2 * walsh (P.vfun w) S) := by
  have hfun : P.vfun v = fun x => ∑ w ∈ univ.filter (fun w => P.lay w = P.lay v + 1),
      (P.lab v w).eval (sgn (x (P.var (P.lay v)))) * P.vfun w x := by
    funext x
    rw [roabp_vfun_eq_sum P hP v hv x]
    refine (Finset.sum_filter_of_ne ?_).symm
    intro w _ hne
    by_contra hp
    apply hne
    have hl : P.lab v w = 0 := by
      by_contra hl
      exact hp (hP.2.2.1 v w hl).2
    simp [hl]
  rw [hfun, roabp_wal_sum]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  have hlay : P.lay w = P.lay v + 1 := (Finset.mem_filter.1 hw).2
  have hind : ∀ x b, P.vfun w (Function.update x (P.var (P.lay v)) b) = P.vfun w x :=
    fun x b => roabp_vfun_update P hP v w hv (by omega) x b
  -- coefficient split: `λ(s) = α + β s` with `s = sgn (x_i)`
  have hsplit : ∀ x, (P.lab v w).eval (sgn (x (P.var (P.lay v)))) * P.vfun w x =
      ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2 * P.vfun w x
        + ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2 * (sgn (x (P.var (P.lay v))) * P.vfun w x) := by
    intro x
    rw [roabp_eval_sgn]
    ring
  have hfun2 : (fun x => (P.lab v w).eval (sgn (x (P.var (P.lay v)))) * P.vfun w x) =
      (fun x => ((P.lab v w).eval 1 + (P.lab v w).eval (-1)) / 2 * P.vfun w x
        + ((P.lab v w).eval 1 - (P.lab v w).eval (-1)) / 2 * (sgn (x (P.var (P.lay v))) * P.vfun w x)) :=
    funext hsplit
  rw [hfun2, roabp_wal_add, roabp_wal_smul, roabp_wal_smul, roabp_wal_mul_sgn]
  by_cases hi : P.var (P.lay v) ∈ S
  · simp only [if_pos hi]
    rw [ROABP.walsh_eq_zero_of_indep (P.vfun w) (P.var (P.lay v)) hind S hi]
    ring
  · simp only [if_neg hi]
    rw [ROABP.walsh_eq_zero_of_indep (P.vfun w) (P.var (P.lay v)) hind
      (insert (P.var (P.lay v)) S) (Finset.mem_insert_self _ S)]
    ring

theorem ROABP.walsh_vfun_last (P : ROABP ι V) (v : V) (hv : P.N ≤ P.lay v) (S : Finset ι) :
    walsh (P.vfun v) S = if v = P.snk ∧ S = ∅ then 1 else 0 := by
  have hfun : P.vfun v = fun _ : ι → Bool => (if v = P.snk then (1 : ℝ) else 0) := by
    funext x
    unfold ROABP.vfun
    rw [show P.N - P.lay v = 0 by omega]
    simp [ROABP.bwd]
  rw [hfun]
  by_cases hv' : v = P.snk
  · simp [hv', roabp_walsh_one]
  · simp [hv', walsh, GwExponent.Streaming.expect]

end GwExponent.Algebra
