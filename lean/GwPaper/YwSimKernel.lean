-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YwDefs

/-!
# Yw: the simulation map induces the product law `qS` (package)

For thresholds `τ_i ≤ 2^r`: one sample with sign `u` gives the record `(s, k)` with probability
`(if s = u then τ/2^r else 1 - τ/2^r)/2^B`, `τ = τ(top_t k)` (`yw_simOne_count`); averaging the signs over the
product sign law with means `a` gives exactly the product law `∏ⱼ qS B t g (aⱼ)` with `g i = 2 τ_i/2^r - 1`
(`yw_simAvg_law`). No approximation.

Proof plan.
* `yw_simOne_count`: the fibre of `simOne` over `(s, k)` is `{(k, U) : [U < τ] = [s = u]}`; its size is `τ` or
  `2^r - τ` (`Fin.card_filter_lt` / `Finset.card_range`-type count of `{U : Fin (2^r) | U < τ}` with `τ ≤ 2^r`;
  `Finset.card_filter`, `Fintype.card_fin`); divide.
* `yw_simAvg_law`: unfold `expect`, `simAvg`, `prodLaw`. Reindex the sum over `ω` by the record
  `d j = simOne .. (x j) (ω j)`: `∑ ω F(ω) = ∑_d (#fibre) F` per coordinate, i.e. `Finset.sum_fiberwise`
  with `Fintype.prod_sum` (product of independent coordinates: `∑_ω ∏ⱼ φⱼ(ωⱼ) = ∏ⱼ ∑_{ωⱼ} φⱼ(ωⱼ)`),
  giving `simAvg f x = ∑_d f(trunc ∘ d) ∏ⱼ kS(xⱼ)(dⱼ)` with `kS` from `yw_simOne_count`. Then swap the sums
  over `x` and `d` (`Finset.sum_comm`) and use `Fintype.prod_sum` again:
  `∑_x ∏ⱼ (1 + aⱼ sgn xⱼ)/2 · kS(xⱼ)(dⱼ) = ∏ⱼ ∑_u (1 + aⱼ sgn u)/2 · kS(u)(dⱼ)`; the one-coordinate identity
  `∑_u (1 + a sgn u)/2 · kS(u)(s,k) = qS B t g a (s,k)` is `Fintype.sum_bool`, `sgn`, `ring` (with
  `τ/2^r = (1 + g)/2`).
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma yws_cnt (r τ : ℕ) (hτ : τ ≤ 2 ^ r) (u s : Bool) :
    ((Finset.univ.filter (fun U : Fin (2 ^ r) => (if U.val < τ then u else !u) = s)).card : ℝ) =
      if s = u then (τ : ℝ) else 2 ^ r - τ := by
  have h1 : (Finset.univ.filter (fun U : Fin (2 ^ r) => U.val < τ)).card = τ := by
    have := @Fin.card_filter_val_lt (2 ^ r) τ
    simpa [min_eq_right hτ] using this
  have h2 : (Finset.univ.filter (fun U : Fin (2 ^ r) => ¬ U.val < τ)).card = 2 ^ r - τ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ r)))) (fun U : Fin (2 ^ r) => U.val < τ)
    rw [Finset.card_univ, Fintype.card_fin, h1] at this
    omega
  by_cases hsu : s = u
  · subst hsu
    simp only [ite_true]
    have : (Finset.univ.filter (fun U : Fin (2 ^ r) => (if U.val < τ then s else !s) = s)) =
        Finset.univ.filter (fun U : Fin (2 ^ r) => U.val < τ) := by
      ext U; by_cases h : U.val < τ <;> simp [h]
    rw [this, h1]
  · rw [if_neg hsu]
    have : (Finset.univ.filter (fun U : Fin (2 ^ r) => (if U.val < τ then u else !u) = s)) =
        Finset.univ.filter (fun U : Fin (2 ^ r) => ¬ U.val < τ) := by
      ext U
      by_cases h : U.val < τ
      · simp [h, Ne.symm hsu]
      · cases u <;> cases s <;> simp_all
    rw [this, h2, Nat.cast_sub hτ]; push_cast; ring


theorem yw_simOne_count (B t r : ℕ) (tau : ℕ → ℕ) (htau : ∀ i, tau i ≤ 2 ^ r) (u : Bool)
    (d : Bool × Fin (2 ^ B)) :
    ((Finset.univ.filter (fun KU : Fin (2 ^ B) × Fin (2 ^ r) => simOne B t r tau u KU = d)).card : ℝ) /
        (2 ^ B * 2 ^ r) =
      (if d.1 = u then (tau (topBits B t d.2.val) : ℝ) / 2 ^ r
        else 1 - (tau (topBits B t d.2.val) : ℝ) / 2 ^ r) / 2 ^ B := by
  have hset : (Finset.univ.filter (fun KU : Fin (2 ^ B) × Fin (2 ^ r) => simOne B t r tau u KU = d)) =
      ({d.2} : Finset (Fin (2 ^ B))) ×ˢ
        (Finset.univ.filter (fun U : Fin (2 ^ r) =>
          (if U.val < tau (topBits B t d.2.val) then u else !u) = d.1)) := by
    ext ⟨K, U⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton,
      simOne, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      subst h2
      exact ⟨rfl, h1⟩
    · rintro ⟨h2, h1⟩
      subst h2
      exact ⟨h1, rfl⟩
  rw [hset, Finset.card_product, Finset.card_singleton, one_mul]
  have := yws_cnt r (tau (topBits B t d.2.val)) (htau _) u d.1
  rw [this]
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ B ≠ 0 := by positivity
  split_ifs <;> field_simp

private lemma yws_sum_map {ι S D : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype D]
    [DecidableEq D] (h : ι → S → D) (F : (ι → D) → ℝ) :
    ∑ ω : ι → S, F (fun j => h j (ω j)) =
      ∑ d : ι → D, F d * ∏ j, ((Finset.univ.filter (fun s => h j s = d j)).card : ℝ) := by
  have h1 : ∀ ω : ι → S, F (fun j => h j (ω j)) =
      ∑ d : ι → D, if (fun j => h j (ω j)) = d then F d else 0 := by
    intro ω; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have h2 : ∀ ω : ι → S, (if (fun j => h j (ω j)) = d then F d else 0) =
      F d * ∏ j, (if h j (ω j) = d j then (1 : ℝ) else 0) := by
    intro ω
    rw [Finset.prod_boole]
    by_cases hh : (fun j => h j (ω j)) = d
    · have : ∀ i ∈ Finset.univ, h i (ω i) = d i := fun i _ => congrFun hh i
      rw [if_pos hh, if_pos this, mul_one]
    · have : ¬ ∀ i ∈ Finset.univ, h i (ω i) = d i := fun hall => hh (funext fun i => hall i (Finset.mem_univ i))
      rw [if_neg hh, if_neg this, mul_zero]
  simp_rw [h2]
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset S))
    (fun j (s : S) => if h j s = d j then (1 : ℝ) else 0)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Finset.sum_boole]

theorem yw_simAvg_law (m b B t r : ℕ) (tau : ℕ → ℕ) (htau : ∀ i, tau i ≤ 2 ^ r) (a : CIdx m → ℝ)
    (f : (CIdx m → Bool × Fin (2 ^ b)) → ℝ) :
    expect (prodLaw a) (simAvg m b B t r tau f) =
      ∑ d : CIdx m → Bool × Fin (2 ^ B), f (fun j => truncRec B b (d j)) *
        ∏ j, qS B t (fun i => 2 * (tau i : ℝ) / 2 ^ r - 1) (a j) (d j) := by
  set F : (CIdx m → Bool × Fin (2 ^ B)) → ℝ := fun d => f (fun j => truncRec B b (d j)) with hF
  have hM : ((2 : ℝ) ^ B * 2 ^ r) ^ (2 * m ^ 3) = ∏ _j : CIdx m, ((2 : ℝ) ^ B * 2 ^ r) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring_nf
  have hMpos : ((2 : ℝ) ^ B * 2 ^ r) ≠ 0 := by positivity
  have hA : ∀ x : CIdx m → Bool, simAvg m b B t r tau f x =
      ∑ d : CIdx m → Bool × Fin (2 ^ B), F d * ∏ j, (((Finset.univ.filter
        (fun KU : Fin (2 ^ B) × Fin (2 ^ r) => simOne B t r tau (x j) KU = d j)).card : ℝ) /
          ((2 : ℝ) ^ B * 2 ^ r)) := by
    intro x
    unfold simAvg
    have := yws_sum_map (fun j (KU : Fin (2 ^ B) × Fin (2 ^ r)) => simOne B t r tau (x j) KU) F
    rw [hF] at this
    simp only [] at this
    rw [this, hM, Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.prod_div_distrib, mul_div_assoc]
  have hK : ∀ (x : CIdx m → Bool) (d : CIdx m → Bool × Fin (2 ^ B)), 
      ∏ j, (((Finset.univ.filter
        (fun KU : Fin (2 ^ B) × Fin (2 ^ r) => simOne B t r tau (x j) KU = d j)).card : ℝ) /
          ((2 : ℝ) ^ B * 2 ^ r)) =
      ∏ j, ((if (d j).1 = x j then (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r
        else 1 - (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r) / 2 ^ B) := by
    intro x d
    exact Finset.prod_congr rfl (fun j _ => yw_simOne_count B t r tau htau (x j) (d j))
  unfold expect
  simp_rw [hA, hK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have hx : ∀ x : CIdx m → Bool, prodLaw a x * (F d * ∏ j,
      ((if (d j).1 = x j then (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r
        else 1 - (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r) / 2 ^ B)) =
      F d * ∏ j, ((1 + a j * sgn (x j)) / 2 * ((if (d j).1 = x j then (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r
        else 1 - (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r) / 2 ^ B)) := by
    intro x
    unfold prodLaw
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hx]
  rw [← Finset.mul_sum]
  congr 1
  have := Finset.prod_univ_sum (fun _ : CIdx m => (Finset.univ : Finset Bool))
    (fun j (u : Bool) => (1 + a j * sgn u) / 2 * ((if (d j).1 = u then (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r
        else 1 - (tau (topBits B t (d j).2.val) : ℝ) / 2 ^ r) / 2 ^ B))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool]
  unfold qS sgn
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  cases hd : (d j).1 <;> simp <;> field_simp <;> ring

end GwPaper.Yw
