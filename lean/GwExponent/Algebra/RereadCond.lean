-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RereadOBasic
import GwExponent.Streaming.BlockKL

/-!
# Conditioning on a block of fair coordinates (package `RereadCond`)

Source: REREAD.md Thm 2, Step 2: "Under P_0 and every P_θ^C the block X_C is uniform and independent of X_{-C}. So the
advantage against E_θ P_θ^C is the average over c of the advantage of M_c (M with X_C = c hard-wired); fix c with
advantage ≥ 3Δ/4."

Statements (`ν`, `μ θ` vanish on `C`; `c` ranges over all of `ι → Bool`, only its values on `C` matter, weights
`nullLaw c`).
* `expect_merge`: `expect (prodLaw ν) f = ∑ c, nullLaw c * expect (prodLaw ν) (fun x => f (merge C c x))`.
* `mixExpect_merge`: the same for `mixExpect μ`.
* `oGap_hardwire_avg`: `oGap μ O = ∑ c, nullLaw c * oGap μ (O.hardwire C c)` (also for the null: `ν = 0`).
* `exists_hardwire_gap`: `∃ c, oGap μ O ≤ oGap μ (O.hardwire C c)`.

Proof plan.
* `expect_merge`: write the right side as a double sum `∑ c ∑ x nullLaw c * prodLaw ν x * f (merge C c x)`
  (`Finset.mul_sum`). The map `e (c, x) = (merge C c x, merge C x c)` is an involution of `(ι → Bool) × (ι → Bool)`
  (check pointwise with `merge`, `split_ifs`); use `Fintype.sum_equiv` (or `Equiv.sum_comp` with
  `Function.Involutive.toPerm`) on `Fintype.sum_prod_type'`. Pointwise: `nullLaw c = nullLaw (merge C x c)`
  (`BKA`/`BlockKL.nullLaw_apply`: constant `(1/2)^|ι|`), and `prodLaw ν x = prodLaw ν (merge C c x)`: factors with
  `j ∉ C` agree (`merge` gives `x j`), factors with `j ∈ C` are `(1 + 0 · sgn _)/2 = 1/2` on both sides
  (`Finset.prod_congr`, `hν`). After the change of variables the sum is `∑ u ∑ v nullLaw v * prodLaw ν u * f u`
  `= expect (prodLaw ν) f * ∑ v nullLaw v = expect (prodLaw ν) f` (`BlockKL.nullLaw_sum`).
* `mixExpect_merge`: `expect_merge` for each `θ`, `Finset.sum_comm`, `Finset.sum_div`, `Finset.mul_sum`.
* `oGap_hardwire_avg`: unfold `oGap`; `acc_hardwire` (RereadOBasic) turns `(O.hardwire C c).acc x` into
  `O.acc (merge C c x)`; apply `mixExpect_merge` (hypothesis) and `expect_merge` with `ν = 0` (`nullLaw` is
  `prodLaw 0`); `Finset.sum_sub_distrib`, `Finset.mul_sub`.
* `exists_hardwire_gap`: weights `nullLaw c > 0` sum to `1`; if every `oGap μ (O.hardwire C c) < oGap μ O` then the
  average is `< oGap μ O` (`Finset.sum_lt_sum_of_nonempty`), contradiction (as in `Streaming.streaming_bound_seeded`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Overwriting the bits on `C` by `c` (with `c` arbitrary) is an involution on pairs `(c, x)` after
swapping the two arguments on `C`: `(c, x) ↦ (merge C c x, merge C x c)`. -/
private lemma merge_swap_involutive (C : Finset ι) (p : (ι → Bool) × (ι → Bool)) :
    (OMachine.merge C (OMachine.merge C p.1 p.2) (OMachine.merge C p.2 p.1),
      OMachine.merge C (OMachine.merge C p.2 p.1) (OMachine.merge C p.1 p.2)) = p := by
  obtain ⟨c, x⟩ := p
  refine Prod.ext ?_ ?_ <;> funext j <;> by_cases hj : j ∈ C <;>
    simp [OMachine.merge, hj]

/-- Fixing the bits on `C` by `c` does not change the product law `prodLaw ν` when `ν` vanishes on `C`. -/
private lemma prodLaw_merge (C : Finset ι) (ν : ι → ℝ) (hν : ∀ j ∈ C, ν j = 0) (c x : ι → Bool) :
    prodLaw ν (OMachine.merge C c x) = prodLaw ν x := by
  unfold prodLaw
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hj : j ∈ C
  · simp [OMachine.merge, hj, hν j hj]
  · simp [OMachine.merge, hj]

theorem expect_merge (C : Finset ι) (ν : ι → ℝ) (hν : ∀ j ∈ C, ν j = 0) (f : (ι → Bool) → ℝ) :
    expect (prodLaw ν) f =
      ∑ c : ι → Bool, nullLaw c * expect (prodLaw ν) (fun x => f (OMachine.merge C c x)) := by
  -- The swap `(c, x) ↦ (merge C c x, merge C x c)` is a bijection of pairs.
  have hswap : Function.Bijective
      (fun p : (ι → Bool) × (ι → Bool) =>
        (OMachine.merge C p.1 p.2, OMachine.merge C p.2 p.1)) :=
    Function.Involutive.bijective (f := fun p : (ι → Bool) × (ι → Bool) =>
      (OMachine.merge C p.1 p.2, OMachine.merge C p.2 p.1))
      (fun p => merge_swap_involutive C p)
  -- Under the swap the summand is unchanged (`nullLaw` is constant, `prodLaw ν` ignores `C`).
  have key : ∑ p : (ι → Bool) × (ι → Bool), nullLaw p.1 * (prodLaw ν p.2 * f (OMachine.merge C p.1 p.2))
      = ∑ p : (ι → Bool) × (ι → Bool), nullLaw p.2 * (prodLaw ν p.1 * f p.1) := by
    refine Fintype.sum_bijective _ hswap _ _ (fun p => ?_)
    simp only [BKA.nullLaw_apply]
    rw [prodLaw_merge C ν hν]
  -- The right-hand side of the lemma as a sum over pairs.
  have hR : GwExponent.Streaming.expect (prodLaw ν) f
      = ∑ u : ι → Bool, ∑ v : ι → Bool, nullLaw v * (prodLaw ν u * f u) := by
    unfold GwExponent.Streaming.expect
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_mul, BKA.nullLaw_sum, one_mul]
  rw [hR, ← Fintype.sum_prod_type', ← key, Fintype.sum_prod_type]
  unfold GwExponent.Streaming.expect
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]

theorem mixExpect_merge {Θ : Type*} [Fintype Θ] (C : Finset ι) (μ : Θ → ι → ℝ)
    (hμ : ∀ θ, ∀ j ∈ C, μ θ j = 0) (f : (ι → Bool) → ℝ) :
    mixExpect μ f =
      ∑ c : ι → Bool, nullLaw c * mixExpect μ (fun x => f (OMachine.merge C c x)) := by
  -- Apply `expect_merge` to each label and average over the labels.
  have h : ∀ θ, GwExponent.Streaming.expect (prodLaw (μ θ)) f =
      ∑ c : ι → Bool, nullLaw c * GwExponent.Streaming.expect (prodLaw (μ θ))
        (fun x => f (OMachine.merge C c x)) :=
    fun θ => expect_merge C (μ θ) (hμ θ) f
  unfold GwExponent.Streaming.mixExpect
  rw [Finset.sum_congr rfl (fun θ _ => h θ), Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum, mul_div_assoc]

theorem oGap_hardwire_avg {Θ St : Type*} [Fintype Θ] (C : Finset ι) (μ : Θ → ι → ℝ)
    (hμ : ∀ θ, ∀ j ∈ C, μ θ j = 0) (O : OMachine ι St) :
    oGap μ O = ∑ c : ι → Bool, nullLaw c * oGap μ (O.hardwire C c) := by
  -- Pointwise, the accept indicator of the hard-wired machine is that of `O` on the merged input.
  have hfun : ∀ c : ι → Bool, (O.hardwire C c).acc = fun x => O.acc (OMachine.merge C c x) :=
    fun c => funext (fun x => OMachine.acc_hardwire C c O x)
  have h1 := mixExpect_merge C μ hμ O.acc
  have h0 : GwExponent.Streaming.expect nullLaw O.acc =
      ∑ c : ι → Bool, nullLaw c * GwExponent.Streaming.expect nullLaw
        (fun x => O.acc (OMachine.merge C c x)) :=
    expect_merge C (fun _ => 0) (fun _ _ => rfl) O.acc
  unfold oGap
  simp only [hfun]
  rw [h1, h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

theorem exists_hardwire_gap {Θ St : Type*} [Fintype Θ] (C : Finset ι) (μ : Θ → ι → ℝ)
    (hμ : ∀ θ, ∀ j ∈ C, μ θ j = 0) (O : OMachine ι St) :
    ∃ c : ι → Bool, oGap μ O ≤ oGap μ (O.hardwire C c) := by
  -- If every hard-wired gap were smaller, their nullLaw-average would be strictly smaller than `oGap μ O`.
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ∑ c : ι → Bool, nullLaw c * oGap μ (O.hardwire C c)
      < ∑ c : ι → Bool, nullLaw c * oGap μ O := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro c _
    exact mul_lt_mul_of_pos_left (hcon c) (BKA.nullLaw_pos c)
  rw [← oGap_hardwire_avg C μ hμ O, ← Finset.sum_mul, BKA.nullLaw_sum, one_mul] at hlt
  exact lt_irrefl _ hlt

end GwExponent.Algebra
