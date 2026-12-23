-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrOpd

/-!
# One-level identity (package `StrLevelM`)

For a structured circuit and every gate `g` there are scalars `κ_t` (path sums of constant terms from `g` down to the
product gate `t` through `+` gates and products with an empty-letter factor; SPLIT.md Lemma 2.1, proof) such that for every
letter set `M` with `|M| ≥ 2`:
  `[x^M] p_g = ∑_t κ_t · [x^{sp M}] a_t · [x^{M \ sp M}] b_t`.
The `κ_t` do not depend on `M`: this is where split consistency enters.

Proof plan. Strong induction on `g` (`Nat.strong_induction_on`). `g ≥ size`: `κ = 0` (`sqVal_of_ge`).
`C.gates[g]? = some (add a b)`: `sqVal_add`; each operand: `var`/`const` vanish at `|M| ≥ 2` (`sqOpd_var`,
`sqOpd_const`), `gate k` with `k < g`: IH gives `κ^k`; `k ≥ g`: `0` (`sqOpd_gate`). Sum the `κ`'s.
`some (mul a b)`: `sqVal_mul`; split `sconv` over `T ⊆ M` into `T = ∅`, `T = M`, and proper nonempty `T`
(`Finset.sum_erase`/`Finset.powerset` filters); by `Structured`, a proper nonempty `T` with a nonzero term has
`sp (T ∪ (M \ T)) = T`, i.e. `T = sp M` (`Finset.union_sdiff_of_subset`), and `sp M` is proper nonempty (split rule), so the
middle part is exactly `mulPair C g (sp M) (M \ sp M)` (`Finset.sum_eq_single`). The `T = ∅` part is
`sqOpd a ∅ · sqOpd b M`, the `T = M` part `sqOpd a M · sqOpd b ∅`; expand `sqOpd b M`, `sqOpd a M` by the IH as in the add
case. New `κ := c_b(∅) κ^a + c_a(∅) κ^b + [· = g]` (with `κ^o = 0` for var/const operands).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Split of the squarefree value of a product gate at `M` (`|M| ≥ 2`): the two terms with an empty factor, plus the
only possibly nonzero proper term, the one at `T = sp M`. -/
private theorem sqVal_mul_split {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {g : ℕ}
    {a b : Opd ι} (hg : C.gates[g]? = some (Gate.mul a b)) {M : Finset ι} (hM : 2 ≤ M.card) :
    sqVal C g M = sqOpd C g a ∅ * sqOpd C g b M + sqOpd C g a M * sqOpd C g b ∅
      + mulPair C g (sp M) (M \ sp M) := by
  obtain ⟨hsub, hne, hne'⟩ := hS.1 M hM
  have hM0 : M ≠ ∅ := by
    rintro rfl
    simp at hM
  have hMmem : M ∈ M.powerset := mem_powerset_self M
  have hEmem : (∅ : Finset ι) ∈ M.powerset.erase M :=
    mem_erase.2 ⟨Ne.symm hM0, empty_mem_powerset M⟩
  have hSmem : sp M ∈ (M.powerset.erase M).erase ∅ :=
    mem_erase.2 ⟨hne.ne_empty, mem_erase.2 ⟨hne', mem_powerset.2 hsub⟩⟩
  -- the terms with `T ≠ sp M` vanish
  have hmid : ∑ T ∈ (M.powerset.erase M).erase ∅, sqOpd C g a T * sqOpd C g b (M \ T)
      = sqOpd C g a (sp M) * sqOpd C g b (M \ sp M) := by
    refine Finset.sum_eq_single_of_mem (sp M) hSmem fun T hT hTsp => ?_
    have hT0 : T ≠ ∅ := (mem_erase.1 hT).1
    have hTM : T ≠ M := (mem_erase.1 (mem_erase.1 hT).2).1
    have hTsub : T ⊆ M := mem_powerset.1 (mem_erase.1 (mem_erase.1 hT).2).2
    by_contra hc
    have h1 : sqOpd C g a T ≠ 0 := left_ne_zero_of_mul hc
    have h2 : sqOpd C g b (M \ T) ≠ 0 := right_ne_zero_of_mul hc
    have hTne : T.Nonempty := ne_empty_iff_nonempty.1 hT0
    have hMT : (M \ T).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h
      exact hTM (Finset.Subset.antisymm hTsub (sdiff_eq_empty_iff_subset.1 h))
    obtain ⟨_, hspT⟩ := hS.2 g a b hg T (M \ T) hTne hMT h1 h2
    rw [union_sdiff_of_subset hTsub] at hspT
    exact hTsp hspT.symm
  have e1 : ∑ T ∈ M.powerset, sqOpd C g a T * sqOpd C g b (M \ T)
      = sqOpd C g a M * sqOpd C g b (M \ M) + ∑ T ∈ M.powerset.erase M, sqOpd C g a T * sqOpd C g b (M \ T) :=
    (add_sum_erase _ _ hMmem).symm
  have e2 : ∑ T ∈ M.powerset.erase M, sqOpd C g a T * sqOpd C g b (M \ T)
      = sqOpd C g a ∅ * sqOpd C g b (M \ ∅)
        + ∑ T ∈ (M.powerset.erase M).erase ∅, sqOpd C g a T * sqOpd C g b (M \ T) :=
    (add_sum_erase _ _ hEmem).symm
  rw [sqVal_mul hg, sconv, e1, e2, hmid]
  simp only [Finset.sdiff_self, Finset.sdiff_empty, mulPair, hg]
  ring

/-- One-level identity: `[x^M] p_g` is a fixed combination of the product terms of the gates `t`, split by `sp M`. -/
theorem level_M {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) (g : ℕ) :
    ∃ κ : ℕ → ℝ, ∀ M : Finset ι, 2 ≤ M.card →
      sqVal C g M = ∑ t ∈ range C.size, κ t * mulPair C t (sp M) (M \ sp M) := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  -- the coefficient vectors of the earlier gates (irrelevant for `k ≥ g`)
  have hK : ∀ k : ℕ, ∃ κ : ℕ → ℝ, k < g → ∀ M : Finset ι, 2 ≤ M.card →
      sqVal C k M = ∑ t ∈ range C.size, κ t * mulPair C t (sp M) (M \ sp M) := by
    intro k
    by_cases hk : k < g
    · obtain ⟨κ, hκ⟩ := ih k hk
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose K hK using hK
  by_cases hg : g < C.size
  · obtain ⟨gt, hgt⟩ : ∃ gt, C.gates[g]? = some gt :=
      ⟨C.gates[g], List.getElem?_eq_getElem hg⟩
    cases gt with
    | add a b =>
      refine ⟨fun t => ∑ k ∈ range g, (opdG a k + opdG b k) * K k t, fun M hM => ?_⟩
      calc sqVal C g M = ∑ k ∈ range g, (opdG a k + opdG b k) * sqVal C k M := by
            rw [sqVal_add hgt M, sqOpd_big C g a hM, sqOpd_big C g b hM, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k ∈ range g, (opdG a k + opdG b k) *
              ∑ t ∈ range C.size, K k t * mulPair C t (sp M) (M \ sp M) :=
            Finset.sum_congr rfl fun k hk => by rw [hK k (mem_range.1 hk) M hM]
        _ = ∑ t ∈ range C.size, (∑ k ∈ range g, (opdG a k + opdG b k) * K k t) *
              mulPair C t (sp M) (M \ sp M) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
    | mul a b =>
      refine ⟨fun t => sqOpd C g a ∅ * ∑ k ∈ range g, opdG b k * K k t
          + sqOpd C g b ∅ * ∑ k ∈ range g, opdG a k * K k t + (if t = g then 1 else 0), fun M hM => ?_⟩
      have e1 : ∑ k ∈ range g, opdG b k * sqVal C k M
          = ∑ k ∈ range g, opdG b k * ∑ t ∈ range C.size, K k t * mulPair C t (sp M) (M \ sp M) :=
        Finset.sum_congr rfl fun k hk => by rw [hK k (mem_range.1 hk) M hM]
      have e2 : ∑ k ∈ range g, opdG a k * sqVal C k M
          = ∑ k ∈ range g, opdG a k * ∑ t ∈ range C.size, K k t * mulPair C t (sp M) (M \ sp M) :=
        Finset.sum_congr rfl fun k hk => by rw [hK k (mem_range.1 hk) M hM]
      rw [sqVal_mul_split hS hgt hM, sqOpd_big C g b hM, sqOpd_big C g a hM, e1, e2]
      simp only [Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', mem_range, hg]
      simp only [↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_comm (s := range g)]
      congr 1
      congr 1
      · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · exact ⟨fun _ => 0, fun M _ => by rw [sqVal_of_ge C (by omega) M]; simp⟩

end GwExponent.Algebra
