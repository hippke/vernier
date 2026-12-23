-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrSpan
import GwExponent.Algebra.FrStrMask
import GwExponent.Algebra.StrRange

/-!
# The gate spans of a structured circuit are closed for its datum rule (package `FrStrClosed`)

Source: BLOCKSYS.md sect. 3, Prop 3 (a) proof: "D_pi comp[g][R] ∈ H_F' ⊗ V(K_1) ⊗ V(K_2) (SPLIT Thm 1 proof), so
marginals of D_pi x for x ∈ V(R') lie in V(K)". In size form: the family `gateSpan C` is `SrClosed` for
`strRule sp b`.

Statement. `Structured C sp`, `b ≥ 8` ⇒ `SrClosed (strRule sp b) b jhi (gateSpan C)` for every `jhi`.

Proof plan. `intro k hk _ x hx`; `hx' : InSpanG (gateTen C k) x` from `(mem_gateSpan_iff C k x).1 hx`.
`2b + 16 ≤ k` (`kLeaf`), `hsp := hS.1`.
* Case 1 (`f ∈ Icc b (b+6)`, `h : f + (k - f) = k`, `u`): `f + 8 ≤ k`, so `rw [srD1_strRule sp b (by omega)]`.
  `obtain ⟨h', Q, hQ⟩ := isSplit1_strD1 hS hb hk (by omega) hx'` (StrRange). The slice is
  `fun v => ∑ g, Q g u * gateTen C (k - f) g v` (`funext v; exact hQ u v`; `h` and `h'` are proofs of the same
  Prop, so `catW h u v = catW h' u v` by `rfl`/proof irrelevance). Conclude with `(mem_gateSpan_iff _ _ _).2
  ⟨fun g => Q g u, fun v => hQ u v⟩`.
* Case 2 (`f ∈ range b`, `k1 ∈ Icc 8 (k - f - 8)`, `h`, `u`): `8 ≤ k1`, `f + k1 + 8 ≤ k` (`omega`), so
  `rw [srD2_strRule hsp b hk1 hk2]`; `obtain ⟨h', Q, hQ⟩ := isSplit2_strD2 hS hb hk hk1 hk2 hx'`.
  - fixed `v2`: the slice in `v1` is `∑ g1, (∑ g2, Q g1 g2 u * gateTen C (k-f-k1) g2 v2) * gateTen C k1 g1 v1`
    (`Finset.sum_comm`-free: `Finset.sum_mul`, `ring_nf` per term), so `InSpanG (gateTen C k1)` with coefficients
    `fun g1 => ∑ g2, Q g1 g2 u * gateTen C (k - f - k1) g2 v2`;
  - fixed `v1`: `rw [Finset.sum_comm]`, coefficients `fun g2 => ∑ g1, Q g1 g2 u * gateTen C k1 g1 v1`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem strRule_closed {C : Circuit ι} {sp : Finset ι → Finset ι} (hS : Structured C sp) {b : ℕ} (hb : 8 ≤ b)
    (jhi : ℕ) : SrClosed (strRule sp b) b jhi (gateSpan C) := by
  intro k hk _ x hx
  have hx' : InSpanG (gateTen C k) x := (mem_gateSpan_iff C k x).1 hx
  unfold kLeaf at hk
  have hsp := hS.1
  refine ⟨fun f hf h u => ?_, fun f hf k1 hk1 h u => ?_⟩
  · -- case 1: the restricted tensor is a combination of the child gate tensors
    obtain ⟨hf1, hf2⟩ := mem_Icc.1 hf
    rw [srD1_strRule (k := k) (f := f) sp b (by omega)]
    obtain ⟨h', Q, hQ⟩ := isSplit1_strD1 hS hb (k := k) (f := f) (by unfold kLeaf; omega) (by omega) hx'
    refine (mem_gateSpan_iff _ _ _).2 ⟨fun g => Q g u, fun v => ?_⟩
    exact hQ u v
  · -- case 2: both slices are combinations of the child gate tensors
    obtain ⟨hk1a, hk1b⟩ := mem_Icc.1 hk1
    rw [srD2_strRule (k := k) (f := f) (k1 := k1) hsp b hk1a (by omega)]
    obtain ⟨h', Q, hQ⟩ := isSplit2_strD2 (k := k) (f := f) (k1 := k1) hS hb (by unfold kLeaf; omega) hk1a (by omega) hx'
    refine ⟨fun v2 => (mem_gateSpan_iff _ _ _).2 ⟨fun g1 => ∑ g2, Q g1 g2 u * gateTen C (k - f - k1) g2 v2,
      fun v1 => ?_⟩, fun v1 => (mem_gateSpan_iff _ _ _).2 ⟨fun g2 => ∑ g1, Q g1 g2 u * gateTen C k1 g1 v1,
      fun v2 => ?_⟩⟩
    · -- fixed `v2`: group the sum by the first child gate
      show strD2 sp b k f k1 x (catW h u (Fin.append v1 v2)) = _
      rw [hQ u v1 v2]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => by ring
    · -- fixed `v1`: group the sum by the second child gate
      show strD2 sp b k f k1 x (catW h u (Fin.append v1 v2)) = _
      rw [hQ u v1 v2, Finset.sum_comm]
      simp only [Finset.sum_mul]

end GwExponent.Algebra
