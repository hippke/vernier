-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.FrCpClosed
import GwExponent.Algebra.FrCpWalsh
import GwExponent.Algebra.FrCpRule
import GwExponent.Algebra.FrCpIvCount
import GwExponent.Algebra.SrBasic
import GwExponent.Algebra.SrRule

/-!
# Split rank of a colour-product sum, any circuit (package `FrCpRank`)

Source: BLOCKSYS.md sect. 3, Prop 3 (b): "sr(P) ≤ R·ceil(m/4)" for `P = ∑_{θ=1}^R ∏_{c=1}^m l_(θ,c)`; the proof
gives `dim U(k) ≤ R m/8`. Formalised with the sharper bound `R ⌊m/8⌋` (from `|𝒯_k| ≤ ⌊m/k⌋ ≤ ⌊m/8⌋`), which is
`≤ R ⌈m/4⌉`. Nothing about a circuit: the bound is a property of the cube function.

Statements (`R = |Θ|`, `m` colours, any `b ≥ 1`, any `jhi`).
* `srDim_cpRule_le`: `srDim (cpRule col δ0) b jhi (walshT (cpFun col m a)) ≤ |Θ| · (m / 8)` for every fallback `δ0`.
* `srRank_cpFun_le`: `srRank b jhi (cpFun col m a) ≤ |Θ| · (m / 8)`.

Proof plan.
* `srDim_cpRule_le`: generators (`j ∈ Icc 8 jhi`): `walshT_cpFun` gives `∑ θ, cpTen col (a θ) 0 m j`. If `j = m`
  (`subst`): `(0, m) ∈ cpIv m 0` (`unfold cpIv; simp`), so `(0, m) ∈ cpIvK m m` (`cpIv_mem_K`) and each term is a
  generator of `cpSpan col a m m` (`Submodule.subset_span`); `Submodule.sum_mem`. If `j ≠ m`: every term is `0`
  (`cpTen_eq_zero_of_ne`, `m - 0 = m`), `Finset.sum_const_zero`, `zero_mem`.
  `srClosure_le hQ (cpSpan_closed col a m δ0 hb jhi)`; `unfold srDim; Finset.sup_le`; for `k ∈ Icc 8 jhi`:
  `Submodule.finrank_mono` then `finrank_range_le_card` (span of a family indexed by the subtype of
  `univ ×ˢ cpIvK m k`), `Fintype.card_coe`, `Finset.card_product`, `Finset.card_univ`; finally
  `(cpIvK m k).card ≤ m / k ≤ m / 8` from `card_cpIvK_mul_le m (by omega : 3 ≤ k)` (`Nat.le_div_iff_mul_le`,
  `Nat.div_le_div_left`), `Nat.mul_le_mul_left`.
* `srRank_cpFun_le`: `obtain ⟨δ0, hδ0⟩ := exists_srRule b jhi hb`; `(srRank_le _ (cpRule_adm col hb hδ0)).trans
  (srDim_cpRule_le col m a δ0 hb jhi)`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- The full-length interval `[0, n)` is a halving interval of length `n` (depth `0`). -/
private theorem zero_interval_mem_K (n : ℕ) : (0, n) ∈ cpIvK n n := by
  have h0 : (0, n) ∈ cpIv n 0 := by
    unfold cpIv
    simp
  exact cpIv_mem_K (d := 0) h0

omit [Fintype ι] in
/-- On the full-length tensor, the generator `cpTen col (a θ) 0 n n` lies in the candidate space `cpSpan`. -/
private theorem cpTen_zero_mem_span (col : ι → ℕ) (a : Θ → ι → ℝ) (n : ℕ) (θ : Θ) :
    cpTen col (a θ) 0 n n ∈ cpSpan col a n n :=
  Submodule.subset_span (Set.mem_range.2 ⟨⟨(θ, (0, n)), by
    simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact zero_interval_mem_K n⟩, rfl⟩)

/-- The Walsh tensor of the colour-product sum lies in the candidate space at every level `j`. -/
private theorem walshT_cpFun_mem (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) (j : ℕ) :
    walshT (cpFun col m a) j ∈ cpSpan col a m j := by
  rw [walshT_cpFun]
  refine Submodule.sum_mem _ fun θ _ => ?_
  by_cases hj : j = m
  · rw [hj]
    exact cpTen_zero_mem_span col a m θ
  · have h0 : cpTen col (a θ) 0 m j = 0 :=
      cpTen_eq_zero_of_ne col (a θ) (by rw [Nat.sub_zero]; exact hj)
    rw [h0]
    exact zero_mem _

/-- Halving intervals of length `k ≥ 8` number at most `m / 8`. -/
private theorem card_cpIvK_le_div (m k : ℕ) (hk : 8 ≤ k) : (cpIvK m k).card ≤ m / 8 := by
  have h3 : 3 ≤ k := by omega
  have h1 := card_cpIvK_mul_le m h3
  refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2 ?_
  have h2 : (cpIvK m k).card * 8 ≤ (cpIvK m k).card * k := by
    gcongr
  omega

theorem srDim_cpRule_le (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) (δ0 : Finset ι → SrDatum ι) {b : ℕ}
    (hb : 1 ≤ b) (jhi : ℕ) :
    srDim (cpRule col δ0) b jhi (walshT (cpFun col m a)) ≤ Fintype.card Θ * (m / 8) := by
  have hle : ∀ k, srClosure (cpRule col δ0) b jhi (walshT (cpFun col m a)) k ≤ cpSpan col a m k :=
    srClosure_le (fun j _ => walshT_cpFun_mem col m a j) (cpSpan_closed col a m δ0 hb jhi)
  unfold srDim
  refine Finset.sup_le fun k hk => ?_
  have hk8 : 8 ≤ k := (Finset.mem_Icc.1 hk).1
  refine (Submodule.finrank_mono (hle k)).trans ?_
  have hgen : Module.finrank ℝ (cpSpan col a m k) ≤ Fintype.card Θ * (cpIvK m k).card := by
    have h := finrank_range_le_card (R := ℝ)
      (fun t : ((univ : Finset Θ) ×ˢ cpIvK m k : Finset (Θ × (ℕ × ℕ))) =>
        cpTen col (a t.1.1) t.1.2.1 t.1.2.2 k)
    unfold cpSpan
    refine h.trans ?_
    rw [Fintype.card_coe, Finset.card_product, Finset.card_univ]
  refine hgen.trans ?_
  gcongr
  exact card_cpIvK_le_div m k hk8

theorem srRank_cpFun_le (col : ι → ℕ) (m : ℕ) (a : Θ → ι → ℝ) {b : ℕ} (hb : 1 ≤ b) (jhi : ℕ) :
    srRank b jhi (cpFun col m a) ≤ Fintype.card Θ * (m / 8) := by
  obtain ⟨δ0, hδ0⟩ := exists_srRule (ι := ι) b jhi hb
  exact (srRank_le _ (cpRule_adm col hb hδ0)).trans (srDim_cpRule_le col m a δ0 hb jhi)

end GwExponent.Algebra
