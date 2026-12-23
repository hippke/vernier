-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.RmxDefs

/-!
# Rmx: laminar product-gate supports give a structured circuit (Prop L, package 12)

Source: `RECMIX.md` sect. 3, Prop L. Hypotheses: syntactic multilinearity at product gates (`RmxSynML`), the family
of operand supports and their unions is laminar (`RmxLaminar (rmxMulSupp C)`), and orientation (`RmxOriented`, an
extra hypothesis not in the notes: `StructuredSyn` is oriented, `sp (T1 ∪ T2) = T1` with `T1` from the LEFT operand,
so two gates `x*y` and `y*x` with the same supports would contradict it; see report, gap L1).
Conclusion: `StructuredSyn C (rmxLamSplit C)`.

## Proof plan
* `rmxLamSplit_eq` (uniqueness): let `M` split at `t = mul a b` (supports `S1, S2`) and at `t' = mul a' b'`
  (`S1', S2'`). All four meet `M`, hence are nonempty. `U := S1 ∪ S2`, `U' := S1' ∪ S2'` are in `rmxMulSupp C`
  and contain `M ≠ ∅`, so they are nested (`hlam`; not disjoint). Say `U ⊆ U'`. `U` meets `S1'` and `S2'` (via `M`);
  laminarity of `U, S1'`: `U ⊆ S1'` would give `M ⊆ S1'`, impossible since `M ∩ S2' ≠ ∅` and `S1' ∩ S2' = ∅`
  (`hml t'`); disjoint is impossible; so `S1' ⊆ U`; likewise `S2' ⊆ U`; so `U' = U`. `hor` gives `S1 = S1'`.
  Hence any choice made in `rmxLamSplit` returns `M ∩ S1` (`dif_pos`, `Exists.choose_spec`).
* `rmxLamSplit_isSplitRule`: if a splitting gate exists, `M ∩ S1` is ⊆ `M`, nonempty, and `≠ M` because
  `M ∩ S2 ≠ ∅` is disjoint from `S1`. Otherwise `M.Nonempty` (card ≥ 2) and `{choose} ⊆ M`, `≠ M` by card.
* `rmx_laminar_structuredSyn`: disjointness is `hml`; for `T1 ⊆ S1`, `T2 ⊆ S2` nonempty, `M := T1 ∪ T2` splits at
  `t`, so `rmxLamSplit C M = M ∩ S1 = T1` (`T2 ∩ S1 = ∅` by `hml`; `Finset.union_inter_distrib_right`,
  `Finset.inter_eq_left`).
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `M` is split by a gate with operand supports `X, Y` (disjoint, both meeting `M`) and `M ⊆ U`, where `U` is
a member of a laminar family containing `X`, then `X ⊆ U`. -/
private theorem sub_of_split {F : Set (Finset ι)} (hlam : RmxLaminar F) {M U X Y : Finset ι} (hU : U ∈ F)
    (hX : X ∈ F) (hXY : Disjoint X Y) (hMU : M ⊆ U) (hMX : (M ∩ X).Nonempty) (hMY : (M ∩ Y).Nonempty) :
    X ⊆ U := by
  rcases hlam U hU X hX with h | h | h
  · obtain ⟨y, hy⟩ := hMY
    rw [mem_inter] at hy
    exact (Finset.disjoint_left.mp hXY (h (hMU hy.1)) hy.2).elim
  · exact h
  · obtain ⟨x, hx⟩ := hMX
    rw [mem_inter] at hx
    exact (Finset.disjoint_left.mp h (hMU hx.1) hx.2).elim

/-- Existence of a splitting gate yields a witness whose left support is the one `rmxLamSplit` uses. -/
private theorem rmxLamSplit_spec {C : Circuit ι} {M : Finset ι}
    (hex : ∃ (t : ℕ) (a b : Opd ι), RmxSplitsAt C M t a b) :
    ∃ (t : ℕ) (a b : Opd ι), RmxSplitsAt C M t a b ∧ rmxLamSplit C M = M ∩ suppOpd C t a :=
  ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    hex.choose_spec.choose_spec.choose_spec, by unfold rmxLamSplit; rw [dif_pos hex]⟩

/-- Two splitting gates of the same set `M` give the same part `M ∩ S1` (uses laminarity and orientation). -/
private theorem rmxLam_core (C : Circuit ι) (hml : RmxSynML C) (hlam : RmxLaminar (rmxMulSupp C))
    (hor : RmxOriented C) {M : Finset ι} {t t' : ℕ} {a b a' b' : Opd ι} (h : RmxSplitsAt C M t a b)
    (h' : RmxSplitsAt C M t' a' b') : M ∩ suppOpd C t a = M ∩ suppOpd C t' a' := by
  obtain ⟨hg, hcov, hM1, hM2⟩ := h
  obtain ⟨hg', hcov', hM1', hM2'⟩ := h'
  have hd := hml t a b hg
  have hd' := hml t' a' b' hg'
  have memU : suppOpd C t a ∪ suppOpd C t b ∈ rmxMulSupp C := ⟨t, a, b, hg, Or.inr (Or.inr rfl)⟩
  have memU' : suppOpd C t' a' ∪ suppOpd C t' b' ∈ rmxMulSupp C := ⟨t', a', b', hg', Or.inr (Or.inr rfl)⟩
  have memA : suppOpd C t a ∈ rmxMulSupp C := ⟨t, a, b, hg, Or.inl rfl⟩
  have memB : suppOpd C t b ∈ rmxMulSupp C := ⟨t, a, b, hg, Or.inr (Or.inl rfl)⟩
  have memA' : suppOpd C t' a' ∈ rmxMulSupp C := ⟨t', a', b', hg', Or.inl rfl⟩
  have memB' : suppOpd C t' b' ∈ rmxMulSupp C := ⟨t', a', b', hg', Or.inr (Or.inl rfl)⟩
  -- the two unions both contain `M`, and each operand of one meets `M` in the other's union
  have hA'U : suppOpd C t' a' ⊆ suppOpd C t a ∪ suppOpd C t b :=
    sub_of_split hlam memU memA' hd' hcov hM1' hM2'
  have hB'U : suppOpd C t' b' ⊆ suppOpd C t a ∪ suppOpd C t b :=
    sub_of_split hlam memU memB' hd'.symm hcov hM2' hM1'
  have hAU : suppOpd C t a ⊆ suppOpd C t' a' ∪ suppOpd C t' b' :=
    sub_of_split hlam memU' memA hd hcov' hM1 hM2
  have hBU : suppOpd C t b ⊆ suppOpd C t' a' ∪ suppOpd C t' b' :=
    sub_of_split hlam memU' memB hd.symm hcov' hM2 hM1
  have hUeq : suppOpd C t a ∪ suppOpd C t b = suppOpd C t' a' ∪ suppOpd C t' b' :=
    Finset.Subset.antisymm (union_subset hAU hBU) (union_subset hA'U hB'U)
  have ne (x : Finset ι) (hx : (M ∩ x).Nonempty) : x.Nonempty := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, (mem_inter.mp hy).2⟩
  have hS : suppOpd C t a = suppOpd C t' a' :=
    hor t t' a b a' b' hg hg' (ne _ hM1) (ne _ hM2) (ne _ hM1') (ne _ hM2') hUeq
  rw [hS]

/-- Uniqueness: any splitting gate of `M` gives the same split rule value `M ∩ S1`. -/
theorem rmxLamSplit_eq (C : Circuit ι) (hml : RmxSynML C) (hlam : RmxLaminar (rmxMulSupp C)) (hor : RmxOriented C)
    (M : Finset ι) (t : ℕ) (a b : Opd ι) (h : RmxSplitsAt C M t a b) :
    rmxLamSplit C M = M ∩ suppOpd C t a := by
  obtain ⟨t', a', b', h', hd⟩ := rmxLamSplit_spec ⟨t, a, b, h⟩
  rw [hd]
  exact rmxLam_core C hml hlam hor h' h

theorem rmxLamSplit_isSplitRule (C : Circuit ι) (hml : RmxSynML C) : IsSplitRule (rmxLamSplit C) := by
  intro M hM
  by_cases hex : ∃ (t : ℕ) (a b : Opd ι), RmxSplitsAt C M t a b
  · -- a splitting gate exists: `M ∩ S1` is proper because `M ∩ S2` is nonempty and disjoint from `S1`
    obtain ⟨t', a', b', h', hd⟩ := rmxLamSplit_spec hex
    rw [hd]
    refine ⟨inter_subset_left, h'.2.2.1, ?_⟩
    intro heq
    obtain ⟨x, hx⟩ := h'.2.2.2
    rw [mem_inter] at hx
    have hx1 : x ∈ M ∩ suppOpd C t' a' := by
      rw [heq]
      exact hx.1
    rw [mem_inter] at hx1
    exact Finset.disjoint_left.mp (hml t' a' b' h'.1) hx1.2 hx.2
  · -- otherwise a fixed singleton of `M` (proper since `|M| ≥ 2`)
    unfold rmxLamSplit
    rw [dif_neg hex]
    have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
    rw [dif_pos hMne]
    refine ⟨Finset.singleton_subset_iff.mpr hMne.choose_spec, Finset.singleton_nonempty _, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_singleton] at hc
    omega

theorem rmx_laminar_structuredSyn (C : Circuit ι) (hml : RmxSynML C) (hlam : RmxLaminar (rmxMulSupp C))
    (hor : RmxOriented C) : StructuredSyn C (rmxLamSplit C) := by
  refine ⟨rmxLamSplit_isSplitRule C hml, ?_⟩
  intro t a b hg
  have hdisj := hml t a b hg
  refine ⟨hdisj, ?_⟩
  intro T1 hT1 T2 hT2 hne1 hne2
  have hsplit : RmxSplitsAt C (T1 ∪ T2) t a b := by
    refine ⟨hg, Finset.union_subset_union hT1 hT2, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hne1
      exact ⟨x, mem_inter.mpr ⟨mem_union_left _ hx, hT1 hx⟩⟩
    · obtain ⟨x, hx⟩ := hne2
      exact ⟨x, mem_inter.mpr ⟨mem_union_right _ hx, hT2 hx⟩⟩
  rw [rmxLamSplit_eq C hml hlam hor (T1 ∪ T2) t a b hsplit]
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h1 | h2, hx1⟩
    · exact h1
    · exact (Finset.disjoint_left.mp hdisj hx1 (hT2 h2)).elim
  · intro h1
    exact ⟨Or.inl h1, hT1 h1⟩

end GwExponent.Algebra
