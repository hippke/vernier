-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabPathBound
import GwExponent.Algebra.StabWalk
import GwExponent.Algebra.StabPathSum
import GwExponent.Algebra.NuSymT

/-!
# Stability implies the norm hypothesis for (TF) circuits (package `StabThm31`, STABLE Thm 3.1, corrected hypothesis)

Statement: under `TFC C k0` (gates of formal degree `> k0` have fan-out `≤ 1`, operands of such product gates are homogeneous), `d ≥ 1`,
`2·3^d ≤ j`, `k0·3^d ≤ j`: `∑_{c ∈ Ch_d(j)} ‖T_c‖ ≤ ∑_{v ∈ V_j} √(j!) ‖P_j(v Q_v)‖`; with `‖P_j(v Q_v)‖ ≤ T` on `V_j` (and `T ≥ 0`):
`≤ s · √(j!) · T`.

Proof plan. `stab_chainTerm_pathSum` with `L = size + 1` (`c ≠ []` since `c ∈ chains j d`, `d ≥ 1`); `nu_tNorm_finsum_le`; swap sums
(`Finset.sum_comm`). Let `R` = paths in `blists L` with some `c ∈ chains j d`, `pcOut C ρ c ≠ 0`; the others contribute `0`
(`Finset.sum_filter`). For `ρ ∈ R`: `stab_path_rows` gives the walk hypotheses, `pathEnd C ρ = some v` with `v ∈ Vset` (last element of
a nonempty walk, `List.getLast?_eq_getLast`), and `stab_path_bound`. The map `ρ ↦ v` is injective on `R` (`stab_walk_inj`), so
`∑_{ρ ∈ R} f(v_ρ) ≤ ∑_{v ∈ Vset} f(v)` (`Finset.sum_image` + `Finset.sum_le_sum_of_subset_of_nonneg`). Second statement:
`card Vset ≤ size` (`Finset.card_filter_le`, `card_range`), `Finset.sum_le_card_nsmul`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chains of depth `d ≥ 1` are nonempty (their first set is present). -/
private theorem chains_ne_nil {j d : ℕ} (hd : 1 ≤ d) {c : List (Finset (Fin j))} (hc : c ∈ chains j d) :
    c ≠ [] := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  intro hnil
  subst hnil
  simp [chains, chainsFrom] at hc

/-- The end gate of a down-path, as a natural number (`0` if the walk is empty; never used in that case). -/
private def endVert (C : Circuit ι) (ρ : List Bool) : ℕ := (pathEnd C ρ).getD 0

omit [Fintype ι] [DecidableEq ι] in
/-- A walk of length `ρ.length + 1 ≥ 1` has a last gate, which lies in the walk. -/
private theorem exists_pathEnd (C : Circuit ι) (ρ : List Bool)
    (hl : (walk C ρ C.size C.out).length = ρ.length + 1) :
    ∃ v, pathEnd C ρ = some v ∧ v ∈ walk C ρ C.size C.out := by
  have hne : walk C ρ C.size C.out ≠ [] := by
    intro h
    rw [h] at hl
    simp at hl
  refine ⟨(walk C ρ C.size C.out).getLast hne, ?_, List.getLast_mem hne⟩
  unfold pathEnd
  exact List.getLast?_eq_some_getLast hne

omit [Fintype ι] [DecidableEq ι] in
/-- For a down-path with walk of length `ρ.length + 1`, `pathEnd` is `some (endVert C ρ)`. -/
private theorem pathEnd_eq_endVert (C : Circuit ι) (ρ : List Bool)
    (hl : (walk C ρ C.size C.out).length = ρ.length + 1) :
    pathEnd C ρ = some (endVert C ρ) := by
  obtain ⟨v, hv, _⟩ := exists_pathEnd C ρ hl
  simp [endVert, hv]

omit [Fintype ι] [DecidableEq ι] in
/-- The end gate of such a path is a member of its walk. -/
private theorem endVert_mem (C : Circuit ι) (ρ : List Bool)
    (hl : (walk C ρ C.size C.out).length = ρ.length + 1) :
    endVert C ρ ∈ walk C ρ C.size C.out := by
  obtain ⟨v, hv, hmem⟩ := exists_pathEnd C ρ hl
  simpa [endVert, hv] using hmem

theorem stab_tf_chain_norm (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) {j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    (hk0 : k0 * 3 ^ d ≤ j) :
    ∑ c ∈ chains j d, tNorm (chainTerm C c) ≤
      ∑ v ∈ Vset C k0, Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j v) := by
  classical
  -- the contributing down-paths
  let R : Finset (List Bool) :=
    (blists (C.size + 1)).filter (fun ρ => ∃ c ∈ chains j d, pcOut C ρ c ≠ 0)
  -- walk facts for contributing paths
  have hrows : ∀ ρ ∈ R, (∀ g ∈ walk C ρ C.size C.out, g ∈ Vset C k0) ∧
      (walk C ρ C.size C.out).length = ρ.length + 1 := by
    intro ρ hρ
    obtain ⟨_, c, hc, hnz⟩ := Finset.mem_filter.1 hρ
    exact stab_path_rows C hd hj hk0 ρ hc hnz
  -- per-path bound
  have hbound : ∀ ρ ∈ R, ∑ c ∈ chains j d, tNorm (pcOut C ρ c) ≤
      Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j (endVert C ρ)) := by
    intro ρ hρ
    obtain ⟨hV, hl⟩ := hrows ρ hρ
    exact stab_path_bound C hTF hd hj ρ hV hl (pathEnd_eq_endVert C ρ hl)
  -- injectivity of the end gate on contributing paths
  have hinj : ∀ ρ ∈ R, ∀ ρ' ∈ R, endVert C ρ = endVert C ρ' → ρ = ρ' := by
    intro ρ hρ ρ' hρ' h
    obtain ⟨hV, hl⟩ := hrows ρ hρ
    obtain ⟨hV', hl'⟩ := hrows ρ' hρ'
    apply stab_walk_inj C hTF ρ ρ' hV hV' hl hl'
    rw [pathEnd_eq_endVert C ρ hl, pathEnd_eq_endVert C ρ' hl', h]
  -- end gates lie in `Vset`
  have hmemV : ∀ ρ ∈ R, endVert C ρ ∈ Vset C k0 := by
    intro ρ hρ
    obtain ⟨hV, hl⟩ := hrows ρ hρ
    exact hV _ (endVert_mem C ρ hl)
  calc ∑ c ∈ chains j d, tNorm (chainTerm C c)
      ≤ ∑ c ∈ chains j d, ∑ ρ ∈ blists (C.size + 1), tNorm (pcOut C ρ c) := by
        apply Finset.sum_le_sum
        intro c hc
        have hfun : chainTerm C c = fun w => ∑ ρ ∈ blists (C.size + 1), pcOut C ρ c w := by
          funext w
          exact stab_chainTerm_pathSum C c (chains_ne_nil hd hc) (C.size + 1) le_rfl w
        rw [hfun]
        exact nu_tNorm_finsum_le _ _
    _ = ∑ ρ ∈ blists (C.size + 1), ∑ c ∈ chains j d, tNorm (pcOut C ρ c) := Finset.sum_comm
    _ = ∑ ρ ∈ R, ∑ c ∈ chains j d, tNorm (pcOut C ρ c) := by
        symm
        apply Finset.sum_filter_of_ne
        intro ρ _ hne
        by_contra hno
        apply hne
        have hzero : ∀ c ∈ chains j d, pcOut C ρ c = 0 := by
          intro c hc
          by_contra hc0
          exact hno ⟨c, hc, hc0⟩
        apply Finset.sum_eq_zero
        intro c hc
        simp [hzero c hc, tNorm, tNormSq]
    _ ≤ ∑ ρ ∈ R, Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j (endVert C ρ)) :=
        Finset.sum_le_sum hbound
    _ = ∑ v ∈ R.image (endVert C), Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j v) := by
        rw [Finset.sum_image]
        intro x hx y hy h
        exact hinj x hx y hy h
    _ ≤ ∑ v ∈ Vset C k0, Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j v) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hv
          exact hmemV ρ hρ
        · intro v _ _
          exact mul_nonneg (Real.sqrt_nonneg _) (nu_tNorm_nonneg _)

theorem stab_tf_chain_norm_T (C : Circuit ι) {k0 : ℕ} (hTF : TFC C k0) {j d : ℕ} (hd : 1 ≤ d) (hj : 2 * 3 ^ d ≤ j)
    (hk0 : k0 * 3 ^ d ≤ j) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ v ∈ Vset C k0, tNorm (plainE C j v) ≤ T) :
    ∑ c ∈ chains j d, tNorm (chainTerm C c) ≤ C.size * Real.sqrt (j.factorial : ℝ) * T := by
  have h1 := stab_tf_chain_norm C hTF hd hj hk0
  have hs : 0 ≤ Real.sqrt (j.factorial : ℝ) * T := mul_nonneg (Real.sqrt_nonneg _) hT0
  have h2 : ∑ v ∈ Vset C k0, Real.sqrt (j.factorial : ℝ) * tNorm (plainE C j v) ≤
      ∑ v ∈ Vset C k0, Real.sqrt (j.factorial : ℝ) * T :=
    Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left (hT v hv) (Real.sqrt_nonneg _))
  have h3 : ∑ v ∈ Vset C k0, Real.sqrt (j.factorial : ℝ) * T =
      ((Vset C k0).card : ℝ) * (Real.sqrt (j.factorial : ℝ) * T) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Vset C k0).card ≤ C.size := by
    unfold Vset
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have h4 : ((Vset C k0).card : ℝ) ≤ C.size := by exact_mod_cast hcard
  have h5 : ((Vset C k0).card : ℝ) * (Real.sqrt (j.factorial : ℝ) * T) ≤
      (C.size : ℝ) * (Real.sqrt (j.factorial : ℝ) * T) :=
    mul_le_mul_of_nonneg_right h4 hs
  have h6 : (C.size : ℝ) * (Real.sqrt (j.factorial : ℝ) * T) =
      C.size * Real.sqrt (j.factorial : ℝ) * T := by ring
  linarith

end GwExponent.Algebra
