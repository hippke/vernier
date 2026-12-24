-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfPowDefs
import GwPaper.TfDefs
import GwPaper.NvMain

/-!
# Tf package `TfLeafAtoms` (numeric leaf: lower bounds of the atom CDF `bccF 100 j`)

Statement: `Fhat_j / 2^32 ≤ bccF 100 j` for `j < 100` (`tfFhat` in `TfData`; `Fhat_j = ⌊bccCdfLb((j+1)/100) 2^32
(1 - 1e-12)⌋`, running max, `Fhat_99 = 2^32`; mpmath check).

Proof plan (~150 lines). `j = 99`: `bccF 100 99 = 1` (`if_pos`). `j < 99`: `bccF 100 j ≥ bccCdfLb ((j+1)/100)`
(the fold of `max` over `range (j+1)` is `≥` its last element: `Finset.le_fold_max`-type lemma or induction with
`Finset.fold_insert`), and `bccCdfLb t ≥ Fhat_j / 2^32`: unfold (`t < 1`, `max t 0 = t`), `ρ = √t`; the value is
`π (4/3 ρ³ - 8 cap₁ - 6 cap₂)(5√5/32)` with caps vanishing for `ρ ≤ √(3/5)` (`t ≤ 0.6`, j ≤ 59) and the square caps
for `ρ ≤ 2/√5` (`t ≤ 0.8`). Rational enclosures of `π` (`Real.pi_gt_d6`), `√5`, `√(3/5)`, `√t` (`Real.lt_sqrt`,
`Real.sqrt_lt'`) and monotone interval arithmetic; the min/max clipping only helps. Use Nv's evaluator (`nv_ge` with
`NvExpr` for the formula; `NvExpr.sqrt`, `NvExpr.pi`) in a loop over `j` (`interval_cases j`, 99 small checks), or a
Bool checker over `j`.
-/

open GwPaper.Nv

namespace GwPaper.Ct

/-- Interval expression for the lower bound of `bccCdfLb ((j+1)/100)` (without the clipping), in three regions:
`j+1 ≤ 60` (no cap), `j+1 ≤ 80` (hexagonal caps), else (both caps). -/
def tfAtomExpr (j : ℕ) : NvExpr :=
  let ρ : NvExpr := .sqrt (.rat ((j : ℤ) + 1) 100)
  let ball : NvExpr := .mul (.div (.mul (.rat 4 1) .pi) (.rat 3 1)) (.npow ρ 3)
  let cap : NvExpr → NvExpr := fun d =>
    .mul (.mul .pi (.npow (.sub ρ d) 2)) (.div (.sub (.mul (.rat 3 1) ρ) (.sub ρ d)) (.rat 3 1))
  let d1 : NvExpr := .sqrt (.rat 3 5)
  let d2 : NvExpr := .div (.rat 2 1) (.sqrt (.rat 5 1))
  let den : NvExpr := .div (.rat 32 1) (.mul (.rat 5 1) (.sqrt (.rat 5 1)))
  if j + 1 ≤ 60 then .div ball den
  else if j + 1 ≤ 80 then .div (.sub ball (.mul (.rat 8 1) (cap d1))) den
  else .div (.sub (.sub ball (.mul (.rat 8 1) (cap d1))) (.mul (.rat 6 1) (cap d2))) den

/-- The numeric check for the atom `j`. -/
def tfAtomChk (j : ℕ) : Bool := NvExpr.checkGe 96 (tfAtomExpr j) (tfFhat.getD j 0 : ℕ) (2 ^ 32)

theorem tfAtom_chk_all : ∀ j < 93, tfAtomChk j = true := by
  decide +kernel

/-- The unclipped certified CDF formula. -/
noncomputable def tfAtomZ (t : ℝ) : ℝ :=
  (4 * Real.pi / 3 * Real.sqrt t ^ 3 - 8 * capVol (Real.sqrt t) (Real.sqrt (3 / 5))
      - 6 * capVol (Real.sqrt t) (2 / Real.sqrt 5)) / (32 / (5 * Real.sqrt 5))

theorem tf_lb_of_Z {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hc1 : c ≤ 1) (hc : c ≤ tfAtomZ t) :
    c ≤ bccCdfLb t := by
  unfold bccCdfLb
  rw [if_neg (not_le.mpr ht1), max_eq_left ht0]
  exact le_max_of_le_right (le_min hc1 hc)

private lemma tf_sqrt45 : Real.sqrt (4 / 5) = 2 / Real.sqrt 5 := by
  rw [Real.sqrt_div (by norm_num)]
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [this]

private lemma tf_d_le : Real.sqrt (3 / 5) ≤ 2 / Real.sqrt 5 := by
  rw [← tf_sqrt45]; exact Real.sqrt_le_sqrt (by norm_num)

theorem tfAtomExpr_eval (j : ℕ) : (tfAtomExpr j).eval = tfAtomZ (((j : ℝ) + 1) / 100) := by
  have hj : (0 : ℝ) ≤ ((j : ℝ) + 1) / 100 := by positivity
  unfold tfAtomExpr
  by_cases h1 : j + 1 ≤ 60
  · have ht : ((j : ℝ) + 1) / 100 ≤ 3 / 5 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ 60 := by exact_mod_cast h1
      push_cast at this; linarith
    have hr1 : Real.sqrt (((j : ℝ) + 1) / 100) ≤ Real.sqrt (3 / 5) := Real.sqrt_le_sqrt ht
    have hr2 := hr1.trans tf_d_le
    simp only [if_pos h1, NvExpr.eval, tfAtomZ, capVol]
    rw [max_eq_left (by linarith : (0:ℝ) ≥ Real.sqrt (((j : ℝ) + 1) / 100) - Real.sqrt (3 / 5)),
      max_eq_left (by linarith : (0:ℝ) ≥ Real.sqrt (((j : ℝ) + 1) / 100) - 2 / Real.sqrt 5)]
    push_cast
    ring
  · by_cases h2 : j + 1 ≤ 80
    · have ht : ((j : ℝ) + 1) / 100 ≤ 4 / 5 := by
        have : ((j + 1 : ℕ) : ℝ) ≤ 80 := by exact_mod_cast h2
        push_cast at this; linarith
      have ht' : 3 / 5 < ((j : ℝ) + 1) / 100 := by
        have : (60 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 60 < j + 1)
        push_cast at this; linarith
      have hr1 : Real.sqrt (3 / 5) < Real.sqrt (((j : ℝ) + 1) / 100) := Real.sqrt_lt_sqrt (by norm_num) ht'
      have hr2 : Real.sqrt (((j : ℝ) + 1) / 100) ≤ 2 / Real.sqrt 5 := by
        rw [← tf_sqrt45]; exact Real.sqrt_le_sqrt ht
      simp only [if_neg h1, if_pos h2, NvExpr.eval, tfAtomZ, capVol]
      rw [max_eq_right (by linarith : (0:ℝ) ≤ Real.sqrt (((j : ℝ) + 1) / 100) - Real.sqrt (3 / 5)),
        max_eq_left (by linarith : (0:ℝ) ≥ Real.sqrt (((j : ℝ) + 1) / 100) - 2 / Real.sqrt 5)]
      push_cast
      ring
    · have ht' : 4 / 5 < ((j : ℝ) + 1) / 100 := by
        have : (80 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 80 < j + 1)
        push_cast at this; linarith
      have hr2 : 2 / Real.sqrt 5 < Real.sqrt (((j : ℝ) + 1) / 100) := by
        rw [← tf_sqrt45]; exact Real.sqrt_lt_sqrt (by norm_num) ht'
      have hr1 := lt_of_le_of_lt tf_d_le hr2
      simp only [if_neg h1, if_neg h2, NvExpr.eval, tfAtomZ, capVol]
      rw [max_eq_right (by linarith : (0:ℝ) ≤ Real.sqrt (((j : ℝ) + 1) / 100) - Real.sqrt (3 / 5)),
        max_eq_right (by linarith : (0:ℝ) ≤ Real.sqrt (((j : ℝ) + 1) / 100) - 2 / Real.sqrt 5)]
      push_cast
      ring

theorem tf_fhat_le_two32 : ∀ j < 100, tfFhat.getD j 0 ≤ 2 ^ 32 := by decide +kernel

theorem tf_atom_lb (j : ℕ) (hj : j < 93) :
    ((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32 ≤ bccCdfLb (((j : ℝ) + 1) / 100) := by
  have hc := tfAtom_chk_all j hj
  unfold tfAtomChk at hc
  have h := ge_of_checkGe hc
  rw [tfAtomExpr_eval] at h
  push_cast at h
  rw [← show ((4294967296 : ℝ)) = 2 ^ 32 by norm_num]
  refine tf_lb_of_Z (by positivity) ?_ ?_ h
  · have : ((j : ℝ) + 1) ≤ 93 := by
      have : (j : ℝ) ≤ 92 := by exact_mod_cast (by omega : j ≤ 92)
      linarith
    linarith
  · have := tf_fhat_le_two32 j (by omega)
    rw [div_le_one (by positivity)]
    exact_mod_cast (by simpa using this : _ ≤ 2 ^ 32)

theorem tf_fhat_le : ∀ j < 100, ((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32 ≤ bccF 100 j := by
  intro j hj
  by_cases h99 : j = 99
  · subst h99
    have : tfFhat.getD 99 0 = 2 ^ 32 := by decide +kernel
    rw [this]
    unfold bccF
    rw [if_pos (by norm_num)]
    push_cast
    norm_num
  · have hj99 : j < 99 := by omega
    have key : ∀ i ≤ j, bccCdfLb (((i : ℝ) + 1) / 100) ≤ bccF 100 j := by
      intro i hi
      unfold bccF
      rw [if_neg (by omega)]
      have := (Finset.le_fold_max (s := Finset.range (j + 1)) (b := (0 : ℝ))
        (f := fun i : ℕ => bccCdfLb (((i : ℝ) + 1) / ((100 : ℕ) : ℝ))) (c := bccCdfLb (((i : ℝ) + 1) / 100))).mpr
        (Or.inr ⟨i, Finset.mem_range.mpr (by omega), by norm_num⟩)
      exact this
    by_cases h92 : j ≤ 92
    · exact (tf_atom_lb j (by omega)).trans (key j le_rfl)
    · have heq : tfFhat.getD j 0 = tfFhat.getD 92 0 := by
        have : ∀ j < 99, 93 ≤ j → tfFhat.getD j 0 = tfFhat.getD 92 0 := by decide +kernel
        exact this j hj99 (by omega)
      rw [heq]
      exact (tf_atom_lb 92 (by omega)).trans (key 92 (by omega))

end GwPaper.Ct
