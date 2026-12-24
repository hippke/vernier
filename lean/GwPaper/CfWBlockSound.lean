-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CfSNode
import GwPaper.CfTaySound
import GwPaper.CfRowSound
import GwPaper.CfPoisUni

/-!
# CfWBlockSound: soundness of the weight block checker `cfWCheck`

If `cfWCheck i0 n e0 e1 T = true` and `e0/2^512 ≤ exp(-s_{i0})` (`s_i = cfA i / cfB`), then
`e1/2^512 ≤ exp(-s_{i0+n})` and `T_j / 2^64 ≤ cfLow j i0 n` for every `j < 100`.

## Plan
Invariant lemma for `cfWBlock` (induction on `n`, generalizing `i e prev acc`; `cfWBlock (n+1) i e prev acc` unfolds
by `rfl` to the step with `e' = e * cfTay (cfA (i+1) - cfA i) cfB / cfsW`, `row = cfRow (cfA (i+1)) cfB cfJ 0 e'`):
hypotheses `e/2^512 ≤ exp(-s_i)`, `prev.length = cfJ`, `∀ j < cfJ, prev_j/2^512 ≤ poisW(s_i, j)`, `acc.length = cfJ`;
conclusions for `r = cfWBlock n i e prev acc`: `r.1/2^512 ≤ exp(-s_{i+n})`, `r.2.2.length = cfJ` and
`∀ j < cfJ, r.2.2_j / (cfN 2^512) ≤ acc_j / (cfN 2^512) + cfLow j i n`.
* exp step: `exp(-s_{i+1}) = exp(-s_i) · exp(-(cfA(i+1) - cfA i)/cfB)` (`Real.exp_add`, `Nat.cast_sub (cfA_mono ..)`),
  `cfTay_sound`, `Nat.cast_div_le`, products of nonnegative bounds (`mul_le_mul`).
* new row: `cfRow_sound` with `k = j`, start `x = e'` (`poisW s 0 = exp(-s)`: `simp [GwQ1.poisW]`), `cfRow_length`.
* accumulator: `cfAddMin` entry `j` is `acc_j + min(prev_j, row_j)` (lemma by induction on the lists, with
  `List.getD`); `min` of lower bounds ≤ `min(poisW(s_i,j), poisW(s_{i+1},j)) = min(cfF j (i/N), cfF j ((i+1)/N))` by
  `cfS_node`; `cfLow j i (n+1) = (1/N) min(..) + cfLow j (i+1) n` (`Finset.sum_eq_sum_Ico_succ_bot`).
Final: `cfWCheck` = `Nat.ble e1 r.1 && cfAllLe T r.2.2` (`Bool.and_eq_true`, `Nat.ble_eq`); `cfAllLe` gives
`T_j · cfN · 2^512 ≤ acc_j · 2^64` for `j < T.length` (induction), `T.getD j 0 = 0` beyond; start values
`prev = cfRow (cfA i0) cfB cfJ 0 e0`, `acc = List.replicate cfJ 0` (`List.getD_replicate`).
-/

open MeasureTheory Real Set

noncomputable section

namespace GwPaper.Cr

private lemma cfwb_succ (n i e : ℕ) (prev acc : List ℕ) :
    cfWBlock (n + 1) i e prev acc =
      cfWBlock n (i + 1) (e * cfTay (cfA (i + 1) - cfA i) cfB / cfsW)
        (cfRow (cfA (i + 1)) cfB cfJ 0 (e * cfTay (cfA (i + 1) - cfA i) cfB / cfsW))
        (cfAddMin acc prev (cfRow (cfA (i + 1)) cfB cfJ 0 (e * cfTay (cfA (i + 1) - cfA i) cfB / cfsW))) := rfl

private lemma cfwb_zero (i e : ℕ) (prev acc : List ℕ) : cfWBlock 0 i e prev acc = (e, prev, acc) := rfl

private lemma cfwb_addMin_length : ∀ (a p q : List ℕ), a.length = p.length → p.length = q.length →
    (cfAddMin a p q).length = a.length
  | [], [], [], _, _ => rfl
  | a :: as, p :: ps, q :: qs, h1, h2 => by
      simp only [cfAddMin, List.length_cons]
      have := cfwb_addMin_length as ps qs (by simpa using h1) (by simpa using h2)
      omega
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2
  | [], [], _ :: _, _, h2 => by simp at h2

private lemma cfwb_addMin_getD : ∀ (a p q : List ℕ), a.length = p.length → p.length = q.length →
    ∀ j, j < a.length →
    (cfAddMin a p q).getD j 0 = a.getD j 0 + min (p.getD j 0) (q.getD j 0)
  | [], [], [], _, _, j, hj => by simp at hj
  | a :: as, p :: ps, q :: qs, h1, h2, j, hj => by
      cases j with
      | zero => simp [cfAddMin]
      | succ j =>
        simp only [cfAddMin, List.getD_cons_succ]
        exact cfwb_addMin_getD as ps qs (by simpa using h1) (by simpa using h2) j
          (by simpa using hj)
  | [], _ :: _, _, h1, _, j, hj => by simp at h1
  | _ :: _, [], _, h1, _, j, hj => by simp at h1
  | _ :: _, _ :: _, [], _, h2, j, hj => by simp at h2
  | [], [], _ :: _, _, h2, j, hj => by simp at h2

private lemma cfwb_cfF_node (j i : ℕ) :
    cfF j ((i : ℝ) / cfN) = GwQ1.poisW ((cfA i : ℝ) / cfB) j := by
  unfold cfF; rw [cfS_node]

private lemma cfwb_sW_pos : (0 : ℝ) < (cfsW : ℝ) := by
  have : 0 < cfsW := by unfold cfsW; exact pow_pos (by norm_num) _
  exact_mod_cast this

private lemma cfwb_N_pos : (0 : ℝ) < (cfN : ℝ) := by
  unfold cfN; norm_num

private lemma cfwb_div_mul (m N S : ℝ) (hN : N ≠ 0) (hS : S ≠ 0) :
    m / (N * S) = 1 / N * (m / S) := by
  field_simp

private lemma cfwb_div_div (m S : ℝ) (hS : S ≠ 0) :
    m / S / S = m / S * (1 / S) := by
  field_simp

private lemma cfwb_div_div' (e t S : ℝ) (hS : S ≠ 0) :
    e * t / S / S = e / S * (t / S) := by
  field_simp

private lemma cfwb_poisW_zero (μ : ℝ) : GwQ1.poisW μ 0 = Real.exp (-μ) := by
  unfold GwQ1.poisW; simp

private lemma cfwb_inv : ∀ (n i e : ℕ) (prev acc : List ℕ),
    (e : ℝ) / cfsW ≤ Real.exp (-((cfA i : ℝ) / cfB)) → prev.length = cfJ →
    (∀ j < cfJ, ((prev.getD j 0 : ℕ) : ℝ) / cfsW ≤ GwQ1.poisW ((cfA i : ℝ) / cfB) j) →
    acc.length = cfJ →
    ((cfWBlock n i e prev acc).1 : ℝ) / cfsW ≤ Real.exp (-((cfA (i + n) : ℝ) / cfB)) ∧
    (cfWBlock n i e prev acc).2.2.length = cfJ ∧
    ∀ j < cfJ, (((cfWBlock n i e prev acc).2.2.getD j 0 : ℕ) : ℝ) / (cfN * cfsW) ≤
      ((acc.getD j 0 : ℕ) : ℝ) / (cfN * cfsW) + cfLow j i n := by
  intro n
  induction n with
  | zero =>
    intro i e prev acc he hp hpj ha
    rw [cfwb_zero]
    refine ⟨he, ha, ?_⟩
    intro j hj
    have h0 : cfLow j i 0 = 0 := by unfold cfLow; simp
    show _ ≤ _ + cfLow j i 0
    rw [h0, add_zero]
  | succ n ih =>
    intro i e prev acc he hp hpj ha
    rw [cfwb_succ]
    set t := cfTay (cfA (i + 1) - cfA i) cfB with ht
    set e' := e * t / cfsW with he'
    set row := cfRow (cfA (i + 1)) cfB cfJ 0 e' with hrow
    have hW := cfwb_sW_pos
    have hNp := cfwb_N_pos
    have hmono : cfA i ≤ cfA (i + 1) := cfA_mono (Nat.le_succ i)
    -- exp step
    have hexp : (e' : ℝ) / cfsW ≤ Real.exp (-((cfA (i + 1) : ℝ) / cfB)) := by
      have h1 : (e' : ℝ) ≤ (e : ℝ) * t / cfsW := by
        rw [he']; exact Nat.cast_div_le.trans (by push_cast; exact le_refl _)
      have ht1 : (t : ℝ) / cfsW ≤ Real.exp (-(((cfA (i + 1) - cfA i : ℕ) : ℝ) / cfB)) :=
        cfTay_sound _ _ cfB_pos
      have hsplit : Real.exp (-((cfA (i + 1) : ℝ) / cfB)) =
          Real.exp (-((cfA i : ℝ) / cfB)) *
            Real.exp (-(((cfA (i + 1) - cfA i : ℕ) : ℝ) / cfB)) := by
        rw [← Real.exp_add, Nat.cast_sub hmono]
        congr 1; ring
      rw [hsplit]
      have e0 : 0 ≤ (e : ℝ) / cfsW := by positivity
      have t0 : 0 ≤ (t : ℝ) / cfsW := by positivity
      calc (e' : ℝ) / cfsW ≤ ((e : ℝ) * t / cfsW) / cfsW := by gcongr
        _ = ((e : ℝ) / cfsW) * ((t : ℝ) / cfsW) := by
          exact cfwb_div_div' _ _ _ hW.ne'
        _ ≤ _ := mul_le_mul he ht1 t0 (Real.exp_nonneg _)
    have hrowlen : row.length = cfJ := by rw [hrow]; exact cfRow_length _ _ _ _ _
    have hrowj : ∀ j < cfJ, ((row.getD j 0 : ℕ) : ℝ) / cfsW ≤
        GwQ1.poisW ((cfA (i + 1) : ℝ) / cfB) j := by
      intro j hj
      have := cfRow_sound (a := cfA (i + 1)) (B := cfB) cfB_pos cfJ 0 e' j hj
        (by rw [cfwb_poisW_zero]; exact hexp)
      rw [Nat.zero_add] at this
      exact this
    have hacc' : (cfAddMin acc prev row).length = cfJ := by
      rw [cfwb_addMin_length acc prev row (by omega) (by omega)]; exact ha
    obtain ⟨h1, h2, h3⟩ := ih (i + 1) e' row (cfAddMin acc prev row) hexp hrowlen hrowj hacc'
    have hin : i + 1 + n = i + (n + 1) := by omega
    rw [hin] at h1
    refine ⟨h1, h2, ?_⟩
    intro j hj
    refine (h3 j hj).trans ?_
    have hcell : cfLow j i (n + 1) =
        (1 / (cfN : ℝ)) * min (cfF j (i / cfN)) (cfF j ((i + 1) / cfN)) + cfLow j (i + 1) n := by
      unfold cfLow
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have : i + 1 + n = i + (n + 1) := by omega
      rw [this]
    rw [hcell]
    rw [cfwb_addMin_getD acc prev row (by omega) (by omega) j (by omega)]
    have hmin : (((min (prev.getD j 0) (row.getD j 0) : ℕ) : ℝ)) / cfsW ≤
        min (cfF j (i / cfN)) (cfF j ((i + 1) / cfN)) := by
      have n1 := cfwb_cfF_node j i
      have n2 := cfwb_cfF_node j (i + 1)
      push_cast at n2
      rw [n1, n2, Nat.cast_min]
      refine le_min ((div_le_div_of_nonneg_right (min_le_left _ _) hW.le).trans (hpj j hj))
        ((div_le_div_of_nonneg_right (min_le_right _ _) hW.le).trans (hrowj j hj))
    have hmin2 : (((min (prev.getD j 0) (row.getD j 0) : ℕ) : ℝ)) / (cfN * cfsW) ≤
        1 / (cfN : ℝ) * min (cfF j (i / cfN)) (cfF j ((i + 1) / cfN)) := by
      rw [cfwb_div_mul _ _ _ hNp.ne' hW.ne']
      exact mul_le_mul_of_nonneg_left hmin (by positivity)
    rw [Nat.cast_add, add_div]
    linarith

private lemma cfwb_allLe : ∀ (T acc : List ℕ), cfAllLe T acc = true → ∀ j,
    Nat.mul (T.getD j 0) (Nat.mul cfN cfsW) ≤ Nat.mul (acc.getD j 0) (Nat.pow 2 64)
  | [], acc, _, j => by
      rw [List.getD_nil]
      generalize Nat.mul cfN cfsW = M
      rw [Nat.mul_eq, Nat.zero_mul]; exact Nat.zero_le _
  | t :: ts, [], h, j => by
      have e : cfAllLe (t :: ts) [] = false := rfl
      rw [e] at h; exact absurd h Bool.false_ne_true
  | t :: ts, a :: as, h, j => by
      have h' : Nat.ble (Nat.mul t (Nat.mul cfN cfsW)) (Nat.mul a (Nat.pow 2 64)) = true ∧
          cfAllLe ts as = true := by
        simpa only [cfAllLe, Bool.and_eq_true] using h
      cases j with
      | zero => exact Nat.ble_eq.mp h'.1
      | succ j =>
        simp only [List.getD_cons_succ]
        exact cfwb_allLe ts as h'.2 j

theorem cfWCheck_sound {i0 n e0 e1 : ℕ} {T : List ℕ} (h : cfWCheck i0 n e0 e1 T = true)
    (he0 : (e0 : ℝ) / cfsW ≤ Real.exp (-((cfA i0 : ℝ) / cfB))) :
    (e1 : ℝ) / cfsW ≤ Real.exp (-((cfA (i0 + n) : ℝ) / cfB)) ∧
      ∀ j < cfJ, ((T.getD j 0 : ℕ) : ℝ) / 2 ^ 64 ≤ cfLow j i0 n := by
  have hW := cfwb_sW_pos
  have hNp := cfwb_N_pos
  have hrow0 : ∀ j < cfJ, (((cfRow (cfA i0) cfB cfJ 0 e0).getD j 0 : ℕ) : ℝ) / cfsW ≤
      GwQ1.poisW ((cfA i0 : ℝ) / cfB) j := by
    intro j hj
    have := cfRow_sound (a := cfA i0) (B := cfB) cfB_pos cfJ 0 e0 j hj
      (by rw [cfwb_poisW_zero]; exact he0)
    rw [Nat.zero_add] at this
    exact this
  have hinv := cfwb_inv n i0 e0 (cfRow (cfA i0) cfB cfJ 0 e0) (List.replicate cfJ 0) he0
    (cfRow_length _ _ _ _ _) hrow0 (List.length_replicate)
  unfold cfWCheck at h
  dsimp only at h
  generalize cfWBlock n i0 e0 (cfRow (cfA i0) cfB cfJ 0 e0) (List.replicate cfJ 0) = r at h hinv
  have h' : Nat.ble e1 r.1 = true ∧ cfAllLe T r.2.2 = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hA, hB, hC⟩ := hinv
  refine ⟨?_, ?_⟩
  · have h1 : e1 ≤ r.1 := Nat.ble_eq.mp h'.1
    have h2 : (e1 : ℝ) ≤ r.1 := by exact_mod_cast h1
    exact (div_le_div_of_nonneg_right h2 hW.le).trans hA
  · intro j hj
    have h1 := cfwb_allLe T r.2.2 h'.2 j
    rw [Nat.mul_eq, Nat.mul_eq, Nat.pow_eq] at h1
    have h2 : ((T.getD j 0 : ℕ) : ℝ) * (cfN * cfsW) ≤ ((r.2.2.getD j 0 : ℕ) : ℝ) * 2 ^ 64 := by
      exact_mod_cast h1
    have h3 := hC j hj
    have h4 : (List.replicate cfJ (0 : ℕ)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]; simp [hj]
    rw [h4] at h3
    simp only [Nat.cast_zero, zero_div, zero_add] at h3
    have h5 : ((T.getD j 0 : ℕ) : ℝ) / 2 ^ 64 ≤ ((r.2.2.getD j 0 : ℕ) : ℝ) / (cfN * cfsW) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h5.trans h3

end GwPaper.Cr
