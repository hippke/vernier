-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfLeafRet
import GwPaper.TfLeafAtoms
import GwPaper.TdMain
import GwPaper.TbMain

/-!
# Tf package `TfPowSound` (soundness of the power checker at one orientation node)

Statement: if the table facts hold (packages `TfTab*`, concatenated), then at node `i < 400` the checker's node power
`tfNodePow i / 2^96` is at most the clipped certified power `1 - Σ_{k<2} betaLat 100 (dk) x_k L_k D (i/400) amp μ_k σ_k`
(both sides through `ENNReal.ofReal`, which clips at 0).

Proof plan (~300 lines).
(a) Data facts by `decide +kernel`: `tfTab k` strictly increasing in `.1` with `.2` nonincreasing and `≤ 2^64`;
`tfRhat k` nonincreasing, length 100; `tfFhat` nondecreasing, length 100, `tfFhat[99] = 2^32`, `tfFhat[0] ≥ 0`;
`tfWts = [F0, F1 - F0, ...]` (`List.getD` of `zipWith`).
(b) `lamStage (tfL k) tfDepth (i/400) = num/den` with `(num, den) = tfLam k i` (`unfold lamStage GwQ1.gOrient tfLam
tfLnum tfLden tfL tfDepth tfTwo; push_cast; field_simp; ring`).
(c) Sweep lemma (induction on `rs` generalizing `ws tab`, for a descending table `tab` = suffix of `tfTabDesc k`):
`tfBetaAux num den rs ws tab = Σ_j ws_j · T_j` where `T_j = tfHeadT tab_j`, `tab_j` the successive `tfSkip` suffixes,
and (i) `T_j` is nondecreasing in `j`; (ii) for each `j`: either `tab_j = []` and `T_j = 2^64`, or `tab_j = e :: _`
with `¬ (num r_j 2^20 < e.1 den 2^32)`, i.e. `e.1/2^20 ≤ (num/den)(r_j/2^32)` (casts, `div_le_div_iff`).
(d) Per atom: with `λ = num/den ≥ 0` and `r_j/2^32 ≤ retCos2 (latMis amp μ σ t_j)` (`tf_rhat_le`):
`ncCdf d (λ retCos2(..)) x ≤ T_j / 2^64` — case `[]`: `td_ncCdf_mem` (`≤ 1`); case `e`: `td_ncCdf_antitone` (the
argument `λ retCos2 ≥ e.1/2^20 ≥ 0`) and the table fact for `e ∈ tfTab k` (`List.mem_reverse`, suffix membership).
(e) Abel summation with the lower bounds `Fhat_j/2^32 ≤ bccF 100 j` (`tf_fhat_le`), `bccF 100 99 = 1 = Fhat_99/2^32`,
`bccW 100 j = F_j - F_{j-1} ≥ 0` (`tb_bccW_nonneg_sum`), `M_j ≤ M̂_j := T_j/2^64` nondecreasing:
`Σ_j bccW_j M_j ≤ Σ_j bccW_j M̂_j = M̂_99 - Σ_{j<99} F_j (M̂_{j+1} - M̂_j) ≤ M̂_99 - Σ_{j<99} F̂_j (..) = Σ_j ŵ_j M̂_j`
(`Finset.sum_range_succ_sub_sum`-type summation by parts, `Finset.sum_range_by_parts`).
(f) Hence `betaLat .. ≤ tfBeta k i / 2^96`, and `ofReal (tfNodePow i / 2^96) ≤ ofReal (1 - Σ_k betaLat)` by
`ENNReal.ofReal_le_ofReal` after `Nat.cast_sub`-free reasoning: `(tfNodePow i : ℝ) = max 0 (2^96 - β0 - β1)` as reals
(`Nat.sub_sub`, `Nat.cast_sub` in the case `β0 + β1 ≤ 2^96`, else `0`; `ENNReal.ofReal_of_nonpos`).
-/

open Finset

namespace GwPaper.Ct

/-! ## (c) Combinatorics of the table sweep -/

/-- The successive tables of the sweep: `tfSeqT .. j` is the table after the `tfSkip` of atom `j`. -/
def tfSeqT (num den : ℕ) (rs : List ℕ) (tab : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ)
  | 0 => tfSkip (num * rs.getD 0 0 * 2 ^ 20) den tab
  | j + 1 => tfSkip (num * rs.getD (j + 1) 0 * 2 ^ 20) den (tfSeqT num den rs tab j)

lemma tfSeqT_cons (num den r : ℕ) (rs : List ℕ) (tab : List (ℕ × ℕ)) : ∀ j,
    tfSeqT num den (r :: rs) tab (j + 1) = tfSeqT num den rs (tfSkip (num * r * 2 ^ 20) den tab) j
  | 0 => by simp [tfSeqT]
  | j + 1 => by
    rw [tfSeqT, tfSeqT_cons num den r rs tab j]
    simp [tfSeqT]

lemma tfBetaAux_eq (num den : ℕ) : ∀ (rs ws : List ℕ) (tab : List (ℕ × ℕ)), ws.length = rs.length →
    tfBetaAux num den rs ws tab =
      ∑ j ∈ range rs.length, ws.getD j 0 * tfHeadT (tfSeqT num den rs tab j)
  | [], ws, tab, _ => by simp [tfBetaAux]
  | r :: rs, [], tab, h => by simp at h
  | r :: rs, w :: ws, tab, h => by
    simp only [List.length_cons, add_left_inj] at h
    rw [List.length_cons, Finset.sum_range_succ', tfBetaAux]
    dsimp only
    rw [tfBetaAux_eq num den rs ws _ h]
    simp only [tfSeqT_cons, List.getD_cons_succ, List.getD_cons_zero]
    simp only [tfSeqT.eq_1, List.getD_cons_zero]
    ring

lemma tfSkip_suffix (v den : ℕ) : ∀ l : List (ℕ × ℕ), tfSkip v den l <:+ l
  | [] => by simp [tfSkip]
  | e :: l => by
    unfold tfSkip
    split_ifs
    · exact (tfSkip_suffix v den l).trans (List.suffix_cons _ _)
    · exact List.suffix_refl _

lemma tfSkip_head (v den : ℕ) : ∀ (l : List (ℕ × ℕ)) (e : ℕ × ℕ) (l' : List (ℕ × ℕ)),
    tfSkip v den l = e :: l' → ¬ v < e.1 * den * 2 ^ 32
  | [], e, l', h => by simp [tfSkip] at h
  | a :: l, e, l', h => by
    unfold tfSkip at h
    split_ifs at h with h1
    · exact tfSkip_head v den l e l' h
    · simp only [List.cons.injEq] at h
      rw [← h.1]; exact h1

lemma tfSeqT_suffix (num den : ℕ) (rs : List ℕ) (tab : List (ℕ × ℕ)) : ∀ j, tfSeqT num den rs tab j <:+ tab
  | 0 => tfSkip_suffix _ _ _
  | j + 1 => (tfSkip_suffix _ _ _).trans (tfSeqT_suffix num den rs tab j)

/-- Descending table check: `.2` nondecreasing along the list, last entry `≤ 2^64`. -/
def tfDescOk : List (ℕ × ℕ) → Bool
  | [] => true
  | [a] => decide (a.2 ≤ 2 ^ 64)
  | a :: b :: l => decide (a.2 ≤ b.2) && tfDescOk (b :: l)

lemma tfDescOk_tail {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : tfDescOk (a :: l) = true) : tfDescOk l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [tfDescOk, Bool.and_eq_true] at h
    exact h.2

lemma tfDescOk_head {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : tfDescOk (a :: l) = true) : a.2 ≤ tfHeadT l := by
  cases l with
  | nil => simpa [tfDescOk, tfHeadT] using h
  | cons b l =>
    simp only [tfDescOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

lemma tfDescOk_suffix : ∀ (l : List (ℕ × ℕ)), tfDescOk l = true → ∀ l', l' <:+ l → tfDescOk l' = true
  | [], _, l', h => by rw [List.suffix_nil] at h; subst h; rfl
  | a :: l, hok, l', h => by
    rcases List.suffix_cons_iff.1 h with h | h
    · rw [h]; exact hok
    · exact tfDescOk_suffix l (tfDescOk_tail hok) l' h

lemma tfHead_mono : ∀ (l : List (ℕ × ℕ)), tfDescOk l = true → ∀ l', l' <:+ l → tfHeadT l ≤ tfHeadT l'
  | [], _, l', h => by rw [List.suffix_nil] at h; rw [h]
  | a :: l, hok, l', h => by
    rcases List.suffix_cons_iff.1 h with h | h
    · rw [h]
    · exact (tfDescOk_head hok).trans (tfHead_mono l (tfDescOk_tail hok) l' h)

/-! ## (e) Abel summation -/

lemma tf_abel_id (c M : ℕ → ℝ) : ∀ n : ℕ,
    ∑ j ∈ range (n + 1), (c j - (if j = 0 then 0 else c (j - 1))) * M j =
      c n * M n - ∑ j ∈ range n, c j * (M (j + 1) - M j)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, tf_abel_id c M n, Finset.sum_range_succ]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    ring

lemma tf_abel (f g M : ℕ → ℝ) (n : ℕ) (hfg : ∀ j < n, g j ≤ f j) (hn : f n = g n)
    (hM : ∀ j < n, M j ≤ M (j + 1)) :
    ∑ j ∈ range (n + 1), (f j - (if j = 0 then 0 else f (j - 1))) * M j ≤
      ∑ j ∈ range (n + 1), (g j - (if j = 0 then 0 else g (j - 1))) * M j := by
  have e : ∑ j ∈ range (n + 1), (f j - (if j = 0 then 0 else f (j - 1))) * M j -
      ∑ j ∈ range (n + 1), (g j - (if j = 0 then 0 else g (j - 1))) * M j =
      ∑ j ∈ range (n + 1), ((f j - g j) - (if j = 0 then 0 else (f (j - 1) - g (j - 1)))) * M j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h2 := tf_abel_id (fun j => f j - g j) M n
  rw [h2, hn, sub_self, zero_mul, zero_sub] at e
  have : 0 ≤ ∑ j ∈ range n, (f j - g j) * (M (j + 1) - M j) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact mul_nonneg (sub_nonneg.2 (hfg j hj)) (sub_nonneg.2 (hM j hj))
  linarith

/-! ## (a) Data facts -/

lemma tf_desc_ok0 : tfDescOk (tfTabDesc 0) = true := by decide +kernel
lemma tf_desc_ok1 : tfDescOk (tfTabDesc 1) = true := by decide +kernel
lemma tf_rhat_len0 : (tfRhat 0).length = 100 := by decide +kernel
lemma tf_rhat_len1 : (tfRhat 1).length = 100 := by decide +kernel
lemma tf_wts_len : tfWts.length = 100 := by decide +kernel
lemma tf_wts_eq : ∀ j < 100,
    tfWts.getD j 0 + (if j = 0 then 0 else tfFhat.getD (j - 1) 0) = tfFhat.getD j 0 := by decide +kernel
lemma tf_fhat99 : tfFhat.getD 99 0 = 2 ^ 32 := by decide +kernel

/-! ## (b) The non-centrality scale -/

lemma tf_lam_eq (k i : ℕ) (hk : k ≤ 1) :
    lamStage (tfL k) tfDepth ((i : ℝ) / 400) = ((tfLam k i).1 : ℝ) / (tfLam k i).2 := by
  interval_cases k <;>
  · simp only [lamStage, GwQ1.gOrient, tfLam, tfLnum, tfLden, tfL, tfDepth, tfTwo, tfNc]
    push_cast
    norm_num
    field_simp
    ring

lemma tf_lam_den_pos (k i : ℕ) : 0 < (tfLam k i).2 := by
  simp only [tfLam, tfLden, tfNc]
  split_ifs <;> positivity

/-! ## (d), (f) The per-stage bound -/

lemma tf_stage_bound (k : ℕ) (hk : k ≤ 1)
    (htab : ∀ e ∈ tfTabDesc k, ncCdf (tfDk k) ((e.1 : ℝ) / 2 ^ 20) (tfX k) ≤ (e.2 : ℝ) / 2 ^ 64) (i : ℕ) :
    betaLat 100 (tfDk k) (tfX k) (tfL k) tfDepth ((i : ℝ) / 400) (tfAmp k) (tfMu k) (tfSig k) ≤
      (tfBeta k i : ℝ) / 2 ^ 96 := by
  set num := (tfLam k i).1 with hnum
  set den := (tfLam k i).2 with hden
  have hden0 : (0 : ℝ) < den := by exact_mod_cast tf_lam_den_pos k i
  have hlam := tf_lam_eq k i hk
  rw [← hnum, ← hden] at hlam
  have hd : 1 ≤ tfDk k := by interval_cases k <;> simp [tfDk, tfTwo]
  have hx : 0 ≤ tfX k := by interval_cases k <;> norm_num [tfX, tfTwo]
  have hok : tfDescOk (tfTabDesc k) = true := by
    interval_cases k
    · exact tf_desc_ok0
    · exact tf_desc_ok1
  have hlen : (tfRhat k).length = 100 := by
    interval_cases k
    · exact tf_rhat_len0
    · exact tf_rhat_len1
  set S := tfSeqT num den (tfRhat k) (tfTabDesc k) with hS
  set Mh : ℕ → ℝ := fun j => (tfHeadT (S j) : ℝ) / 2 ^ 64 with hMh
  set M : ℕ → ℝ := fun j => ncCdf (tfDk k)
    (lamStage (tfL k) tfDepth ((i : ℝ) / 400) * retCos2 (latMis (tfAmp k) (tfMu k) (tfSig k) (((j : ℝ) + 1) / 100)))
    (tfX k) with hM
  -- (d) per atom
  have hMle : ∀ j < 100, M j ≤ Mh j := by
    intro j hj
    have hr := tf_rhat_le k hk j hj
    have hret0 : 0 ≤ retCos2 (latMis (tfAmp k) (tfMu k) (tfSig k) (((j : ℝ) + 1) / 100)) := by
      unfold retCos2; split_ifs <;> positivity
    have hlam0 : 0 ≤ (num : ℝ) / den := by positivity
    have harg0 : 0 ≤ lamStage (tfL k) tfDepth ((i : ℝ) / 400) *
        retCos2 (latMis (tfAmp k) (tfMu k) (tfSig k) (((j : ℝ) + 1) / 100)) := by
      rw [hlam]; positivity
    simp only [hM, hMh]
    have hSj : S j = tfSkip (num * (tfRhat k).getD j 0 * 2 ^ 20) den
        (match j with | 0 => tfTabDesc k | j' + 1 => S j') := by
      cases j <;> simp [hS, tfSeqT]
    rcases hcase : S j with _ | ⟨e, l'⟩
    · simp only [tfHeadT]
      have := (td_ncCdf_mem (tfDk k) hd _ (tfX k) harg0 hx).2
      norm_num
      exact this
    · simp only [tfHeadT]
      have hne := tfSkip_head _ _ _ e l' (hSj ▸ hcase)
      have hmem : e ∈ tfTabDesc k := (tfSeqT_suffix num den (tfRhat k) (tfTabDesc k) j).subset
        (by rw [← hS, hcase]; simp)
      have he := htab e hmem
      have hle : ((e.1 : ℕ) : ℝ) / 2 ^ 20 ≤ lamStage (tfL k) tfDepth ((i : ℝ) / 400) *
          retCos2 (latMis (tfAmp k) (tfMu k) (tfSig k) (((j : ℝ) + 1) / 100)) := by
        rw [hlam]
        have h1 : ((e.1 * den * 2 ^ 32 : ℕ) : ℝ) ≤ ((num * (tfRhat k).getD j 0 * 2 ^ 20 : ℕ) : ℝ) := by
          exact_mod_cast not_lt.1 hne
        push_cast at h1
        calc ((e.1 : ℕ) : ℝ) / 2 ^ 20 ≤ (num : ℝ) / den * (((tfRhat k).getD j 0 : ℕ) / 2 ^ 32) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hlam0
      have h0 : (0 : ℝ) ≤ (e.1 : ℝ) / 2 ^ 20 := by positivity
      exact le_trans (td_ncCdf_antitone (tfDk k) hd (tfX k) hx (Set.mem_Ici.2 h0) (Set.mem_Ici.2 harg0) hle) he
  -- monotonicity of the table values
  have hMono : ∀ j, Mh j ≤ Mh (j + 1) := by
    intro j
    simp only [hMh]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast tfHead_mono (S j)
      (tfDescOk_suffix _ hok _ (tfSeqT_suffix num den (tfRhat k) (tfTabDesc k) j)) (S (j + 1))
      (tfSkip_suffix _ _ _)
  -- betaLat as an atom sum
  have hbeta : betaLat 100 (tfDk k) (tfX k) (tfL k) tfDepth ((i : ℝ) / 400) (tfAmp k) (tfMu k) (tfSig k) =
      ∑ j ∈ range 100, bccW 100 j * M j := by
    unfold betaLat
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hM, Nat.cast_ofNat]
  have hstep1 : ∑ j ∈ range 100, bccW 100 j * M j ≤ ∑ j ∈ range 100, bccW 100 j * Mh j := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_left (hMle j (Finset.mem_range.1 hj))
      ((tb_bccW_nonneg_sum 100 (by norm_num)).1 j)
  have hab := tf_abel (fun j => bccF 100 j) (fun j => ((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32) Mh 99
    (fun j hj => tf_fhat_le j (by omega))
    (by rw [tf_fhat99]; simp [bccF]; norm_num)
    (fun j _ => hMono j)
  have hw : ∀ j < 100, ((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32 -
      (if j = 0 then 0 else ((tfFhat.getD (j - 1) 0 : ℕ) : ℝ) / 2 ^ 32) = ((tfWts.getD j 0 : ℕ) : ℝ) / 2 ^ 32 := by
    intro j hj
    have := tf_wts_eq j hj
    split_ifs at this ⊢ with h0
    · rw [← this]; simp
    · rw [← this]; push_cast; ring
  have hfin : ∑ j ∈ range 100, (((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32 -
      (if j = 0 then 0 else ((tfFhat.getD (j - 1) 0 : ℕ) : ℝ) / 2 ^ 32)) * Mh j = (tfBeta k i : ℝ) / 2 ^ 96 := by
    have hb : tfBeta k i = ∑ j ∈ range 100, tfWts.getD j 0 * tfHeadT (S j) := by
      unfold tfBeta
      rw [tfBetaAux_eq _ _ _ _ _ (tf_wts_len.trans hlen.symm), hlen]
    rw [hb]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hw j (Finset.mem_range.1 hj)]
    simp only [hMh]
    ring
  have hab' : ∑ j ∈ range 100, bccW 100 j * Mh j ≤ ∑ j ∈ range 100, (((tfFhat.getD j 0 : ℕ) : ℝ) / 2 ^ 32 -
      (if j = 0 then 0 else ((tfFhat.getD (j - 1) 0 : ℕ) : ℝ) / 2 ^ 32)) * Mh j := by
    simpa only [bccW] using hab
  rw [hbeta]
  linarith

theorem tf_node_sound
    (htab0 : ∀ e ∈ tfTab0, ncCdf (tfDk 0) ((e.1 : ℝ) / 2 ^ 20) (tfX 0) ≤ (e.2 : ℝ) / 2 ^ 64)
    (htab1 : ∀ e ∈ tfTab1, ncCdf (tfDk 1) ((e.1 : ℝ) / 2 ^ 20) (tfX 1) ≤ (e.2 : ℝ) / 2 ^ 64)
    (i : ℕ) (hi : i < 400) :
    ENNReal.ofReal ((tfNodePow i : ℝ) / 2 ^ 96) ≤
      ENNReal.ofReal (1 - ∑ k ∈ range 2,
        betaLat 100 (tfDk k) (tfX k) (tfL k) tfDepth ((i : ℝ) / 400) (tfAmp k) (tfMu k) (tfSig k)) := by
  have h0 := tf_stage_bound 0 (by norm_num)
    (fun e he => htab0 e (by simpa [tfTabDesc] using he)) i
  have h1 := tf_stage_bound 1 le_rfl
    (fun e he => htab1 e (by simpa [tfTabDesc] using he)) i
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  by_cases hle : tfBeta 0 i + tfBeta 1 i ≤ 2 ^ 96
  · apply ENNReal.ofReal_le_ofReal
    have e : (tfNodePow i : ℝ) = 2 ^ 96 - tfBeta 0 i - tfBeta 1 i := by
      unfold tfNodePow
      rw [Nat.sub_sub, Nat.cast_sub hle]
      push_cast
      ring
    rw [e]
    have e2 : ((2 : ℝ) ^ 96 - tfBeta 0 i - tfBeta 1 i) / 2 ^ 96 =
        1 - (tfBeta 0 i : ℝ) / 2 ^ 96 - (tfBeta 1 i : ℝ) / 2 ^ 96 := by
      rw [sub_div, sub_div, div_self (by positivity)]
    rw [e2]
    linarith
  · have e : tfNodePow i = 0 := by
      unfold tfNodePow
      rw [Nat.sub_sub]
      exact Nat.sub_eq_zero_of_le (le_of_lt (not_le.1 hle))
    rw [e, Nat.cast_zero, zero_div, ENNReal.ofReal_zero]
    exact bot_le

end GwPaper.Ct
