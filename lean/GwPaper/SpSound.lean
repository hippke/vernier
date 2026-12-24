-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SdSound
import GwPaper.SpShadow
import GwPaper.SpSoundLam
import GwPaper.SpSoundBins

/-!
# SpSound

**Soundness of the dual checker** (mirror of `SdSound.sdCheck_sound`).
Plan: same witnesses as `sdCheck_sound` (`K = mbs.length`, `mb = sdMb mbs`, `L = edges.length`, `a_act`, `b_act`,
`i_act`, `w_act = wN/wDen`, `e = toEdgePhysQ`, `ν`, `U_miss`, `D_neg`, `Λ`) on the SHADOW certificate: Sd's
`sdCheckMbs_spec`, `sdMb_*`, `sd_umiss_real`, `sd_suffix_real`, `sd_prefix_real`, `sd_final_real`, `sd_sum_*`,
`sd_suffix_split` apply verbatim to `c.toSd` (rewrite with `SpShadow`); the λ clauses by `sp_lam_range`;
`EdgePhysValid` from `hv`; packing by `sp_pack_flat`.
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem spCheck_sound (c : SpCert) (h : spCheck c = true) (hv : ∀ r ∈ c.edges, EdgePhysValid r.toEdgePhysQ) :
    S2PhysCertAt ((c.Dn : ℝ) / c.Dd) (c.Cn : ℝ) := by
  unfold spCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hHead, hBins⟩, hSuf⟩ := h
  have hHead0 := hHead
  unfold sdCheckHead at hHead
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hHead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDn, hDd⟩, hM⟩, hwCap⟩, hwDen⟩, hLN⟩, hLD⟩, hlenb⟩, hK⟩, hnu⟩, hmbs⟩, hU⟩,
    hpre⟩, hfin⟩ := hHead
  have hDn : 0 < c.Dn := hDn
  have hDd : 0 < c.Dd := hDd
  have hM : 0 < c.M := hM
  have hwDen : c.wDen = c.M * c.wCap := hwDen
  have hnu : c.nuN.length = c.mbs.length := hnu
  have hmbs : sdCheckMbs c.mbs = true := hmbs
  have hlenb : c.bins.length = c.M := by
    have := hlenb
    simpa [SpCert.toSd] using this
  have hwDen0 : 0 < c.wDen := by rw [hwDen]; exact Nat.mul_pos hM hwCap
  have hSC : (0 : ℝ) < (c.toSd.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.toSd.wDen := by exact_mod_cast hwDen0
    positivity
  have hloc := spCheckBins_local hBins
  have hspec : ∀ l : Fin c.edges.length, _ := fun l =>
    spCheckEdgeLocal_spec (hloc _ (List.get_mem c.edges l)).1
  have hbK : ∀ l : Fin c.edges.length, (c.edges.get l).b < c.mbs.length := fun l =>
    (hspec l).2.2.1
  have hiM : ∀ l : Fin c.edges.length, (c.edges.get l).i < c.M := fun l =>
    (hspec l).2.2.2.2
  have hmbB : ∀ l : Fin c.edges.length,
      sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)
        = (c.edges.get l).mbB := by
    intro l
    simp only [Fin.val_succ, sdMb]
    exact ((hspec l).2.2.2.1).symm
  have hsufall : ∀ r, r < c.mbs.length → sdSufClause c.toSd r = true := by
    intro r hr
    have := (sdSufFrom_spec c.toSd 0 c.mbs.length).1 hSuf r (Nat.zero_le _) (by omega)
    exact this
  have hedges : c.toSd.edges = c.edges.map SpEdge.toSd := sp_toSd_edges c
  refine ⟨c.mbs.length, fun j => sdMb c.mbs j, c.M, c.edges.length,
    fun l => (c.edges.get l).a, fun l => ⟨(c.edges.get l).b, hbK l⟩,
    fun l => ⟨(c.edges.get l).i, hiM l⟩, fun l => ((c.edges.get l).wN : ℝ) / c.wDen,
    fun l => (c.edges.get l).toEdgePhysQ, fun j => ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC,
    -(c.UN : ℝ) / c.toSd.SC, -(c.DnegN : ℝ) / c.toSd.SC, (c.LN : ℝ) / (c.LD * c.toSd.SC),
    hM, rfl, sdMb_mono hmbs, sdMb_le hmbs _, fun j => sdMb_pos hmbs j, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro l
    have := (hspec l).2.1
    show (c.edges.get l).a < (c.edges.get l).b + 1
    omega
  · intro l
    positivity
  · -- packing
    intro i v
    have hpk : ((c.edges.filter (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))).map
        (fun r => (r.wN : ℝ))).sum ≤ c.wCap := sp_pack_flat hBins i v
    have e1 : (univ.filter (fun l : Fin c.edges.length =>
        (⟨(c.edges.get l).i, hiM l⟩ : Fin c.M) = i ∧ (c.edges.get l).a ≤ (v : ℕ) ∧
          (v : ℕ) ≤ ((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length) : ℕ))) =
        univ.filter (fun l : Fin c.edges.length =>
          (Nat.beq (c.edges.get l).i i && (Nat.ble (c.edges.get l).a v && Nat.ble v (c.edges.get l).b)) = true) := by
      apply Finset.filter_congr
      intro l _
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Fin.ext_iff]
    rw [e1]
    simp only [← Finset.sum_div]
    rw [sd_sum_filter_get c.edges (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))
      (fun r => (r.wN : ℝ))]
    have hwr : (0 : ℝ) < c.wDen := by exact_mod_cast hwDen0
    rw [div_le_div_iff₀ hwr (by exact_mod_cast hM)]
    have hM' : (0 : ℝ) < (c.M : ℝ) := by exact_mod_cast hM
    have hd : (c.wDen : ℝ) = c.M * c.wCap := by rw [hwDen]; push_cast; ring
    rw [hd]
    have := mul_le_mul_of_nonneg_left hpk hM'.le
    nlinarith [this]
  · intro l
    have hr := sp_lam_range hDn hDd hM (hloc _ (List.get_mem c.edges l)).1
    have hmb := hmbB l
    have hri := (hspec l).1
    refine ⟨?_, ?_, ?_, ?_, ?_, hv _ (List.get_mem c.edges l)⟩
    · show lamCert / ((c.edges.get l).mbB : ℚ) = lamCert / (((sdMb c.mbs _ : ℕ)) : ℚ)
      rw [hmb]
    · show _ ≤ lamRGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _
      rw [hmb]
      have := hr.1
      exact this
    · show lamRGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _ ≤ _
      rw [hmb]
      have := hr.2.1
      exact this
    · show _ ≤ lamLGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _
      rw [hmb]
      have := hr.2.2.1
      exact this
    · show lamLGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _ ≤ _
      rw [hmb]
      have := hr.2.2.2
      exact this
  · intro j
    positivity
  · have : (0 : ℝ) ≤ (c.DnegN : ℝ) / c.toSd.SC := by positivity
    have e : -(c.DnegN : ℝ) / c.toSd.SC = -((c.DnegN : ℝ) / c.toSd.SC) := by ring
    rw [e]; linarith
  · have hLN' : (0 : ℝ) < c.LN := by exact_mod_cast hLN
    have hLD' : (0 : ℝ) < c.LD := by exact_mod_cast hLD
    positivity
  · -- U_miss
    have := sd_umiss_real c.toSd hwDen0 (le_of_eq_of_le (sdUmissB_eq c.toSd.bins).symm hU)
    rw [hedges, List.map_map] at this
    rw [sd_sum_get c.edges (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgePhysQ.u : ℚ) : ℝ))]
    exact this
  · -- suffix
    intro r
    have hsuf := sd_suffix_real c.toSd hwDen0 r (by
      have := hsufall r r.isLt
      simp only [sdSufClause, decide_eq_true_eq] at this
      exact le_of_le_of_eq this (sdSufRhsB_eq c.toSd.bins r))
    rw [hedges, List.filter_map, List.map_map] at hsuf
    have hsplit := sd_suffix_split (L := c.edges.length) (fun l => (c.edges.get l).a)
      (fun l => (⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length))
      (fun l => ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgePhysQ.sAct : ℚ) : ℝ))
      (fun l => (hspec l).2.1) r
    have hsplit' : (∑ l ∈ univ.filter (fun l : Fin c.edges.length =>
          r ≤ (⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length)),
          ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgePhysQ.sAct : ℚ) : ℝ)) -
        ∑ l ∈ univ.filter (fun l : Fin c.edges.length => (r : ℕ) + 1 ≤ (c.edges.get l).a),
          ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgePhysQ.sAct : ℚ) : ℝ) =
        ((c.edges.filter (fun e => Nat.ble e.a r && Nat.ble r e.b)).map
          (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgePhysQ.sAct : ℚ) : ℝ))).sum := by
      rw [← sd_sum_filter_get c.edges (fun e => Nat.ble e.a r && Nat.ble r e.b)
        (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgePhysQ.sAct : ℚ) : ℝ))]
      have e1 : (univ.filter (fun l : Fin c.edges.length => (c.edges.get l).a ≤ (r : ℕ) ∧
          (r : ℕ) ≤ ((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length) : ℕ))) =
          univ.filter (fun l : Fin c.edges.length =>
            (Nat.ble (c.edges.get l).a r && Nat.ble r (c.edges.get l).b) = true) := by
        apply Finset.filter_congr
        intro l _
        simp only [Bool.and_eq_true, Nat.ble_eq]
      rw [← e1, ← hsplit]
      congr 1
    have hL : ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => r ≤ j),
        ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC =
        ((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) / c.toSd.SC := by
      rw [← Finset.sum_div, sd_sum_getD_filter_ge c.nuN _ hnu r]
    show ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => r ≤ j), ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC +
        -(c.DnegN : ℝ) / c.toSd.SC ≤ _
    rw [hL, hsplit']
    exact hsuf
  · intro r
    have hp := sd_prefix_real c.toSd hwDen0 hLD r (by
      have := List.all_eq_true.1 hpre r (List.mem_range.2 r.isLt)
      simpa only [Nat.ble_eq] using this)
    have hL : ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => j ≤ r),
        ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC =
        ((sdSumN id (c.nuN.take ((r : ℕ) + 1)) : ℕ) : ℝ) / c.toSd.SC := by
      rw [← Finset.sum_div, sd_sum_getD_filter_le c.nuN _ hnu r]
    show ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => j ≤ r), ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC ≤
      (c.LN : ℝ) / (c.LD * c.toSd.SC) * (4 * ((sdMb c.mbs (((r.succ : Fin (c.mbs.length + 1)) : ℕ)) : ℕ) : ℝ))
    rw [hL]
    simp only [Fin.val_succ, sdMb]
    exact hp
  · have hf := sd_final_real c.toSd hwDen0 hLN hLD hfin
    have hs : ∑ j : Fin c.mbs.length, ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC =
        ((sdSumN id c.nuN : ℕ) : ℝ) / c.toSd.SC := by
      rw [← Finset.sum_div, sd_sum_getD_all c.nuN _ hnu]
    show 2 * (c.Cn : ℝ) < ((1 - 1 / 100) * (∑ j : Fin c.mbs.length, ((c.nuN.getD j 0 : ℕ) : ℝ) / c.toSd.SC) +
      -(c.UN : ℝ) / c.toSd.SC + -(c.DnegN : ℝ) / c.toSd.SC - (1 - 9 / 10)) / ((c.LN : ℝ) / (c.LD * c.toSd.SC))
    rw [hs]
    exact hf

end GwPaper.Sp
