-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSoundMbs
import GwPaper.SdSoundPack
import GwPaper.SdSoundLam
import GwPaper.SdSoundAbel
import GwPaper.SdSplit

/-!
# Sd: soundness of the dual checker (package)

`sdCheck c = true` and `EdgeValid` of every edge give `S2CertAt (Dn/Dd) Cn`.

Witnesses for `S2CertAt` (with `es := c.edges`, `L := es.length`, `K := c.mbs.length`, `hK : 0 < K` from the check):
* `K`, `mb j := sdMb c.mbs j`, `M := c.M`, `L`;
* `a_act l := (es.get l).a`, `b_act l := ⟨(es.get l).b % K, Nat.mod_lt _ hK⟩` (equal to `(es.get l).b` since
  `b < K`, `Nat.mod_eq_of_lt`), `i_act l := ⟨(es.get l).i % c.M, Nat.mod_lt _ hM⟩` (equal to `i` since
  `i < bins.length = M`, `sdCheckBins_local`);
* `w_act l := (es.get l).wN / c.wDen`, `e l := (es.get l).toEdgeQ`, `ν j := c.nuN.getD j 0 / SC`,
  `U_miss := -UN/SC`, `D_neg := -DnegN/SC`, `Λ := LN / (LD · SC)`.

Proof plan (`sdCheck_sound`):
1. Unfold `sdCheck`, `sdCheckHead`, `sdCheckSuffix`; `simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
   Nat.ble_eq]` gives the conjuncts; the suffix part by `sdSufFrom_spec` (`sdSufClause`, `decide_eq_true_eq`).
2. Clauses: `0 < M` ✓; `mb 0 = 0` (`rfl`); `Monotone` (`sdMb_mono`); `mb last ≤ nInst` (`sdMb_le`);
   `0 < mb j.succ` (`sdMb_pos`); `a < b + 1` and `cF`/λ clauses per edge from `sdCheckBins_local` +
   `sdCheckEdgeLocal_spec` (note `mb (b_act l).succ = sdMb mbs (b+1) = mbs.getD b 0 = r.mbB`) + `sd_lam_range`;
   `cF` is `rfl` after that rewrite (`SdEdge.toEdgeQ`); `EdgeValid` from `hv` (`List.get_mem`);
   `0 ≤ w`, `0 ≤ ν`, `D_neg ≤ 0`, `0 < Λ` by positivity.
3. Packing: `Finset` sum over `Fin L` filtered by `i_act l = i ∧ a ≤ v ≤ b` equals the list sum
   (`sd_sum_filter_get` with the Boolean predicate `Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b)`; the
   predicates agree after `Fin.ext_iff`, `Nat.mod_eq_of_lt`), divided by `wDen`; `sd_pack_flat` and
   `wDen = M · wCap` give `≤ wCap / wDen = 1/M`.
4. `U_miss`: `sdUmissB_eq` + `sd_sum_get` + `sd_umiss_real`.
5. Suffix: `sd_suffix_split` (with `a ≤ b`) turns the right side into the filtered sum over `a ≤ r ≤ b`,
   then `sd_sum_filter_get` + `sd_suffix_real` (checker form converted by `sdSufRhsB_eq`); the left side by `sd_sum_getD_filter_ge` (`nuN.length = K`).
6. Prefix: `sd_sum_getD_filter_le` + `sd_prefix_real` (`mb r.succ = mbs.getD r 0`).
7. Final: `sd_sum_getD_all` + `sd_final_real`.
-/

open Finset

namespace GwPaper.Sg

theorem sdCheck_sound (c : SdCert) (h : sdCheck c = true) (hv : ∀ r ∈ c.edges, EdgeValid r.toEdgeQ) :
    S2CertAt ((c.Dn : ℝ) / c.Dd) (c.Cn : ℝ) := by
  have hall := h
  unfold sdCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hHead, hBins⟩, hSuf⟩ := h
  have hHead0 := hHead
  unfold sdCheckHead at hHead
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at hHead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDn, hDd⟩, hM⟩, hwCap⟩, hwDen⟩, hLN⟩, hLD⟩, hlenb⟩, hK⟩, hnu⟩, hmbs⟩, hU⟩,
    hpre⟩, hfin⟩ := hHead
  have hwDen0 : 0 < c.wDen := by rw [hwDen]; exact Nat.mul_pos hM hwCap
  have hSC : (0 : ℝ) < (c.SC : ℝ) := by
    unfold SdCert.SC
    push_cast
    have : (0 : ℝ) < c.wDen := by exact_mod_cast hwDen0
    positivity
  have hloc := sdCheckBins_local hBins
  have hloc' : ∀ r ∈ c.edges, sdCheckEdgeLocal c r.i r = true ∧ r.i < c.M := by
    intro r hr
    obtain ⟨e, _, h2⟩ := hloc r hr
    exact ⟨e, by rw [← hlenb]; omega⟩
  have hspec : ∀ l : Fin c.edges.length, _ := fun l =>
    sdCheckEdgeLocal_spec (hloc' _ (List.get_mem c.edges l)).1
  have hbK : ∀ l : Fin c.edges.length, (c.edges.get l).b < c.mbs.length := fun l =>
    (hspec l).2.2.1
  have hiM : ∀ l : Fin c.edges.length, (c.edges.get l).i < c.M := fun l =>
    (hloc' _ (List.get_mem _ _)).2
  have hmbB : ∀ l : Fin c.edges.length,
      sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)
        = (c.edges.get l).mbB := by
    intro l
    simp only [Fin.val_succ, sdMb]
    exact ((hspec l).2.2.2.1).symm
  have hsufall : ∀ r, r < c.mbs.length → sdSufClause c r = true := by
    intro r hr
    have := (sdSufFrom_spec c 0 c.mbs.length).1 hSuf r (Nat.zero_le _) (by omega)
    exact this
  refine ⟨c.mbs.length, fun j => sdMb c.mbs j, c.M, c.edges.length,
    fun l => (c.edges.get l).a, fun l => ⟨(c.edges.get l).b, hbK l⟩,
    fun l => ⟨(c.edges.get l).i, hiM l⟩, fun l => ((c.edges.get l).wN : ℝ) / c.wDen,
    fun l => (c.edges.get l).toEdgeQ, fun j => ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC,
    -(c.UN : ℝ) / c.SC, -(c.DnegN : ℝ) / c.SC, (c.LN : ℝ) / (c.LD * c.SC),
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
        (fun r => (r.wN : ℝ))).sum ≤ c.wCap := sd_pack_flat hBins i v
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
    have hr := sd_lam_range hDn hDd hM (hloc' _ (List.get_mem c.edges l)).1
    have hmb := hmbB l
    refine ⟨?_, ?_, ?_, hv _ (List.get_mem c.edges l)⟩
    · show lamCert / ((c.edges.get l).mbB : ℚ) = lamCert / (((sdMb c.mbs _ : ℕ)) : ℚ)
      rw [hmb]
    · show _ ≤ lamGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _
      rw [hmb]
      exact hr.1
    · show lamGW (sdMb c.mbs (((⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length).succ : Fin (c.mbs.length + 1)) : ℕ)) _ _ ≤ _
      rw [hmb]
      exact hr.2
  · intro j
    positivity
  · have : (0 : ℝ) ≤ (c.DnegN : ℝ) / c.SC := by positivity
    have e : -(c.DnegN : ℝ) / c.SC = -((c.DnegN : ℝ) / c.SC) := by ring
    rw [e]; linarith
  · have hLN' : (0 : ℝ) < c.LN := by exact_mod_cast hLN
    have hLD' : (0 : ℝ) < c.LD := by exact_mod_cast hLD
    positivity
  · -- U_miss
    have := sd_umiss_real c hwDen0 (le_of_eq_of_le (sdUmissB_eq c.bins).symm hU)
    rw [sd_sum_get c.edges (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.u : ℚ) : ℝ))]
    exact this
  · -- suffix
    intro r
    have hsuf := sd_suffix_real c hwDen0 r (by
      have := hsufall r r.isLt
      simp only [sdSufClause, decide_eq_true_eq] at this
      exact le_of_le_of_eq this (sdSufRhsB_eq c.bins r))
    have hsplit := sd_suffix_split (L := c.edges.length) (fun l => (c.edges.get l).a)
      (fun l => (⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length))
      (fun l => ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgeQ.sAct : ℚ) : ℝ))
      (fun l => (hspec l).2.1) r
    have hsplit' : (∑ l ∈ univ.filter (fun l : Fin c.edges.length =>
          r ≤ (⟨(c.edges.get l).b, hbK l⟩ : Fin c.mbs.length)),
          ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgeQ.sAct : ℚ) : ℝ)) -
        ∑ l ∈ univ.filter (fun l : Fin c.edges.length => (r : ℕ) + 1 ≤ (c.edges.get l).a),
          ((c.edges.get l).wN : ℝ) / c.wDen * (((c.edges.get l).toEdgeQ.sAct : ℚ) : ℝ) =
        ((c.edges.filter (fun e => Nat.ble e.a r && Nat.ble r e.b)).map
          (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.sAct : ℚ) : ℝ))).sum := by
      rw [← sd_sum_filter_get c.edges (fun e => Nat.ble e.a r && Nat.ble r e.b)
        (fun e => (e.wN : ℝ) / c.wDen * ((e.toEdgeQ.sAct : ℚ) : ℝ))]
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
        ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC = ((sdSumN id (c.nuN.drop r) : ℕ) : ℝ) / c.SC := by
      rw [← Finset.sum_div, sd_sum_getD_filter_ge c.nuN _ hnu r]
    show ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => r ≤ j), ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC +
        -(c.DnegN : ℝ) / c.SC ≤ _
    rw [hL, hsplit']
    exact hsuf
  · intro r
    have hp := sd_prefix_real c hwDen0 hLD r (by
      have := List.all_eq_true.1 hpre r (List.mem_range.2 r.isLt)
      simpa only [Nat.ble_eq] using this)
    have hL : ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => j ≤ r),
        ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC = ((sdSumN id (c.nuN.take ((r : ℕ) + 1)) : ℕ) : ℝ) / c.SC := by
      rw [← Finset.sum_div, sd_sum_getD_filter_le c.nuN _ hnu r]
    show ∑ j ∈ univ.filter (fun j : Fin c.mbs.length => j ≤ r), ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC ≤
      (c.LN : ℝ) / (c.LD * c.SC) * (4 * ((sdMb c.mbs (((r.succ : Fin (c.mbs.length + 1)) : ℕ)) : ℕ) : ℝ))
    rw [hL]
    simpa only [Fin.val_succ, sdMb] using hp
  · have hf := sd_final_real c hwDen0 hLN hLD hfin
    have hs : ∑ j : Fin c.mbs.length, ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC =
        ((sdSumN id c.nuN : ℕ) : ℝ) / c.SC := by
      rw [← Finset.sum_div, sd_sum_getD_all c.nuN _ hnu]
    show 2 * (c.Cn : ℝ) < ((1 - 1 / 100) * (∑ j : Fin c.mbs.length, ((c.nuN.getD j 0 : ℕ) : ℝ) / c.SC) +
      -(c.UN : ℝ) / c.SC + -(c.DnegN : ℝ) / c.SC - (1 - 9 / 10)) / ((c.LN : ℝ) / (c.LD * c.SC))
    rw [hs]
    exact hf

end GwPaper.Sg
