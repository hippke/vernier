-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SdSoundBins
import GwPaper.SdSoundPack
import GwPaper.SpShadow

/-!
# SpSoundBins

Per-edge facts and packing from `spCheckBins` (copy of `SdSoundBins`).
Plan: `Bool.and_eq_true`, `List.all_eq_true`, induction on the bins; packing per bin via Sd's `sd_pack_bin` on the
shadow bin (`List.map`, `List.filter_map`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem spCheckEdgeLocal_spec {c : SpCert} {i : ℕ} {r : SpEdge} (h : spCheckEdgeLocal c i r = true) :
    r.i = i ∧ r.a ≤ r.b ∧ r.b < c.mbs.length ∧ r.mbB = c.mbs.getD r.b 0 ∧ i < c.M := by
  unfold spCheckEdgeLocal at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem spCheckBins_local {c : SpCert} {i₀ : ℕ} {bins : List (List SpEdge)} (h : spCheckBins c i₀ bins = true) :
    ∀ r ∈ bins.flatten, spCheckEdgeLocal c r.i r = true ∧ i₀ ≤ r.i ∧ r.i < i₀ + bins.length := by
  induction bins generalizing i₀ with
  | nil =>
    intro r hr
    simp at hr
  | cons bin rest ih =>
    simp only [spCheckBins, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hall, _⟩, hrest⟩ := h
    intro r hr
    rw [List.flatten_cons, List.mem_append] at hr
    rcases hr with hr | hr
    · have e := hall r hr
      have hi : r.i = i₀ := (spCheckEdgeLocal_spec e).1
      refine ⟨?_, by omega, ?_⟩
      · rw [hi]; exact e
      · simp only [List.length_cons]; omega
    · obtain ⟨e, h1, h2⟩ := ih hrest r hr
      refine ⟨e, by omega, ?_⟩
      simp only [List.length_cons] at h2 ⊢
      omega

theorem spCheckBins_bin {c : SpCert} {i₀ : ℕ} {bins : List (List SpEdge)}
    (h : spCheckBins c i₀ bins = true) (i : ℕ) :
    ∃ bin : List SpEdge, sdCheckPackBin c.wCap (bin.map SpEdge.toSd) = true ∧ (∀ r ∈ bin, r.i = i) ∧
      bins.flatten.filter (fun r => Nat.beq r.i i) = bin := by
  induction bins generalizing i₀ with
  | nil =>
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [sdCheckPackBin]
    · intro r hr
      simp at hr
    · simp
  | cons bin0 rest ih =>
    simp only [spCheckBins, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hall, hpack⟩, hrest⟩ := h
    have hloc := spCheckBins_local hrest
    rw [List.flatten_cons, List.filter_append]
    by_cases hi : i = i₀
    · subst hi
      have hbin : ∀ r ∈ bin0, r.i = i := fun r hr => (spCheckEdgeLocal_spec (hall r hr)).1
      have hrest0 : List.filter (fun r => Nat.beq r.i i) rest.flatten = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have := (hloc r hr).2.1
        simp only [Nat.beq_eq]
        omega
      refine ⟨bin0, hpack, hbin, ?_⟩
      rw [hrest0, List.filter_eq_self.2 (fun r hr => by simp [hbin r hr]), List.append_nil]
    · have hbin0 : List.filter (fun r => Nat.beq r.i i) bin0 = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have := (spCheckEdgeLocal_spec (hall r hr)).1
        simp only [Nat.beq_eq]
        omega
      obtain ⟨bin, hp, hb, hf⟩ := ih hrest
      exact ⟨bin, hp, hb, by rw [hbin0, hf, List.nil_append]⟩

theorem sp_pack_flat {c : SpCert} {i₀ : ℕ} {bins : List (List SpEdge)} (h : spCheckBins c i₀ bins = true) (i v : ℕ) :
    ((bins.flatten.filter (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))).map
      (fun r => (r.wN : ℝ))).sum ≤ c.wCap := by
  obtain ⟨bin, hp, _, hf⟩ := spCheckBins_bin h i
  have key : bins.flatten.filter (fun r => Nat.beq r.i i && (Nat.ble r.a v && Nat.ble v r.b))
      = bin.filter (fun r => Nat.ble r.a v && Nat.ble v r.b) := by
    rw [← hf, List.filter_filter]
    apply List.filter_congr
    intro r _
    simp only [Bool.and_comm]
  rw [key]
  have hsd := sd_pack_bin hp v
  simpa [List.filter_map, List.map_map, Function.comp_def, SpEdge.toSd] using hsd

end GwPaper.Sp
