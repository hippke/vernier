-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs

/-!
# Sd: per-edge facts from `sdCheckBins` (package)

`sdCheckBins c i₀ bins = true` checks bin `bins[k]` with index `i₀ + k`. Every edge of the concatenation
then satisfies the local clauses with its own index `r.i`, and `i₀ ≤ r.i < i₀ + bins.length`; every bin
passes the packing test.

Proof plans:
* `sdCheckEdgeLocal_spec`: unfold `sdCheckEdgeLocal`; `simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
  Nat.blt_eq]` (or `beq_iff_eq`, `Nat.ble_eq`, `Nat.blt_eq`); the `let`s unfold by `simp only []`/`dsimp only`.
* `sdCheckBins_local`: induction on `bins` generalising `i₀`; `sdCheckBins`, `List.flatten_cons`,
  `List.mem_append`; in bin `bin` with index `i₀`, `List.all_eq_true` gives `sdCheckEdgeLocal c i₀ r`, whose
  spec gives `r.i = i₀`; rewrite. For the tail use the IH at `i₀ + 1` and `omega`.
* `sdCheckBins_bin`: same induction; returns, for the bin containing index `i`, the bin itself:
  `∃ bin, (∀ r ∈ bin, r.i = i) ∧ sdCheckPackBin c.wCap bin = true ∧
   ∀ r ∈ bins.flatten, r.i = i → r ∈ bin` (edges of other bins have other indices), or no edge has index `i`.
  Stated below as a disjunction-free form: there is a sublist `bin` (`bin = []` when `i` is out of range).
-/

namespace GwPaper.Sg

theorem sdCheckEdgeLocal_spec {c : SdCert} {i : ℕ} {r : SdEdge} (h : sdCheckEdgeLocal c i r = true) :
    r.i = i ∧ r.a ≤ r.b ∧ r.b < c.mbs.length ∧ r.mbB = c.mbs.getD r.b 0 ∧
    r.lamLoN * (296000 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) ≤
      2 ^ 32 * 15 * (c.Dd * c.Dd) * sdGpoly c.M i r.mbB ∧
    2 ^ 32 * 15 * (c.Dd * c.Dd) * sdGpoly c.M (i + 1) r.mbB ≤
      r.lamHiN * (296000 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) := by
  unfold sdCheckEdgeLocal at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem sdCheckBins_local {c : SdCert} {i₀ : ℕ} {bins : List (List SdEdge)}
    (h : sdCheckBins c i₀ bins = true) :
    ∀ r ∈ bins.flatten, sdCheckEdgeLocal c r.i r = true ∧ i₀ ≤ r.i ∧ r.i < i₀ + bins.length := by
  induction bins generalizing i₀ with
  | nil =>
    intro r hr
    simp at hr
  | cons bin rest ih =>
    simp only [sdCheckBins, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hall, _⟩, hrest⟩ := h
    intro r hr
    rw [List.flatten_cons, List.mem_append] at hr
    rcases hr with hr | hr
    · have e := hall r hr
      have hi : r.i = i₀ := (sdCheckEdgeLocal_spec e).1
      refine ⟨?_, by omega, ?_⟩
      · rw [hi]; exact e
      · simp only [List.length_cons]; omega
    · obtain ⟨e, h1, h2⟩ := ih hrest r hr
      refine ⟨e, by omega, ?_⟩
      simp only [List.length_cons] at h2 ⊢
      omega

theorem sdCheckBins_bin {c : SdCert} {i₀ : ℕ} {bins : List (List SdEdge)}
    (h : sdCheckBins c i₀ bins = true) (i : ℕ) :
    ∃ bin : List SdEdge, sdCheckPackBin c.wCap bin = true ∧ (∀ r ∈ bin, r.i = i) ∧
      bins.flatten.filter (fun r => Nat.beq r.i i) = bin := by
  induction bins generalizing i₀ with
  | nil =>
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [sdCheckPackBin]
    · intro r hr
      simp at hr
    · simp
  | cons bin0 rest ih =>
    simp only [sdCheckBins, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hall, hpack⟩, hrest⟩ := h
    have hloc := sdCheckBins_local hrest
    rw [List.flatten_cons, List.filter_append]
    by_cases hi : i = i₀
    · subst hi
      have hbin : ∀ r ∈ bin0, r.i = i := fun r hr => (sdCheckEdgeLocal_spec (hall r hr)).1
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
        have := (sdCheckEdgeLocal_spec (hall r hr)).1
        simp only [Nat.beq_eq]
        omega
      obtain ⟨bin, hp, hb, hf⟩ := ih hrest
      exact ⟨bin, hp, hb, by rw [hbin0, hf, List.nil_append]⟩

end GwPaper.Sg
