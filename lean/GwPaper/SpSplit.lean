-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SpDefs
import GwPaper.SdSplit

/-!
# SpSplit

Joining separate kernel checks of `spCheckBins` (copy of `SdSplit`).
-/

set_option linter.unusedVariables false

noncomputable section

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

theorem spCheckBins_append (c : SpCert) (i : ℕ) (l₁ l₂ : List (List SpEdge)) :
    spCheckBins c i (l₁ ++ l₂) = (spCheckBins c i l₁ && spCheckBins c (i + l₁.length) l₂) := by
  induction l₁ generalizing i with
  | nil => simp [spCheckBins]
  | cons bin rest ih =>
    simp only [List.cons_append, spCheckBins, List.length_cons, ih, Bool.and_assoc]
    rw [show i + 1 + rest.length = i + (rest.length + 1) by omega]

theorem spCheckBins_chunks (c : SpCert) (chs : List (List (List SpEdge))) (i B : ℕ)
    (hlen : chs.map List.length = List.replicate chs.length B)
    (hch : ∀ k (hk : k < chs.length), spCheckBins c (i + k * B) chs[k] = true) :
    spCheckBins c i chs.flatten = true := by
  induction chs generalizing i with
  | nil => simp [spCheckBins]
  | cons ch rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at hlen
    obtain ⟨hl1, hl2⟩ := hlen
    have h0 : spCheckBins c i ch = true := by
      have h := hch 0 (by simp)
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have hrest := ih (i + B) hl2 (fun k hk => by
      have h := hch (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rw [Nat.add_mul, Nat.one_mul, show i + (k * B + B) = i + B + k * B by omega] at h
      exact h)
    rw [List.flatten_cons, spCheckBins_append, hl1, h0, hrest]
    rfl

end GwPaper.Sp
