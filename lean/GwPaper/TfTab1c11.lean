-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfNcEval
import GwPaper.TfData
import GwPaper.TfDefs

/-!
# Tf package `TfTab1c11` (numeric leaf: stage-1 table chunk 11, entries 2200..2352)

Statement: every entry `(Ln, Tn)` of `tfTab1c11` satisfies `ncCdf 2 (Ln/2^20) x_1 ≤ Tn/2^64` (non-central
chi-square CDF, dof 4, threshold `x_1 = 13085554122172692/10 ^ 14`). mpmath 50-digit values
(`T = ⌈value · 2^64 (1 + 1e-12)⌉ + 1`, truncation at `J ≤ 444` checked against `2J` to 1e-30).

Proof plan (~10 lines; kernel ~1-2 min, < 6 GB: a 400-entry chunk with J = 444 took 152 s): 
`have h := tf_tabOk_sound 448 2 444 13085554122172692 (10 ^ 14) (by norm_num) (by norm_num) tfTab1c11 (by decide +kernel)`;
`intro e he; have := h e he; simpa [tfX, tfDk, tfTwo] using this` (the cast `((xn : ℕ) : ℝ) / ((xd : ℕ) : ℝ) = tfX 1`
by `push_cast; norm_num [tfX, tfTwo]`). If the kernel needs more than the cap, split the chunk with `List.take/drop`
(`List.mem_append`, `List.take_append_drop`) into two `decide`s.
-/

namespace GwPaper.Ct

private lemma tf1c11_ok : tfTabOk 448 2 444 13085554122172692 (10 ^ 14) tfTab1c11 = true := by
  decide +kernel

theorem tf_tab1c11 : ∀ e ∈ tfTab1c11,
    ncCdf (tfDk 1) ((e.1 : ℝ) / 2 ^ 20) (tfX 1) ≤ (e.2 : ℝ) / 2 ^ 64 := by
  have h := tf_tabOk_sound 448 2 444 13085554122172692 (10 ^ 14) (by norm_num) (by norm_num) tfTab1c11 tf1c11_ok
  intro e he
  have h2 := h e he
  have hd : tfDk 1 = 2 := by simp [tfDk, tfTwo]
  have hx : tfX 1 = ((13085554122172692 : ℕ) : ℝ) / ((10 ^ 14 : ℕ) : ℝ) := by
    norm_num [tfX, tfTwo]
  rw [hd, hx]
  exact h2

end GwPaper.Ct
