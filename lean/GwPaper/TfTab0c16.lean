-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfNcEval
import GwPaper.TfData
import GwPaper.TfDefs

/-!
# Tf package `TfTab0c16` (numeric leaf: stage-0 table chunk 16, entries 3200..3267)

Statement: every entry `(Ln, Tn)` of `tfTab0c16` satisfies `ncCdf 18 (Ln/2^20) x_0 ≤ Tn/2^64` (non-central
chi-square CDF, dof 36, threshold `x_0 = 85471065/10 ^ 6`). mpmath 50-digit values
(`T = ⌈value · 2^64 (1 + 1e-12)⌉ + 1`, truncation at `J ≤ 328` checked against `2J` to 1e-30).

Proof plan (~10 lines; kernel ~1-2 min, < 6 GB: a 400-entry chunk with J = 444 took 152 s): 
`have h := tf_tabOk_sound 448 18 328 85471065 (10 ^ 6) (by norm_num) (by norm_num) tfTab0c16 (by decide +kernel)`;
`intro e he; have := h e he; simpa [tfX, tfDk, tfTwo] using this` (the cast `((xn : ℕ) : ℝ) / ((xd : ℕ) : ℝ) = tfX 0`
by `push_cast; norm_num [tfX, tfTwo]`). If the kernel needs more than the cap, split the chunk with `List.take/drop`
(`List.mem_append`, `List.take_append_drop`) into two `decide`s.
-/

namespace GwPaper.Ct

theorem tf_tab0c16 : ∀ e ∈ tfTab0c16,
    ncCdf (tfDk 0) ((e.1 : ℝ) / 2 ^ 20) (tfX 0) ≤ (e.2 : ℝ) / 2 ^ 64 := by
  have key : ∀ e ∈ tfTab0c16,
      ncCdf 18 ((e.1 : ℝ) / 2 ^ 20) (((85471065 : ℕ) : ℝ) / ((10 ^ 6 : ℕ) : ℝ)) ≤ (e.2 : ℝ) / 2 ^ 64 :=
    tf_tabOk_sound 448 18 328 85471065 (10 ^ 6) (by norm_num) (by norm_num) tfTab0c16 (by decide +kernel)
  have hd : tfDk 0 = 18 := rfl
  have hx : tfX 0 = ((85471065 : ℕ) : ℝ) / ((10 ^ 6 : ℕ) : ℝ) := by
    norm_num [tfX, tfTwo]
  intro e he
  rw [hd, hx]
  exact key e he

end GwPaper.Ct
