-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgProgDefs

/-!
# Instruction counts of the building blocks (package `QgLenBlocks`)

Statements: exact numbers of instructions (and of result registers) of `cmulC` (10), `phaseGen` (5),
`hornerGen` (`4 i`), `polyGen` (`1 + 4 d`), `sampleGen` (`27 + 8 d`), `samplesGen` (`cnt (27 + 8 d)`, `cnt` results per
channel), `padGen` (`4 cnt`, `cnt` results per channel), `powGen` (`11 L` for two lists of length `L`), `validGen`
(10), `rotGen` (`20 L`, `L` results per channel).

Source: definitions in `QgProgDefs`.

Proof plan. Each by `rfl`/`simp [cmulC, phaseGen, …]` or induction on the recursion argument (`hornerGen`, `samplesGen`,
`padGen`: induction on the count generalising the start index; `powGen`, `rotGen`: induction on the first list
generalising the second, the index and the start), with `List.length_append`, `List.length_cons`, `ring`/`omega`.
-/

namespace GwPaper.Qg

theorem cmulC_length {K : Type*} (f : ℕ) (cr ci : K) (xr xi s : ℕ) : (cmulC f cr ci xr xi s).1.length = 10 := by
  simp [cmulC]

theorem phaseGen_length (j b k s : ℕ) : (phaseGen j b k s).1.length = 5 := by
  simp [phaseGen]

theorem hornerGen_length (coef : ℕ → CK) (φ f i acc s : ℕ) : (hornerGen coef φ f i acc s).1.length = 4 * i := by
  induction i generalizing acc s with
  | zero => simp [hornerGen]
  | succ i ih =>
    simp only [hornerGen, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem polyGen_length (coef : ℕ → CK) (d φ f s : ℕ) : (polyGen coef d φ f s).1.length = 1 + 4 * d := by
  simp only [polyGen, List.length_append, List.length_cons, List.length_nil, hornerGen_length]

theorem sampleGen_length (d f j b k s : ℕ) : (sampleGen d f j b k s).1.length = 27 + 8 * d := by
  simp only [sampleGen, phaseGen, List.length_append, polyGen, cmulC, hornerGen_length,
    List.length_cons, List.length_nil]
  omega

theorem samplesGen_length (d f b k cnt j0 s : ℕ) :
    (samplesGen d f b k cnt j0 s).1.length = cnt * (27 + 8 * d) ∧
    (samplesGen d f b k cnt j0 s).2.1.length = cnt ∧ (samplesGen d f b k cnt j0 s).2.2.length = cnt := by
  induction cnt generalizing j0 s with
  | zero => simp [samplesGen]
  | succ cnt ih =>
    obtain ⟨h1, h2, h3⟩ := ih (j0 + 1) (s + (sampleGen d f j0 b k s).1.length)
    have ha : (sampleGen d f j0 b k s).1.length = 27 + 8 * d := sampleGen_length d f j0 b k s
    simp only [samplesGen, List.length_append, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, ha]; ring
    · omega
    · omega

theorem padGen_length (cnt s : ℕ) :
    (padGen cnt s).1.length = 4 * cnt ∧ (padGen cnt s).2.1.length = cnt ∧ (padGen cnt s).2.2.length = cnt := by
  induction cnt generalizing s with
  | zero => simp [padGen]
  | succ cnt ih =>
    obtain ⟨h1, h2, h3⟩ := ih (s + 4)
    simp only [padGen, List.length_append, List.length_cons, List.length_nil]
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem powGen_length (ys0 ys1 : List (ℕ × ℕ)) (h : ys0.length = ys1.length) (acc s : ℕ) :
    (powGen ys0 ys1 acc s).1.length = 11 * ys0.length := by
  induction ys0 generalizing ys1 acc s with
  | nil =>
    cases ys1 with
    | nil => simp [powGen]
    | cons y ys => simp at h
  | cons y0 ys0 ih =>
    cases ys1 with
    | nil => simp at h
    | cons y1 ys1 =>
      have h' : ys0.length = ys1.length := by simpa using h
      have := ih (ys1 := ys1) (h := h') (acc := s + 10) (s := s + 11)
      simp only [powGen, List.length_append, List.length_cons, List.length_nil]
      omega

theorem validGen_length (b k acc s : ℕ) : (validGen b k acc s).length = 10 := by
  simp [validGen]

theorem rotGen_length (f r h : ℕ) (U0 U1 : List (ℕ × ℕ)) (hU : U0.length = U1.length) (s : ℕ) :
    (rotGen f r h U0 U1 s).1.length = 20 * U0.length ∧ (rotGen f r h U0 U1 s).2.1.length = U0.length ∧
    (rotGen f r h U0 U1 s).2.2.length = U0.length := by
  induction U0 generalizing U1 h s with
  | nil =>
    cases U1 with
    | nil => simp [rotGen]
    | cons y ys => simp at hU
  | cons u0 us0 ih =>
    cases U1 with
    | nil => simp at hU
    | cons u1 us1 =>
      have hU' : us0.length = us1.length := by simpa using hU
      obtain ⟨h1, h2, h3⟩ := ih (U1 := us1) (hU := hU') (h := h + 1) (s := s + 20)
      simp only [rotGen, cmulC, List.length_append, List.length_cons, List.length_nil]
      refine ⟨?_, ?_, ?_⟩ <;> omega

end GwPaper.Qg
