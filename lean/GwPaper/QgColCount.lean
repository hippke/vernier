-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgFftCount

/-!
# Instruction counts of the two column programs (package `QgColCount`)

Statements.
* `colProg n1 n2 N m d f` has exactly `colOps N m d` instructions if `N ≤ 2^m`;
* `blockGen` (with `Bs ≥ 1`): `H (Bs (27 + 8d) + 4 (Bs - 1))` instructions and `H` block sums per channel;
* `passGen` (block-sum lists of length `H ≤ 2^m`): `cnt (20H + 4(2^m - H) + 14 m 2^m + 1 + 11·2^m + 1)`;
* `growProg n1 n2 H Bs Rr m d f` has exactly `growOps H Bs Rr m d` instructions if `1 ≤ Bs` and `H ≤ 2^m`.

Source: the quantum-search notes, sect. 2 (fixed rate) and sect. 4 (growing spans).

Proof plan.
1. `colProg`: unfold, `List.length_append`; `samplesGen_length` (`N` results per channel), `padGen_length`
   (`2^m - N`), so each FFT input has length `N + (2^m - N) = 2^m` (`Nat.add_sub_cancel'`), `fftGen_length`,
   `powGen_length` (`2^m`), `validGen_length`; `colOps`, `ring`/`omega`.
2. `blockGen`: induction on `H` generalising `j0`, `s`; inner `accum` by induction on its count (`sampleGen_length`,
   `+4` per accumulated sample).
3. `passGen`: induction on `cnt`; `rotGen_length`, `padGen_length`, `fftGen_length`, `powGen_length`.
4. `growProg`: unfold and combine 2, 3, `validGen_length`; `growOps`, `ring`; note `H · Bs · (27+8d) + 4 H (Bs - 1)`.
-/

namespace GwPaper.Qg

private theorem qgcc_accum_length (d f b k : ℕ) : ∀ (c j : ℕ) (u0 u1 : ℕ × ℕ) (t : ℕ),
    (blockGen.accum d f b k c j u0 u1 t).1.length = c * (27 + 8 * d + 4) := by
  intro c
  induction c with
  | zero => intro j u0 u1 t; simp [blockGen.accum]
  | succ c ih =>
    intro j u0 u1 t
    have hq := sampleGen_length d f j b k t
    have := ih (j + 1) ((t + (sampleGen d f j b k t).1.length, t + (sampleGen d f j b k t).1.length + 1))
      ((t + (sampleGen d f j b k t).1.length + 2, t + (sampleGen d f j b k t).1.length + 3))
      (t + (sampleGen d f j b k t).1.length + 4)
    simp only [blockGen.accum, List.length_append, List.length_cons, List.length_nil]
    rw [this, hq]
    ring

theorem colProg_length (n1 n2 N m d f : ℕ) (hN : N ≤ 2 ^ m) :
    (colProg n1 n2 N m d f).length = colOps N m d := by
  obtain ⟨hs1, hs2, hs3⟩ := samplesGen_length d f 0 1 N 0 2
  have hP : ∀ s, (padGen (2 ^ m - N) s).1.length = 4 * (2 ^ m - N) := fun s => (padGen_length _ s).1
  obtain ⟨-, hp2, hp3⟩ := padGen_length (2 ^ m - N) (2 + (samplesGen d f 0 1 N 0 2).1.length)
  have hl0 : ((samplesGen d f 0 1 N 0 2).2.1 ++ (padGen (2 ^ m - N) (2 + (samplesGen d f 0 1 N 0 2).1.length)).2.1).length = 2 ^ m := by
    rw [List.length_append, hs2, hp2]; omega
  have hl1 : ((samplesGen d f 0 1 N 0 2).2.2 ++ (padGen (2 ^ m - N) (2 + (samplesGen d f 0 1 N 0 2).1.length)).2.2).length = 2 ^ m := by
    rw [List.length_append, hs3, hp3]; omega
  have hF0 := fftGen_length f m _ hl0
  have hF1 := fftGen_length f m _ hl1
  simp only [colProg, colOps, List.length_append, List.length_cons, List.length_nil, validGen_length, hP,
    (hF0 _).1, (hF1 _).1]
  rw [powGen_length _ _ (by rw [(hF0 _).2, (hF1 _).2]), (hF0 _).2, hs1]
  omega

theorem blockGen_length (d f b k Bs : ℕ) (hBs : 1 ≤ Bs) (H j0 s : ℕ) :
    (blockGen d f b k Bs H j0 s).1.length = H * (Bs * (27 + 8 * d) + 4 * (Bs - 1)) ∧
    (blockGen d f b k Bs H j0 s).2.1.length = H ∧ (blockGen d f b k Bs H j0 s).2.2.length = H := by
  induction H generalizing j0 s with
  | zero => simp [blockGen]
  | succ H ih =>
    obtain ⟨h1, h2, h3⟩ := ih (j0 + Bs) (s + (sampleGen d f j0 b k s).1.length +
      (blockGen.accum d f b k (Bs - 1) (j0 + 1) (sampleGen d f j0 b k s).2.1 (sampleGen d f j0 b k s).2.2
        (s + (sampleGen d f j0 b k s).1.length)).1.length)
    have ha := sampleGen_length d f j0 b k s
    have hc := qgcc_accum_length d f b k (Bs - 1) (j0 + 1) (sampleGen d f j0 b k s).2.1
      (sampleGen d f j0 b k s).2.2 (s + (sampleGen d f j0 b k s).1.length)
    rw [blockGen.eq_2]
    simp only [List.length_append, List.length_cons]
    refine ⟨?_, by omega, by omega⟩
    simp only [ha] at h1 hc ⊢
    rw [h1, hc]
    obtain ⟨B, rfl⟩ : ∃ B, Bs = B + 1 := ⟨Bs - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

theorem passGen_length (f m H : ℕ) (U0 U1 : List (ℕ × ℕ)) (h0 : U0.length = H) (h1 : U1.length = H)
    (hH : H ≤ 2 ^ m) (cnt r0 g s : ℕ) :
    (passGen f m H U0 U1 cnt r0 g s).1.length =
      cnt * (20 * H + 4 * (2 ^ m - H) + 2 * (7 * m * 2 ^ m) + 1 + 11 * 2 ^ m + 1) := by
  induction cnt generalizing r0 g s with
  | zero => simp [passGen]
  | succ cnt ih =>
    have hU : U0.length = U1.length := by omega
    obtain ⟨hr1, hr2, hr3⟩ := rotGen_length f r0 0 U0 U1 hU s
    have hP : ∀ s, (padGen (2 ^ m - H) s).1.length = 4 * (2 ^ m - H) := fun s => (padGen_length _ s).1
    obtain ⟨-, hp2, hp3⟩ := padGen_length (2 ^ m - H) (s + (rotGen f r0 0 U0 U1 s).1.length)
    have hl0 : ((rotGen f r0 0 U0 U1 s).2.1 ++ (padGen (2 ^ m - H) (s + (rotGen f r0 0 U0 U1 s).1.length)).2.1).length = 2 ^ m := by
      rw [List.length_append, hr2, hp2]; omega
    have hl1 : ((rotGen f r0 0 U0 U1 s).2.2 ++ (padGen (2 ^ m - H) (s + (rotGen f r0 0 U0 U1 s).1.length)).2.2).length = 2 ^ m := by
      rw [List.length_append, hr3, hp3]; omega
    have hF0 := fftGen_length f m _ hl0
    have hF1 := fftGen_length f m _ hl1
    simp only [passGen, List.length_append, List.length_cons, List.length_nil, hP,
      (hF0 _).1, (hF1 _).1]
    rw [powGen_length _ _ (by rw [(hF0 _).2, (hF1 _).2]), (hF0 _).2, ih, hr1]
    rw [add_mul, one_mul, h0]
    omega

theorem growProg_length (n1 n2 H Bs Rr m d f : ℕ) (hBs : 1 ≤ Bs) (hH : H ≤ 2 ^ m) :
    (growProg n1 n2 H Bs Rr m d f).length = growOps H Bs Rr m d := by
  obtain ⟨hb1, hb2, hb3⟩ := blockGen_length d f 0 1 Bs hBs H 0 2
  have := passGen_length f m H (blockGen d f 0 1 Bs H 0 2).2.1 (blockGen d f 0 1 Bs H 0 2).2.2 hb2 hb3 hH Rr 0
  simp only [growProg, growOps, List.length_append, List.length_cons, List.length_nil, validGen_length]
  rw [this, hb1]
  have : H * (Bs * (27 + 8 * d) + 4 * (Bs - 1)) = H * Bs * (27 + 8 * d) + 4 * H * (Bs - 1) := by ring
  rw [this]
  omega

end GwPaper.Qg
