-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.QgLenBlocks

/-!
# Instruction count of the radix-2 FFT (package `QgFftCount`)

Statements. For a list of `2^m` complex registers:
* `evens`/`odds` of a list of length `2 L` have length `L`;
* butterflies on two lists of length `L`: `14 L` instructions, `L` low and `L` high results;
* `fftGen f m xs s` has exactly `7 m 2^m` instructions and `2^m` results.

Source: the quantum-search notes, sect. 2 ("an ordinary radix FFT"); the classical count `(n/2) log₂ n` butterflies of 14 fixed-point
operations each.

Proof plan.
1. `evens`/`odds`: strong induction on the list (two-step recursion), `List.length_cons`, `omega`.
2. `bflyGen`: induction on the first list generalising the second list, `k` and `s`; `cmulC_length`.
3. `fftGen`: induction on `m` generalising `xs`, `s`; `pow_succ`; lengths `2^m` of `evens xs`, `odds xs`; then
   `7 m 2^m + 7 m 2^m + 14 · 2^m = 7 (m+1) 2^{m+1}` (`ring`); results `2^m + 2^m = 2^{m+1}`.
-/

namespace GwPaper.Qg

private theorem qg_evens_odds_aux {β : Type*} : ∀ xs : List β,
    (evens xs).length = (xs.length + 1) / 2 ∧ (odds xs).length = xs.length / 2
  | [] => by simp [evens, odds]
  | [a] => by simp [evens, odds]
  | a :: b :: t => by
    obtain ⟨h1, h2⟩ := qg_evens_odds_aux t
    simp only [evens, odds, List.length_cons]
    constructor <;> omega

theorem evens_odds_length {β : Type*} (xs : List β) (L : ℕ) (h : xs.length = 2 * L) :
    (evens xs).length = L ∧ (odds xs).length = L := by
  obtain ⟨h1, h2⟩ := qg_evens_odds_aux xs
  rw [h] at h1 h2
  constructor <;> omega

private theorem qg_bfly_aux (f M : ℕ) : ∀ (E O : List (ℕ × ℕ)) (k s : ℕ), E.length = O.length →
    (bflyGen f M k E O s).1.length = 14 * E.length ∧ (bflyGen f M k E O s).2.1.length = E.length ∧
    (bflyGen f M k E O s).2.2.length = E.length
  | [], [], k, s, _ => by simp [bflyGen]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | e :: es, o :: os, k, s, h => by
    have h' : es.length = os.length := by simpa using h
    obtain ⟨ih1, ih2, ih3⟩ := qg_bfly_aux f M es os (k + 1) (s + 14) h'
    simp only [bflyGen, List.length_append, cmulC_length, List.length_cons, List.length_nil]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih1]; omega
    · simp [ih2]
    · simp [ih3]

theorem bflyGen_length (f M k : ℕ) (E O : List (ℕ × ℕ)) (h : E.length = O.length) (s : ℕ) :
    (bflyGen f M k E O s).1.length = 14 * E.length ∧ (bflyGen f M k E O s).2.1.length = E.length ∧
    (bflyGen f M k E O s).2.2.length = E.length := by
  exact qg_bfly_aux f M E O k s h

theorem fftGen_length (f m : ℕ) (xs : List (ℕ × ℕ)) (h : xs.length = 2 ^ m) (s : ℕ) :
    (fftGen f m xs s).1.length = 7 * m * 2 ^ m ∧ (fftGen f m xs s).2.length = 2 ^ m := by
  induction m generalizing xs s with
  | zero =>
    simp only [fftGen]
    simp only [pow_zero] at h ⊢
    simp [h]
  | succ m ih =>
    have hxs : xs.length = 2 * 2 ^ m := by rw [h]; ring
    obtain ⟨hE, hO⟩ := evens_odds_length xs (2 ^ m) hxs
    obtain ⟨ihE1, ihE2⟩ := ih (evens xs) hE s
    obtain ⟨ihO1, ihO2⟩ := ih (odds xs) hO (s + (fftGen f m (evens xs) s).1.length)
    obtain ⟨hb1, hb2, hb3⟩ := bflyGen_length f (m + 1) 0 (fftGen f m (evens xs) s).2
      (fftGen f m (odds xs) (s + (fftGen f m (evens xs) s).1.length)).2
      (by rw [ihE2, ihO2]) (s + (fftGen f m (evens xs) s).1.length + (fftGen f m (odds xs) (s + (fftGen f m (evens xs) s).1.length)).1.length)
    simp only [fftGen, List.length_append]
    rw [hb1, hb2, hb3, ihE2, ihO1, ihE1, pow_succ]
    constructor
    · ring
    · ring

end GwPaper.Qg
