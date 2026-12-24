-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdDefs

/-!
# Sd: splitting the dual checker into separate kernel checks (package)

`sdCheckBins` over concatenated bin lists and `sdSufFrom` over adjacent cut blocks split into conjunctions,
so that a certificate file checks each data chunk and each block of suffix cuts in its own `decide +kernel`
(one kernel run over all ~5000 edges exceeds the 6 GB cap, measured). `sdSufFrom_spec` is the meaning used by
`sdCheck_sound`.

Proof plans:
* `sdCheckBins_append`: induction on `l₁` generalising `i`; `sdCheckBins`, `List.cons_append`,
  `Bool.and_assoc`, `List.length_cons`, `Nat.add_succ`/`omega` for the index.
* `sdSufFrom_add`: induction on `n` generalising `r₀`; `sdSufFrom`, `Bool.and_assoc`, `Nat.succ_add`,
  `Nat.add_assoc` (index `r₀ + 1 + n = r₀ + (n + 1)`).
* `sdCheckBins_chunks`: induction on `chs` generalising `i`; `List.flatten_cons`, `sdCheckBins_append`;
  the head chunk has length `B` (from `hlen`, `List.map_cons`, `List.replicate_succ`), the tail uses the IH at
  `i + B` with `hch (k + 1)` (`Nat.succ_mul`, `Nat.add_assoc`).
* `sdSufFrom_blocks`: induction on `nb`; `Nat.succ_mul`, `sdSufFrom_add`.
* `sdSufFrom_spec`: induction on `n` generalising `r₀`; `Bool.and_eq_true`; `omega` for the index ranges.
-/

namespace GwPaper.Sg

theorem sdCheckBins_append (c : SdCert) (i : ℕ) (l₁ l₂ : List (List SdEdge)) :
    sdCheckBins c i (l₁ ++ l₂) = (sdCheckBins c i l₁ && sdCheckBins c (i + l₁.length) l₂) := by
  induction l₁ generalizing i with
  | nil => simp [sdCheckBins]
  | cons bin rest ih =>
    simp only [List.cons_append, sdCheckBins, List.length_cons, ih, Bool.and_assoc]
    rw [show i + 1 + rest.length = i + (rest.length + 1) by omega]

theorem sdSufFrom_add (c : SdCert) (r₀ n m : ℕ) :
    sdSufFrom c r₀ (n + m) = (sdSufFrom c r₀ n && sdSufFrom c (r₀ + n) m) := by
  induction n generalizing r₀ with
  | zero => simp [sdSufFrom]
  | succ n ih =>
    rw [Nat.succ_add, sdSufFrom, sdSufFrom, ih, Bool.and_assoc,
      show r₀ + 1 + n = r₀ + (n + 1) by omega]

theorem sdSufFrom_spec (c : SdCert) (r₀ n : ℕ) :
    sdSufFrom c r₀ n = true ↔ ∀ r, r₀ ≤ r → r < r₀ + n → sdSufClause c r = true := by
  induction n generalizing r₀ with
  | zero =>
    constructor
    · intro _ r h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    rw [sdSufFrom, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hA, hB⟩ r h1 h2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h; exact hA
      · exact hB r (by omega) (by omega)
    · intro H
      exact ⟨H r₀ le_rfl (by omega), fun r h1 h2 => H r (by omega) (by omega)⟩

theorem sdCheckBins_chunks (c : SdCert) (chs : List (List (List SdEdge))) (i B : ℕ)
    (hlen : chs.map List.length = List.replicate chs.length B)
    (hch : ∀ k (hk : k < chs.length), sdCheckBins c (i + k * B) chs[k] = true) :
    sdCheckBins c i chs.flatten = true := by
  induction chs generalizing i with
  | nil => simp [sdCheckBins]
  | cons ch rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at hlen
    obtain ⟨hl1, hl2⟩ := hlen
    have h0 : sdCheckBins c i ch = true := by
      have h := hch 0 (by simp)
      simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have hrest := ih (i + B) hl2 (fun k hk => by
      have h := hch (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      rw [Nat.add_mul, Nat.one_mul, show i + (k * B + B) = i + B + k * B by omega] at h
      exact h)
    rw [List.flatten_cons, sdCheckBins_append, hl1, h0, hrest]
    rfl

theorem sdSufFrom_blocks (c : SdCert) (r₀ B nb : ℕ)
    (hb : ∀ k, k < nb → sdSufFrom c (r₀ + k * B) B = true) :
    sdSufFrom c r₀ (nb * B) = true := by
  induction nb with
  | zero => simp [sdSufFrom]
  | succ nb ih =>
    rw [Nat.add_mul, Nat.one_mul, sdSufFrom_add, ih (fun k hk => hb k (by omega)), hb nb (by omega)]
    rfl

end GwPaper.Sg
