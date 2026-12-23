-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.Box8Defs
import GwExponent.Algebra.ProdDefs

/-!
# Frame estimate for interval windows at any position (part `Win`): shared definitions

Sources: `FACTORS.md` sect. 1, Lemma 1.1 (c) (off-centre windows), and the
part-C route of `Box8Defs` (the design report).
Definitions only, no theorems.

## Mathematical content of part `Win`

A window is an interval of `nA` consecutive sample indices `[a, a + nA)` of the `n = m³`-grid, at any position
(`a + nA ≤ n`; no parity or cube condition). Claim (FACTORS Lemma 1.1 (c)): with `ρ = nA/n`,
  `Fr_k(A) ≤ C (ρ h²)^k / (ρ⁶ n²)` for every `k ≥ 8`.
FACTORS derives it from a continuous density bound in sheared coordinates `t = t₀ + s`; part `Prod`
(the design report, finding 3) found that the native-box covering of the centred proof loses a power of `n`
off centre.

**Route used here (no shear at all).** Run the part-C box count in the ORIGINAL moment coordinates
`(t, t², t³)`. The box of the frame estimate is axis-parallel there, and every ingredient of the part-C proof is
translation invariant or only gains from the window:
* the Jacobian of the triple map `G3` is a Vandermonde determinant (depends only on differences of times), and the
  triple count `triple_count` holds for any `1/n`-separated triple set in `[-1/2, 1/2]³`; so the fibre bound
  `fiber_card` (`Ktri n⁴ / (4^i 2^j)`) is unchanged;
* the "others" 5-tuple has its first entry in the window: `nA` choices instead of `n`
  (`4 nA 2^{i+1} 8^{j+1}` instead of `4 n 2^{i+1} 8^{j+1}`);
* the diameter of a window tuple is `< nA`, so the dyadic scale `i` runs only to `log₂ nA`, and the double sum is
  `≤ 2 nA / 3` instead of `2n/3`;
* degenerate tuples: `256 nA²`.
Result: at most `Ksort n⁴ nA²` sorted window tuples per real box, `Cbox8 n⁴ nA² = Cbox8 ρ² n⁶` per torus box,
**uniformly in the window position**, with the same constant `Cbox8` as the full grid (the centred proof of
`ProdWinBox` has `64 Cbox8`). The frame estimate follows from `frame_of_boxCount` exactly as in `ProdWinFrame`.

Translation invariance is used through the shift `tshift a l = l - a` (natural subtraction; all entries `≥ a`):
sortedness, degeneracy, types `Typ8` and gap vectors are unchanged, and the shifted tuple lies in the grid of
`nA` points, so the part-C lemmas `degen_card`, `cover_typ`, `oset5_card` apply with `n := nA`.

## Conventions

* `wgrid8 a nA`: 8-tuples of natural numbers with every entry in `[a, a + nA)`.
* `wcnt8`, `wscnt8`, `wtset8`: the part-C counts `cnt8`, `scnt8`, `tset8` with `grid8 n` replaced by
  `wgrid8 a nA` (times still `tq n`, i.e. the times of the full `n`-grid).
* `woset5 n a nA i j`: admissible "others" 5-tuples (`oset5 n i j`) with all entries in the window.
* `IntL m a nA`: the sample indices of the window (letter type of the frame estimate);
  `intSet m a nA`: its letters in `CIdx m` (both quadratures); `intEmb` the embedding
  `IntL m a nA × Fin 2 → CIdx m`, `(l, q) ↦ (l.1, q)` (letter type `L × Fin 2` of `phaseMean`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Shift of a tuple of natural numbers by `a` (entrywise `l s - a`). -/
def tshift {k : ℕ} (a : ℕ) (l : Fin k → ℕ) : Fin k → ℕ := fun s => l s - a

/-- 8-tuples with all entries in the window `[a, a + nA)`. -/
def wgrid8 (a nA : ℕ) : Finset (Fin 8 → ℕ) := Fintype.piFinset fun _ => Ico a (a + nA)

/-- Number of window 8-tuples in a real box (times of the `n`-grid). -/
noncomputable def wcnt8 (n a nA : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) : ℕ :=
  ((wgrid8 a nA).filter fun l => inBox c w (mom8 n e l)).card

/-- Number of sorted window 8-tuples in a real box. -/
noncomputable def wscnt8 (n a nA : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) : ℕ :=
  ((wgrid8 a nA).filter fun l => Sorted8 l ∧ inBox c w (mom8 n e l)).card

/-- Sorted window tuples in the box of type `(p, i, j)`. -/
noncomputable def wtset8 (n a nA : ℕ) (e : Fin 8 → Bool) (c w : Fin 3 → ℝ) (p : Fin 8) (i j : ℕ) :
    Finset (Fin 8 → ℕ) :=
  (wgrid8 a nA).filter fun l => Sorted8 l ∧ inBox c w (mom8 n e l) ∧ Typ8 p i j l

/-- Admissible "others" 5-tuples with all entries in the window. -/
def woset5 (n a nA i j : ℕ) : Finset (Fin 5 → ℕ) :=
  (oset5 n i j).filter fun x => ∀ s, a ≤ x s ∧ x s < a + nA

/-- Sample indices of the interval window `[a, a + nA)`. -/
abbrev IntL (m a nA : ℕ) := {l : Fin (m ^ 3) // a ≤ (l : ℕ) ∧ (l : ℕ) < a + nA}

/-- Letters (both quadratures) of the interval window `[a, a + nA)`. -/
def intSet (m a nA : ℕ) : Finset (CIdx m) :=
  univ.filter (fun i => a ≤ (i.1 : ℕ) ∧ (i.1 : ℕ) < a + nA)

/-- Embedding of the window letters `IntL m a nA × Fin 2` into `CIdx m`. -/
def intEmb (m a nA : ℕ) (l : IntL m a nA × Fin 2) : CIdx m := (l.1.1, l.2)

end GwExponent.Algebra
