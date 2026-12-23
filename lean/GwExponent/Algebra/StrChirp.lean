-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrThm1
import GwExponent.Algebra.StrML
import GwExponent.Algebra.TreeChirp
import GwExponent.Algebra.SpXTails

/-!
# Cor 1, explicit finite form for the chirp (package `StrChirp`)

Structured circuit `C` on the chirp letters, `σ > 0`, `(c, K)`-spread, `b = 8`, any `jhi ≥ 8`, `H ≥ 1` with
`h^f ≤ H √(f!)` (`f < 32`), and the two explicit tail conditions on the chirp parameters (no condition on `C`):
`winErr m h 8 ≤ c/8` (degrees `1..7`) and `∑_{jhi < j ≤ n} √(h^{2j}/j!) ≤ c/8` (degrees above `jhi`). Then
  `m⁶ ε^{10} < 4·729·256·Cbox8 · K · s · H⁴ · jhi² · (7 jhi + 32)`, `ε = treeEps c jhi`
(TREE Thm B with `N_s = 1`). No multilinearity, (S), (L8) or (U) hypothesis: H1 is `out_ML`, (S) is `str_treeS`, (L8) is
`spx_low_tail` with `j0 = 8`, (U) is `spx_high_tail`.

Proof plan. `tree_size_bound_chirp8 m hm hh hc hK C (out_ML hS) hσ hsp hj le_rfl hH1 hH hL8 hU (str_treeS hS le_rfl jhi)`
with `Ns = 1`; `hL8`: `spx_low_tail m hm h (cubeFn C) 8` and `mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)` then
`ring_nf`/`le_of_eq` to `c * √σ² / 8`; `hU`: `spx_high_tail` likewise. Finally `one_pow`, `mul_one`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem str_size_bound_chirp8 (m : ℕ) (hm : 1 ≤ m) {h c K H : ℝ} (hh : 0 < h) (hc : 0 < c) (hK : 0 < K)
    (C : Circuit (CIdx m)) {sp : Finset (CIdx m) → Finset (CIdx m)} (hS : Structured C sp)
    (hσ : 0 < nullVar (cubeFn C)) (hsp : IsSpread (chirpMean m h) (cubeFn C) c K) {jhi : ℕ} (hj : 8 ≤ jhi)
    (hH1 : 1 ≤ H) (hH : ∀ f, f < 32 → h ^ f ≤ H * Real.sqrt (f.factorial : ℝ))
    (hlow : winErr m h 8 ≤ c / 8)
    (hhigh : ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), Real.sqrt (h ^ (2 * j) / (j.factorial : ℝ)) ≤ c / 8) :
    (m : ℝ) ^ 6 * treeEps c jhi ^ 10 < 4 * 729 * 256 * (Cbox8 : ℝ) * K * C.size * H ^ 4 *
      (jhi : ℝ) ^ 2 * (7 * jhi + 32) := by
  have hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    have := spx_low_tail m hm h (cubeFn C) 8
    have hs := mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg (nullVar (cubeFn C)))
    calc _ ≤ _ := this
      _ = Real.sqrt (nullVar (cubeFn C)) * winErr m h 8 := rfl
      _ ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) := hs
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  have hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card (CIdx m)), |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    have := spx_high_tail m hm h (cubeFn C) jhi
    have hs := mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg (nullVar (cubeFn C)))
    calc _ ≤ _ := this
      _ ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) := hs
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  have key := tree_size_bound_chirp8 m hm hh hc hK C (out_ML hS) hσ hsp hj le_rfl hH1 hH hL8 hU
    (str_treeS hS le_rfl jhi)
  simpa using key

end GwExponent.Algebra
