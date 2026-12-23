-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StrChirp
import GwExponent.Algebra.StrParams
import GwExponent.Algebra.StrSyn
import GwExponent.Algebra.StrCC
import GwExponent.Algebra.TreeMain

/-!
# Cor 1: the all-signal theorem for structured circuits (package `StrMain`)

**Headline.** For every `a > 0` (in particular every `a > 1/2`, the detectable regime), `c > 0`, `ε > 0` there is `N0`
such that for all `m ≥ N0` (`n = m³`, `L = log n`, `h = L^a`, chirp labels): every circuit `C` that is structured for
some split rule (`Structured C sp`, unrestricted fan-out/reuse, any degree, any constants), whose cube function has
positive null variance and is `(c, K)`-spread (`K > 0`), has `n^{2 - ε} < K · size(C)`.
Nothing else is assumed: no multilinearity hypothesis (it follows from the structure, `out_ML`), no norm hypothesis, no
degree window or degree bound, no split hypothesis (Thm 1, `str_treeS`), no tail hypothesis (`spx_low_tail`,
`spx_high_tail` with `str_params`). `str_lower_asymp_syn`: the same for the decidable syntactic form.
`cc_lower_asymp`: the colour-coded matched-filter products `ccExpr` (with injective addresses `< 2^(d+e)`) are in the
class, so the theorem applies to them (membership; the spread hypothesis is the detector's own property).

Proof plan. `str_lower_asymp`: `tree_lower_asymp ha (A := 2a + 2) (by positivity) hc hε` gives `N1`; `str_params ha hc`
gives `N2`; `N0 := max N1 N2`. For `m ≥ N0` apply `tree_lower_asymp`'s conclusion with `jhi := jHi (hPow a m) m`,
`Ns := 1`, H1 `out_ML hS`, (L8) from `spx_low_tail … 8` + `winErr ≤ c/8`, (U) from `spx_high_tail` + the tail bound at
`M = card`, `TreeS` from `str_treeS hS le_rfl`; simplify `1 ^ 4 = 1`. `str_lower_asymp_syn`: `structured_of_syn`.
`cc_lower_asymp`: `str_lower_asymp_syn` with `cc_structured`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

theorem str_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)) (K : ℝ),
      0 < K → Structured C sp → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨N1, hN1⟩ := tree_lower_asymp (a := a) (A := 2 * a + 2) (c := c) (ε := ε) ha (by positivity) hc hε
  obtain ⟨N2, hN2⟩ := str_params (a := a) (c := c) ha hc
  refine ⟨max N1 N2, fun m hm C sp K hK hS hσ hsp => ?_⟩
  obtain ⟨hm1, hj8, hjle, hwin, htail⟩ := hN2 m (le_trans (le_max_right _ _) hm)
  -- (L8): the low degrees 1..7 are small by the window error `winErr m h 8 ≤ c/8`
  have hL8 : eθ (fun θ => ∑ j ∈ Ico 1 8, |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤
      c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    refine (spx_low_tail m hm1 (hPow a m) (cubeFn C) 8).trans ?_
    calc Real.sqrt (nullVar (cubeFn C)) * winErr m (hPow a m) 8
        ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) :=
          mul_le_mul_of_nonneg_left hwin (Real.sqrt_nonneg _)
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  -- (U): the high degrees above `jHi` are small by the tail bound at `M = card`
  have hU : eθ (fun θ => ∑ j ∈ Ioc (jHi (hPow a m) m) (Fintype.card (CIdx m)),
      |degPart (cubeFn C) j (chirpMean m (hPow a m) θ)|) ≤ c * Real.sqrt (nullVar (cubeFn C)) / 8 := by
    refine (spx_high_tail m hm1 (hPow a m) (cubeFn C) (jHi (hPow a m) m)).trans ?_
    calc Real.sqrt (nullVar (cubeFn C)) *
          ∑ j ∈ Ioc (jHi (hPow a m) m) (Fintype.card (CIdx m)), Real.sqrt (hPow a m ^ (2 * j) / (j.factorial : ℝ))
        ≤ Real.sqrt (nullVar (cubeFn C)) * (c / 8) :=
          mul_le_mul_of_nonneg_left (htail (Fintype.card (CIdx m))) (Real.sqrt_nonneg _)
      _ = c * Real.sqrt (nullVar (cubeFn C)) / 8 := by ring
  have key := hN1 m (le_trans (le_max_left _ _) hm) C K 1 (jHi (hPow a m) m) hj8 hjle hK le_rfl
    (out_ML hS) hσ hsp hL8 hU (str_treeS hS le_rfl _)
  rw [one_pow, mul_one] at key
  exact key

theorem str_lower_asymp_syn {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ (C : Circuit (CIdx m)) (sp : Finset (CIdx m) → Finset (CIdx m)) (K : ℝ),
      0 < K → StructuredSyn C sp → 0 < nullVar (cubeFn C) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn C) c K →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * C.size := by
  obtain ⟨N0, hN0⟩ := str_lower_asymp (a := a) (c := c) (ε := ε) ha hc hε
  refine ⟨N0, fun m hm C sp K hK hS hσ hsp => ?_⟩
  exact hN0 m hm C sp K hK (structured_of_syn hS) hσ hsp

theorem cc_lower_asymp {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ {Θ : Type} (l : List Θ) (wt : Θ → ℝ) (al : Θ → CIdx m → ℝ)
      (addr : CIdx m → ℕ) (d e : ℕ), Function.Injective addr → (∀ i, addr i < 2 ^ (d + e)) → ∀ K : ℝ, 0 < K →
      0 < nullVar (cubeFn (ccExpr l wt al addr d e).toCirc) →
      IsSpread (chirpMean m (hPow a m)) (cubeFn (ccExpr l wt al addr d e).toCirc) c K →
      ((m : ℝ) ^ 3) ^ (2 - ε) < K * (ccExpr l wt al addr d e).toCirc.size := by
  obtain ⟨N0, hN0⟩ := str_lower_asymp_syn (a := a) (c := c) (ε := ε) ha hc hε
  refine ⟨N0, fun m hm => ?_⟩
  intro Θ l wt al addr d e hinj hlt K hK hσ hsp
  exact hN0 m hm _ (trieSplit addr (d + e)) K hK (cc_structured l wt al addr d e hinj hlt) hσ hsp

end GwExponent.Algebra
