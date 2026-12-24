-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CiPowerMap
import GwPaper.CiPowerFubini
import GwPaper.CiPopSum

/-!
# CiBasic: zero-mismatch power of the supremum test, `≥ 0.9` at every depth `0 < D ≤ 140` (package of part Ci)

* `ci_lamOf_anti`: `λ(D', c) ≤ λ(D, c)` for `0 < D ≤ D'` (`Rdepth D = C/D²`).
* `ci_power_lower`: `∫⁻_{[0,1]} ofReal (Q(x; λ(D,c))) dc ≤ ofReal (power P X D (supTest x))` for `x ≥ 0`.
* `ci_basic`: `9/10 ≤ power P X D (supTest xThr)` for `0 < D ≤ 140` (the content of the frozen `ci_power_basic`).

Source: U5 Theorem R / U6 Sect. 3.1 (zero-mismatch bound; D90 of this bound at `x = 130.73` is 140.10),
GwQ1 `riemann_lower`, `Bnd_le_Qtail`, `Bnd_monotoneOn`.

## Proof plan
* `ci_lamOf_anti`: `unfold GwQ1.lamOf GwQ1.Rdepth`; `mul_le_mul_of_nonneg_right _ (GwQ1.gOrient_nonneg c)`;
  `C / D'^2 ≤ C / D^2` by `div_le_div_of_nonneg_left` (`C ≥ 0`, `0 < D^2 ≤ D'^2` from `pow_le_pow_left₀`).
* `ci_power_lower`: `(ci_event_ge hX D hx).trans (ci_power_ge_event hX D)`.
* `ci_basic`:
  1. `h1 := ci_power_lower hX D (x := xThr) (by unfold xThr; norm_num)`.
  2. `h2 := GwQ1.riemann_lower (fun c => ofReal (Qtail xThr (lamOf D c))) (fun c => Bnd 120 xThr (lamOf 140 c))
     hb hf 1000 (by norm_num)`, with
     `hb`: `GwQ1.Bnd_monotoneOn 120 hx0 (lamOf_nonneg ..) (lamOf_nonneg ..) (GwQ1.lamOf_monotoneOn 140 ha.1 hb.1 hab)`,
     `hf c hc`: `ENNReal.ofReal_le_ofReal` of
     `Bnd 120 xThr (lamOf 140 c) ≤ Bnd 120 xThr (lamOf D c) ≤ Qtail xThr (lamOf D c)`
     (`Bnd_monotoneOn` with `ci_lamOf_anti hD0 hD c`, then `GwQ1.Bnd_le_Qtail`).
  3. `ofReal (9/10) ≤ ofReal (Riemann sum)` from `ci_hpow` (`ENNReal.ofReal_le_ofReal`; the sum in `ci_hpow` is
     syntactically the one in `riemann_lower` with `M = 1000`).
  4. Chain `h3.trans (h2.trans h1)` and `(ENNReal.ofReal_le_ofReal_iff' ).1` (the alternative `9/10 ≤ 0` is false).

-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

namespace GwPaper.Cr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Θ → Ω → V4}

theorem ci_lamOf_anti {D D' : ℝ} (hD : 0 < D) (hDD : D ≤ D') (c : ℝ) :
    GwQ1.lamOf D' c ≤ GwQ1.lamOf D c := by
  unfold GwQ1.lamOf GwQ1.Rdepth
  refine mul_le_mul_of_nonneg_right ?_ (GwQ1.gOrient_nonneg c)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hD 2)
    (pow_le_pow_left₀ hD.le hDD 2)

theorem ci_power_lower (hX : IsMIQField P X) (D : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (GwQ1.Qtail x (GwQ1.lamOf D c)) ≤
      ENNReal.ofReal (power P X D (supTest x)) := by
  exact (ci_event_ge hX D hx).trans (ci_power_ge_event hX D)

theorem ci_basic (hX : IsMIQField P X) {D : ℝ} (hD0 : 0 < D) (hD : D ≤ 140) :
    9 / 10 ≤ power P X D (supTest xThr) := by
  have hx0 : (0 : ℝ) ≤ xThr := by unfold xThr; norm_num
  have h1 := ci_power_lower hX D (x := xThr) hx0
  have hmono : MonotoneOn (fun c => GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 c)) (Icc 0 1) := by
    intro a ha b hb hab
    exact GwQ1.Bnd_monotoneOn 120 hx0 (GwQ1.lamOf_nonneg 140 a)
      (GwQ1.lamOf_nonneg 140 b) (GwQ1.lamOf_monotoneOn 140 ha.1 hb.1 hab)
  have hf : ∀ c ∈ Icc (0 : ℝ) 1, ENNReal.ofReal ((fun c => GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 c)) c)
      ≤ ENNReal.ofReal (GwQ1.Qtail xThr (GwQ1.lamOf D c)) := by
    intro c hc
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (GwQ1.Bnd_monotoneOn 120 hx0 (GwQ1.lamOf_nonneg 140 c)
      (GwQ1.lamOf_nonneg D c) (ci_lamOf_anti hD0 hD c)) ?_
    exact GwQ1.Bnd_le_Qtail 120 hx0 (GwQ1.lamOf_nonneg D c)
  have h2 : ENNReal.ofReal ((∑ k ∈ Finset.range 1000,
      GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 ((k : ℝ) / ((1000 : ℕ) : ℝ)))) / ((1000 : ℕ) : ℝ))
      ≤ ∫⁻ c in Icc (0 : ℝ) 1, ENNReal.ofReal (GwQ1.Qtail xThr (GwQ1.lamOf D c)) :=
    GwQ1.riemann_lower (fun c => ENNReal.ofReal (GwQ1.Qtail xThr (GwQ1.lamOf D c)))
      (fun c => GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 c)) hmono hf 1000 (by norm_num)
  have h3 : ENNReal.ofReal (9 / 10) ≤ ENNReal.ofReal ((∑ k ∈ Finset.range 1000,
      GwQ1.Bnd 120 xThr (GwQ1.lamOf 140 ((k : ℝ) / ((1000 : ℕ) : ℝ)))) / ((1000 : ℕ) : ℝ)) :=
    ENNReal.ofReal_le_ofReal ci_hpow
  have h := h3.trans (h2.trans h1)
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 h) with h' | h'
  · exact h'
  · norm_num at h'


end GwPaper.Cr
