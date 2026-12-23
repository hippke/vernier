-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.XrReachable
import GwExponent.Algebra.XrUnreach

/-!
# Per-test bound with the TRUE false-alarm probability, every spectrum (package `XrTrueRate`)

Source: G1CLASS_S.md sect. 4, Theorem S (classes R', U, N), in the form designed for part Xr (no split level, no
`Θ`, no REACH hypothesis, no proxy). Product layer.

`xr_true_rate`: for EVERY spectrum `a` (any signs), every signal `m`, every threshold `η` with `p = P₀(η ≤ Y) > 0`,
`L = ln(1/p)`, `L' = L + ln(1/ε)`, `0 < ε ≤ 1`: if
  (G1) `8 √L · d ≤ ε² ‖A⁺‖_F`   and   (G2) `128 L' √L · w ≤ ε⁴ ‖(A⁺)²‖_F`
(`d = μᵀA⁺μ = xrD a m`, `w = μᵀ(A⁺)²μ = xrW a m`, `‖A⁺‖_F = √(xrF2 a)`, `‖(A⁺)²‖_F = √(xrF4 a)`), then
  `P_m(η ≤ Y) ≤ e^ε · 9216 e^{80√L} · p`.
(For negative semidefinite forms G1, G2 hold trivially and the conclusion is `P_m ≤ p`.)

Proof plan. Case 1: `∀ i, aᵢ ≤ 0`: `xr_nsd`, and `p ≤ e^ε D p` (`1 ≤ e^ε`, `1 ≤ xrDtrue L`: `9216 ≤ 9216 e^{·}`).
Case 2: some `aᵢ > 0`: `ι` is nonempty; `Finset.exists_max_image Finset.univ a Finset.univ_nonempty` gives `k` with
`aᵢ ≤ aₖ` for all `i`, and `aₖ > 0`. Split `η ≤ Λ'(1/(4aₖ))` (`xr_reachable_case`, uses only G1) or not
(`xr_unreachable_case`, `not_le`).
-/

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι]

theorem xr_true_rate (a m : ι → ℝ) (η : ℝ) {eps : ℝ} (he0 : 0 < eps) (he1 : eps ≤ 1)
    (hp : 0 < xrP0 a η)
    (hG1 : 8 * Real.sqrt (Real.log (1 / xrP0 a η)) * xrD a m ≤ eps ^ 2 * Real.sqrt (xrF2 a))
    (hG2 : 128 * (Real.log (1 / xrP0 a η) + Real.log (1 / eps)) *
        Real.sqrt (Real.log (1 / xrP0 a η)) * xrW a m ≤ eps ^ 4 * Real.sqrt (xrF4 a)) :
    xrPm a m η ≤ Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η)) * xrP0 a η := by
  by_cases hpos : ∃ i, 0 < a i
  · -- Case 2: some coefficient is positive; take the index `k` of the largest coefficient.
    obtain ⟨j, hj⟩ := hpos
    have : Nonempty ι := ⟨j⟩
    obtain ⟨k, -, hmax⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    have htop : ∀ i, a i ≤ a k := fun i => hmax i (Finset.mem_univ i)
    have hk : 0 < a k := lt_of_lt_of_le hj (htop j)
    by_cases hη : η ≤ xrCgfD a (1 / (4 * a k))
    · exact xr_reachable_case a m hk htop η hη he0 he1 hp hG1
    · exact xr_unreachable_case a m hk htop (not_le.mp hη) he0 he1 hp hG1 hG2
  · -- Case 1: no positive coefficient, so the form is negative semidefinite.
    have hnonpos : ∀ i, a i ≤ 0 := fun i => not_lt.mp (fun h => hpos ⟨i, h⟩)
    have hnsd := xr_nsd a m hnonpos η
    have hD : 1 ≤ xrDtrue (Real.log (1 / xrP0 a η)) := by
      have h1 : 1 ≤ Real.exp (80 * Real.sqrt (Real.log (1 / xrP0 a η))) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      unfold xrDtrue
      linarith
    have he : 1 ≤ Real.exp eps := Real.one_le_exp he0.le
    have hED : 1 ≤ Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η)) := by
      nlinarith
    have hp0 : 0 ≤ xrP0 a η := xrP0_nonneg a η
    calc xrPm a m η ≤ xrP0 a η := hnsd
      _ ≤ (Real.exp eps * xrDtrue (Real.log (1 / xrP0 a η))) * xrP0 a η :=
          le_mul_of_one_le_left hp0 hED

end GwExponent.Algebra
