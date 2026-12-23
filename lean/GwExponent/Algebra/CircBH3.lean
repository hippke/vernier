-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.CircBCube
import GwExponent.Algebra.Box8Main
import GwExponent.Algebra.DegreeWindow

/-!
# H3 is automatic under the formal-degree bound (package `CircBH3`)

For any circuit with formal degree `≤ D_max` and mean shift `Δ ≥ c σ`: if the degree-window error at `j0` is at most
`c/2` (`winErr m h j0 ≤ c/2`), then the window `[j0, D_max]` carries half the shift:
`c σ / 2 ≤ ∑_{j0 ≤ j ≤ D_max} E_θ |F_j(μ_θ)|`. No window hypothesis (H3) is needed: the degrees above `D_max`
vanish because the cube function has Walsh degree `≤ D_max`.
Source: CANCEL.md Thm B proof, last paragraph ("Lemma 1.5 of LOWER holds for any `p` … `F_j = 0` for `j > D_max`")
and sect. 4 item (i) ("This replaces H1 and H3").

Proof plan.
1. `chirp_degree_window chirpBoxCount8_explicit m hm h (cubeFn C) j0 (Fintype.card (CIdx m))`
   (DegreeWindow, Box8Main): the third sum is over `Ioc |ι| |ι| = ∅` (`Finset.Ioc_self`, `sum_empty`), and the
   first two sums are literally `winErr m h j0` (unfold `winErr`).
2. `∑_{Icc j0 |ι|} E|F_j| ≤ ∑_{Icc j0 D_max} E|F_j|`: for `j > D_max`, `F_j = 0` (`degPart_eq_zero_of_degLE` with
   `degLE_cubeFn`, CircBCube), so the left sum equals its restriction to `j ≤ D_max`
   (`Finset.sum_filter_of_ne` / `Finset.sum_subset`), which is a sub-sum of the right side with nonnegative terms
   (`Finset.sum_le_sum_of_subset_of_nonneg`; `eθ` of `|·|` is `≥ 0`).
3. `σ = √nullVar ≥ 0`, `σ winErr ≤ σ c/2` (`mul_le_mul_of_nonneg_left`); `linarith` with `hgap`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

/-- Terms of degree `j > Dmax` vanish: `F_j = 0` for the cube function of a circuit of formal degree `≤ Dmax`. -/
private lemma circB_h3_eθ_zero {m : ℕ} {C : Circuit (CIdx m)} {Dmax : ℕ} (hD : DegLE (cubeFn C) Dmax)
    {h : ℝ} {j : ℕ} (hj : Dmax < j) :
    eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) = 0 := by
  simp [eθ, degPart_eq_zero_of_degLE hD hj]

/-- Each degree term `E_θ |F_j(μ_θ)|` is nonnegative. -/
private lemma circB_h3_eθ_nonneg (m : ℕ) (C : Circuit (CIdx m)) (h : ℝ) (j : ℕ) :
    0 ≤ eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
  unfold eθ
  exact div_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _) (Nat.cast_nonneg _)

theorem circB_h3 (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (C : Circuit (CIdx m)) {c : ℝ} {j0 Dmax : ℕ}
    (hdeg : (toPoly C).totalDegree ≤ Dmax)
    (hgap : c * Real.sqrt (nullVar (cubeFn C)) ≤ gap (chirpMean m h) (cubeFn C))
    (herr : winErr m h j0 ≤ c / 2) :
    c * Real.sqrt (nullVar (cubeFn C)) / 2 ≤
      ∑ j ∈ Icc j0 Dmax, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
  -- degree window over [j0, |ι|]; the third sum over Ioc |ι| |ι| is empty
  have hW := chirp_degree_window chirpBoxCount8_explicit m hm h (cubeFn C) j0 (Fintype.card (CIdx m))
  rw [Finset.Ioc_self, Finset.sum_empty, add_zero] at hW
  have hW' : gap (chirpMean m h) (cubeFn C) ≤ Real.sqrt (nullVar (cubeFn C)) * winErr m h j0 +
      ∑ j ∈ Icc j0 (Fintype.card (CIdx m)), eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    unfold winErr
    linarith [hW]
  -- the window [j0, |ι|] reduces to [j0, Dmax], since F_j = 0 for j > Dmax
  have hD : DegLE (cubeFn C) Dmax := degLE_cubeFn C hdeg
  have hwin : ∑ j ∈ Icc j0 (Fintype.card (CIdx m)),
        eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) ≤
      ∑ j ∈ Icc j0 Dmax, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
    calc ∑ j ∈ Icc j0 (Fintype.card (CIdx m)),
          eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|)
        = ∑ j ∈ (Icc j0 (Fintype.card (CIdx m))).filter (fun j => j ≤ Dmax),
            eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
          refine (Finset.sum_filter_of_ne fun j _ hf => ?_).symm
          by_contra hj
          exact hf (circB_h3_eθ_zero hD (h := h) (not_le.mp hj))
      _ ≤ ∑ j ∈ Icc j0 Dmax, eθ (fun θ => |degPart (cubeFn C) j (chirpMean m h θ)|) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
            (fun j _ _ => circB_h3_eθ_nonneg m C h j)
          rcases Finset.mem_filter.mp hj with ⟨hI, hle⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hle⟩
  -- the window error is at most c/2 of the spread
  have hσ : 0 ≤ Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_nonneg _
  have hmul : Real.sqrt (nullVar (cubeFn C)) * winErr m h j0 ≤
      Real.sqrt (nullVar (cubeFn C)) * (c / 2) := mul_le_mul_of_nonneg_left herr hσ
  linarith [hgap, hW', hmul, hwin]

end GwExponent.Algebra
