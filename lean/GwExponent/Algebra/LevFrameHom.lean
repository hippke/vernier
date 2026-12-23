-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevDefs
import GwExponent.Algebra.SymWords
import GwExponent.Algebra.Walsh

/-!
# Degree-`j` frame in squared form; frame constant of a homogeneous subspace

Source: LEVELSET.md Lemma 1.2 (a) (per-degree estimate `E F_j² ≤ C_W λ_j ‖v_j‖²`, with the `j!`-spreading of
LOWER Lemma 1.4).

Statements:
* `lev_degPart_sq_frame`: `FrameBound μ j K → E_θ F_j(μ_θ)² ≤ (K / j!) ‖f_j‖²` for every cube function `f`.
* `lev_subFrame_homog`: if every `f ∈ V` has Walsh support at sets of size exactly `j ≥ 1`, then
  `SubFrame μ V (K / j!)`.

Plan. `degPart_eq_symWords` (`F_j(y) = ∑_w symCoef f j w ∏ y(w t)`), the frame bound at `symCoef f j`,
`symCoef_normSq` (`∑ symCoef² = ‖f_j‖²/j!`); `mul_div_assoc`. (Same lines as the proof of `degPart_frame`
in `SymWords`, without the square root.) For `lev_subFrame_homog`: `shift_eq_sum_degPart` and
`nullVar_eq_sum_degNormSq` collapse to the single degree `j` (other `degPart`, `degNormSq` vanish because
all `walsh f S` with `|S| ≠ j` are `0`; if `j > card ι` both sides are `0`, `degPart_eq_zero_of_gt`);
`walsh f ∅ = 0` gives `mlExt f 0 = 0` (`degPart_zero`, `powersetCard_zero`), so `E₀ f² = nullVar f`
(unfold `nullVar`, `mlExt`, `nullLaw`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Frame bound of the degree-`j` part in squared form: the symmetric word coefficients `symCoef f j`
are a coefficient family of length `j`, so `FrameBound` applies to them and `∑ symCoef² = ‖f_j‖²/j!`. -/
theorem lev_degPart_sq_frame (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j : ℕ} {K : ℝ}
    (hK : FrameBound μ j K) :
    eθ (fun θ => degPart f j (μ θ) ^ 2) ≤ K / (j.factorial : ℝ) * degNormSq f j := by
  have hφ : (fun θ => degPart f j (μ θ) ^ 2)
      = fun θ => (∑ w : Fin j → ι, symCoef f j w * ∏ t, μ θ (w t)) ^ 2 :=
    funext fun θ => by rw [degPart_eq_symWords f j (μ θ)]
  have h2 := hK (symCoef f j)
  rw [symCoef_normSq] at h2
  rw [hφ, show K / (j.factorial : ℝ) * degNormSq f j = K * (degNormSq f j / (j.factorial : ℝ)) by ring]
  exact h2

/-- Under the support hypothesis on `f`, a Walsh coefficient on a set of size `j' ≠ j` vanishes. -/
private lemma lev_walsh_zero_of_card {f : (ι → Bool) → ℝ} {j : ℕ}
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) {j' : ℕ} (hne : j' ≠ j) (S : Finset ι)
    (hS : S.card = j') : walsh f S = 0 := by
  by_contra h
  exact hne (hS.symm.trans (hf S h))

/-- Degree-`j'` part vanishes for `j' ≠ j` when the Walsh support of `f` lies at size `j`. -/
private lemma lev_degPart_eq_zero {f : (ι → Bool) → ℝ} {j : ℕ}
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) {j' : ℕ} (hne : j' ≠ j) (y : ι → ℝ) :
    degPart f j' y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [lev_walsh_zero_of_card hf hne S (Finset.mem_powersetCard.1 hS).2, zero_mul]

/-- Degree-`j'` norm vanishes for `j' ≠ j` when the Walsh support of `f` lies at size `j`. -/
private lemma lev_degNormSq_eq_zero {f : (ι → Bool) → ℝ} {j : ℕ}
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) {j' : ℕ} (hne : j' ≠ j) :
    degNormSq f j' = 0 := by
  unfold degNormSq
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [lev_walsh_zero_of_card hf hne S (Finset.mem_powersetCard.1 hS).2]
  ring

/-- For `f` with Walsh support at size `j ≥ 1`, the response is the degree-`j` part:
all other degrees vanish (and if `j > |ι|` both sides are `0`). -/
private lemma lev_shift_eq_degPart (μ : Θ → ι → ℝ) {f : (ι → Bool) → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) (θ : Θ) :
    shift μ f θ = degPart f j (μ θ) := by
  rw [shift_eq_sum_degPart]
  by_cases hjI : j ∈ Icc 1 (Fintype.card ι)
  · exact Finset.sum_eq_single j (fun j' _ hne => lev_degPart_eq_zero hf hne _)
      (fun h => absurd hjI h)
  · have hgt : Fintype.card ι < j := by
      rw [Finset.mem_Icc] at hjI
      omega
    rw [degPart_eq_zero_of_gt f hgt (μ θ)]
    exact Finset.sum_eq_zero fun j' hj' =>
      lev_degPart_eq_zero hf (fun h => hjI (by rw [← h]; exact hj')) _

/-- For `f` with Walsh support at size `j ≥ 1`, the null variance is the squared norm of its degree-`j` part. -/
private lemma lev_degNormSq_eq_nullVar {f : (ι → Bool) → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) :
    degNormSq f j = nullVar f := by
  rw [nullVar_eq_sum_degNormSq]
  by_cases hjI : j ∈ Icc 1 (Fintype.card ι)
  · exact (Finset.sum_eq_single j (fun j' _ hne => lev_degNormSq_eq_zero hf hne)
      (fun h => absurd hjI h)).symm
  · have hgt : Fintype.card ι < j := by
      rw [Finset.mem_Icc] at hjI
      omega
    have h0 : degNormSq f j = 0 := by
      unfold degNormSq
      rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_univ]; exact hgt)]
      simp
    rw [h0]
    symm
    exact Finset.sum_eq_zero fun j' hj' =>
      lev_degNormSq_eq_zero hf (fun h => hjI (by rw [← h]; exact hj'))

/-- The null mean of `f` vanishes when `f` has Walsh support at size `j ≥ 1` (`walsh f ∅ = 0`). -/
private lemma lev_expect_null_eq_zero {f : (ι → Bool) → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) :
    expect nullLaw f = 0 := by
  have h0 : walsh f ∅ = 0 := by
    by_contra hne
    have hc := hf ∅ hne
    rw [Finset.card_empty] at hc
    omega
  have e : walsh f ∅ = expect nullLaw f := by simp [walsh, chi]
  rw [← e]
  exact h0

theorem lev_subFrame_homog (μ : Θ → ι → ℝ) {j : ℕ} (hj : 1 ≤ j) {K : ℝ} (hK : FrameBound μ j K)
    (V : Submodule ℝ ((ι → Bool) → ℝ)) (hV : ∀ f ∈ V, ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j) :
    SubFrame μ V (K / (j.factorial : ℝ)) := by
  intro f hfV
  have hf : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = j := hV f hfV
  have h1 : eθ (fun θ => shift μ f θ ^ 2) ≤ K / (j.factorial : ℝ) * degNormSq f j := by
    have hsh : (fun θ => shift μ f θ ^ 2) = fun θ => degPart f j (μ θ) ^ 2 :=
      funext fun θ => by rw [lev_shift_eq_degPart μ hj hf θ]
    rw [hsh]
    exact lev_degPart_sq_frame μ f hK
  have hnull : mlExt (fun y => f y ^ 2) 0 = nullVar f := by
    have hm : mlExt (fun y => f y ^ 2) 0 = expect nullLaw (fun x => f x ^ 2) := rfl
    rw [hm, nullVar, lev_expect_null_eq_zero hj hf]
    ring
  show eθ (fun θ => shift μ f θ ^ 2) ≤ K / (j.factorial : ℝ) * mlExt (fun y => f y ^ 2) 0
  rw [hnull, ← lev_degNormSq_eq_nullVar hj hf]
  exact h1

end GwExponent.Algebra
