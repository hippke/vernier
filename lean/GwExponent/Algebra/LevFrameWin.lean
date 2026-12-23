-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevFrameHom

/-!
# Frame constant of a degree window

Source: LEVELSET.md Lemma 1.2 (a): `Γ(V) ≤ ∑_{j=8}^{D} C_W λ_j` for `V` with Fourier weight in degrees `[8, D]`
(Minkowski, then Cauchy-Schwarz over `j`).

Statement (`lev_subFrame_window`). `1 ≤ j0`; `FrameBound μ j (Kf j)` and `0 ≤ Kf j` for `j ∈ [j0, j1]`; every
`f ∈ V` has Walsh support in sizes `[j0, j1]`. Then `SubFrame μ V (∑_{j ∈ [j0, j1]} Kf j / j!)`.

Plan. For `f ∈ V`: `u_f(θ) = ∑_{j ∈ [j0,j1]} F_j(μ_θ)` (`shift_eq_sum_degPart`; terms outside `[j0,j1]` vanish,
`Finset.sum_subset`), and `E₀ f² = nullVar f = ∑_{j∈[j0,j1]} ‖f_j‖²` (`walsh f ∅ = 0`, so the mean is `0`;
`nullVar_eq_sum_degNormSq`). Write `a_j := √(E F_j²)`. Then
`E u_f² = ∑_{j,j'} E[F_j F_j'] ≤ ∑_{j,j'} a_j a_j' = (∑_j a_j)²` (Cauchy-Schwarz for each pair:
`lev`-style `(∑ F G)² ≤ ∑F² ∑G²` over `Θ`, or `inner_mul_le_norm_mul_norm`), and by `lev_degPart_sq_frame`
`a_j ≤ √(Kf j / j!) ‖f_j‖`; Cauchy-Schwarz over `j` (`Finset.sum_mul_sq_le_sq_mul_sq`):
`(∑_j √(Kf_j/j!) ‖f_j‖)² ≤ (∑_j Kf_j/j!)(∑_j ‖f_j‖²)`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- Degree sums over a window: if `g j = 0` outside `[j0, j1]` and above `|ι|`, then the sum over `[1, |ι|]`
equals the sum over `[j0, j1]`. -/
private lemma lev_win_sum {ι : Type*} [Fintype ι] (g : ℕ → ℝ) {j0 j1 : ℕ} (hj0 : 1 ≤ j0)
    (hg : ∀ j, j ∉ Icc j0 j1 ∨ Fintype.card ι < j → g j = 0) :
    ∑ j ∈ Icc 1 (Fintype.card ι), g j = ∑ j ∈ Icc j0 j1, g j := by
  have h1 : ∑ j ∈ Icc 1 (Fintype.card ι), g j
      = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc j0 j1, g j :=
    Finset.sum_subset Finset.subset_union_left fun x hxT hxn => hg x (Or.inr (by
      simp only [Finset.mem_union, Finset.mem_Icc] at hxT hxn
      omega))
  have h2 : ∑ j ∈ Icc j0 j1, g j = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc j0 j1, g j :=
    Finset.sum_subset Finset.subset_union_right fun x _ hxJ => hg x (Or.inl hxJ)
  exact h1.trans h2.symm

/-- A Walsh coefficient on a set of size `j` vanishes when `j` lies outside the window `[j0, j1]`. -/
private lemma lev_walsh_zero_out {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ} {j0 j1 : ℕ}
    (hV : ∀ S : Finset ι, walsh f S ≠ 0 → j0 ≤ S.card ∧ S.card ≤ j1) {j : ℕ} (hj : j ∉ Icc j0 j1)
    (S : Finset ι) (hS : S.card = j) : walsh f S = 0 := by
  by_contra h
  exact hj (by rw [Finset.mem_Icc, ← hS]; exact hV S h)

/-- Degree-`j` part vanishes outside the window `[j0, j1]` (for every point `y`). -/
private lemma lev_degPart_zero_out {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ} {j0 j1 : ℕ}
    (hV : ∀ S : Finset ι, walsh f S ≠ 0 → j0 ≤ S.card ∧ S.card ≤ j1) {j : ℕ} (hj : j ∉ Icc j0 j1)
    (y : ι → ℝ) : degPart f j y = 0 := by
  unfold degPart
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [lev_walsh_zero_out hV hj S (Finset.mem_powersetCard.1 hS).2, zero_mul]

/-- Degree-`j` norm vanishes outside the window `[j0, j1]`. -/
private lemma lev_degNormSq_zero_out {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ} {j0 j1 : ℕ}
    (hV : ∀ S : Finset ι, walsh f S ≠ 0 → j0 ≤ S.card ∧ S.card ≤ j1) {j : ℕ} (hj : j ∉ Icc j0 j1) :
    degNormSq f j = 0 := by
  unfold degNormSq
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [lev_walsh_zero_out hV hj S (Finset.mem_powersetCard.1 hS).2]
  ring

/-- Degree-`j` norm vanishes above `|ι|`. -/
private lemma lev_degNormSq_zero_of_gt {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) {j : ℕ}
    (hgt : Fintype.card ι < j) : degNormSq f j = 0 := by
  unfold degNormSq
  rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_univ]; exact hgt)]
  simp

/-- Expectations of nonnegative functions are nonnegative. -/
private lemma lev_win_eθ_nonneg {Θ : Type*} [Fintype Θ] {φ : Θ → ℝ} (h : ∀ θ, 0 ≤ φ θ) : 0 ≤ eθ φ :=
  div_nonneg (Finset.sum_nonneg fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` is additive over finite sums. -/
private lemma lev_win_eθ_sum {Θ : Type*} [Fintype Θ] (s : Finset ℕ) (g : ℕ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, g j θ) = ∑ j ∈ s, eθ (g j) := by
  simp only [eθ]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Cauchy-Schwarz for `eθ`: `(eθ (a b))² ≤ eθ (a²) eθ (b²)`. -/
private lemma lev_win_eθ_mul_le {Θ : Type*} [Fintype Θ] (a b : Θ → ℝ) :
    eθ (fun θ => a θ * b θ) ^ 2 ≤ eθ (fun θ => a θ ^ 2) * eθ (fun θ => b θ ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Θ) a b
  unfold eθ
  rw [div_pow, sq ((Fintype.card Θ : ℕ) : ℝ), div_mul_div_comm]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Minkowski-type bound: `eθ ((∑ⱼ aⱼ)²) ≤ (∑ⱼ √(eθ aⱼ²))²`. -/
private lemma lev_win_eθ_sq_sum_le {Θ : Type*} [Fintype Θ] (s : Finset ℕ) (a : ℕ → Θ → ℝ) :
    eθ (fun θ => (∑ j ∈ s, a j θ) ^ 2) ≤ (∑ j ∈ s, Real.sqrt (eθ (fun θ => a j θ ^ 2))) ^ 2 := by
  have hexp : (fun θ => (∑ j ∈ s, a j θ) ^ 2) = fun θ => ∑ j ∈ s, ∑ k ∈ s, a j θ * a k θ := by
    funext θ
    rw [sq, Finset.sum_mul_sum]
  have hpt : ∀ j ∈ s, ∀ k ∈ s, eθ (fun θ => a j θ * a k θ)
      ≤ Real.sqrt (eθ (fun θ => a j θ ^ 2)) * Real.sqrt (eθ (fun θ => a k θ ^ 2)) := by
    intro j _ k _
    have h := lev_win_eθ_mul_le (a j) (a k)
    have hj0 : 0 ≤ eθ (fun θ => a j θ ^ 2) := lev_win_eθ_nonneg fun θ => sq_nonneg _
    have hk0 : 0 ≤ eθ (fun θ => a k θ ^ 2) := lev_win_eθ_nonneg fun θ => sq_nonneg _
    have hsj := Real.sq_sqrt hj0
    have hsk := Real.sq_sqrt hk0
    have hs0 : 0 ≤ Real.sqrt (eθ (fun θ => a j θ ^ 2)) * Real.sqrt (eθ (fun θ => a k θ ^ 2)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : eθ (fun θ => a j θ * a k θ) ^ 2 ≤
        (Real.sqrt (eθ (fun θ => a j θ ^ 2)) * Real.sqrt (eθ (fun θ => a k θ ^ 2))) ^ 2 := by
      rw [mul_pow, hsj, hsk]
      exact h
    nlinarith [h2, hs0]
  calc eθ (fun θ => (∑ j ∈ s, a j θ) ^ 2)
      = eθ (fun θ => ∑ j ∈ s, ∑ k ∈ s, a j θ * a k θ) := by rw [hexp]
    _ = ∑ j ∈ s, ∑ k ∈ s, eθ (fun θ => a j θ * a k θ) := by
        rw [lev_win_eθ_sum]
        exact Finset.sum_congr rfl fun j _ => lev_win_eθ_sum s (fun k θ => a j θ * a k θ)
    _ ≤ ∑ j ∈ s, ∑ k ∈ s, Real.sqrt (eθ (fun θ => a j θ ^ 2))
          * Real.sqrt (eθ (fun θ => a k θ ^ 2)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hpt j hj k hk
    _ = (∑ j ∈ s, Real.sqrt (eθ (fun θ => a j θ ^ 2))) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- Weighted Cauchy-Schwarz: `(∑ √cⱼ √dⱼ)² ≤ (∑ cⱼ)(∑ dⱼ)` for `c, d ≥ 0`. -/
private lemma lev_win_sqrt_cs (s : Finset ℕ) (c d : ℕ → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j)
    (hd : ∀ j ∈ s, 0 ≤ d j) :
    (∑ j ∈ s, Real.sqrt (c j) * Real.sqrt (d j)) ^ 2 ≤ (∑ j ∈ s, c j) * (∑ j ∈ s, d j) := by
  have h : (∑ j ∈ s, Real.sqrt (c j) * Real.sqrt (d j)) ^ 2
      ≤ (∑ j ∈ s, Real.sqrt (c j) ^ 2) * (∑ j ∈ s, Real.sqrt (d j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s _ _
  have e1 : ∑ j ∈ s, Real.sqrt (c j) ^ 2 = ∑ j ∈ s, c j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hc j hj)
  have e2 : ∑ j ∈ s, Real.sqrt (d j) ^ 2 = ∑ j ∈ s, d j :=
    Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hd j hj)
  rw [e1, e2] at h
  exact h

theorem lev_subFrame_window (μ : Θ → ι → ℝ) {j0 j1 : ℕ} (hj0 : 1 ≤ j0) (Kf : ℕ → ℝ)
    (hKf : ∀ j ∈ Icc j0 j1, FrameBound μ j (Kf j)) (hK0 : ∀ j ∈ Icc j0 j1, 0 ≤ Kf j)
    (V : Submodule ℝ ((ι → Bool) → ℝ))
    (hV : ∀ f ∈ V, ∀ S : Finset ι, walsh f S ≠ 0 → j0 ≤ S.card ∧ S.card ≤ j1) :
    SubFrame μ V (∑ j ∈ Icc j0 j1, Kf j / (j.factorial : ℝ)) := by
  intro f hfV
  have hf : ∀ S : Finset ι, walsh f S ≠ 0 → j0 ≤ S.card ∧ S.card ≤ j1 := hV f hfV
  -- the response is the sum of the degree parts over the window
  have hshift : ∀ θ, shift μ f θ = ∑ j ∈ Icc j0 j1, degPart f j (μ θ) := by
    intro θ
    rw [shift_eq_sum_degPart]
    refine lev_win_sum (fun j => degPart f j (μ θ)) hj0 fun j hj => ?_
    rcases hj with h | h
    · exact lev_degPart_zero_out hf h _
    · exact degPart_eq_zero_of_gt f h _
  -- the null mean vanishes, so the null second moment is the null variance
  have hwalsh0 : walsh f ∅ = 0 := by
    by_contra h
    have hc := hf ∅ h
    rw [Finset.card_empty] at hc
    omega
  have hmean0 : expect nullLaw f = 0 := by
    have e : walsh f ∅ = expect nullLaw f := by simp [walsh, chi]
    rw [← e]
    exact hwalsh0
  have hmlExt : mlExt (fun y => f y ^ 2) 0 = nullVar f := by
    have hm : mlExt (fun y => f y ^ 2) 0 = expect nullLaw (fun x => f x ^ 2) := rfl
    rw [hm, nullVar, hmean0]
    ring
  -- the null norm of the window is the sum of the degree norms over the window
  have hnorm : ∑ j ∈ Icc j0 j1, degNormSq f j = nullVar f := by
    rw [nullVar_eq_sum_degNormSq]
    refine (lev_win_sum (fun j => degNormSq f j) hj0 fun j hj => ?_).symm
    rcases hj with h | h
    · exact lev_degNormSq_zero_out hf h
    · exact lev_degNormSq_zero_of_gt f h
  show eθ (fun θ => shift μ f θ ^ 2) ≤ (∑ j ∈ Icc j0 j1, Kf j / (j.factorial : ℝ)) * mlExt (fun y => f y ^ 2) 0
  rw [hmlExt, ← hnorm]
  simp only [hshift]
  have key : eθ (fun θ => (∑ j ∈ Icc j0 j1, degPart f j (μ θ)) ^ 2)
      ≤ (∑ j ∈ Icc j0 j1, Real.sqrt (eθ (fun θ => degPart f j (μ θ) ^ 2))) ^ 2 :=
    lev_win_eθ_sq_sum_le (Icc j0 j1) (fun j θ => degPart f j (μ θ))
  have hsq : ∀ j ∈ Icc j0 j1, Real.sqrt (eθ (fun θ => degPart f j (μ θ) ^ 2))
      ≤ Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) := by
    intro j hj
    have hc : 0 ≤ Kf j / (j.factorial : ℝ) := div_nonneg (hK0 j hj) (Nat.cast_nonneg _)
    have h1 := lev_degPart_sq_frame μ f (hKf j hj)
    calc Real.sqrt (eθ (fun θ => degPart f j (μ θ) ^ 2))
        ≤ Real.sqrt (Kf j / (j.factorial : ℝ) * degNormSq f j) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) :=
          Real.sqrt_mul hc _
  have hle : ∑ j ∈ Icc j0 j1, Real.sqrt (eθ (fun θ => degPart f j (μ θ) ^ 2))
      ≤ ∑ j ∈ Icc j0 j1, Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j) :=
    Finset.sum_le_sum hsq
  calc eθ (fun θ => (∑ j ∈ Icc j0 j1, degPart f j (μ θ)) ^ 2)
      ≤ (∑ j ∈ Icc j0 j1, Real.sqrt (eθ (fun θ => degPart f j (μ θ) ^ 2))) ^ 2 := key
    _ ≤ (∑ j ∈ Icc j0 j1, Real.sqrt (Kf j / (j.factorial : ℝ)) * Real.sqrt (degNormSq f j)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) hle 2
    _ ≤ (∑ j ∈ Icc j0 j1, Kf j / (j.factorial : ℝ)) * ∑ j ∈ Icc j0 j1, degNormSq f j :=
        lev_win_sqrt_cs _ _ _ (fun j hj => div_nonneg (hK0 j hj) (Nat.cast_nonneg _))
          (fun j _ => degNormSq_nonneg f j)

end GwExponent.Algebra
