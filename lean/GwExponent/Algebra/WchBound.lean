-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.LevBlockFrame

/-!
# Window chi-square bound, pointwise (package `WchBound`)

Source: `TOEPLITZ.md` sect. 7 (first bullet, sign model) and sect. 8 (`window_chi2`).

Statement. If `f : (ι → Bool) → ℝ` depends only on the letters in a finite set `W` (`DepOn W f`), then for
EVERY real vector `y` (no condition `|yᵢ| ≤ 1` is needed: `mlExt f y = E₀[f · ∏(1 + yᵢ sgn xᵢ)]` is a polynomial
identity)
  `(F(y) - F(0))² ≤ (∏_{i ∈ W} (1 + yᵢ²) - 1) · Var₀ f`,
and the same for `shift μ f θ` with `y = μ θ`. (`∏_{i ∈ W} (1 + yᵢ²) - 1` is `blockChi2 y W` of `ProdDefs`, by `rfl`.)

Proof plan (copy the pattern of `lev_shift_sq_chirp_block` in `LevBlockFrame.lean`, lines 74-98).
1. `wch_window_chi2_shift` first. Use `block_shift_bound` (`ProdBlock`) with `κ = Unit`, `s = {()}`
   (`Finset.singleton_nonempty ()`), `B = fun _ => W`, disjointness `fun a _ b _ hab => absurd (Subsingleton.elim a b) hab`,
   `Z = centre f`, `hZ : DepOn (({()} : Finset Unit).biUnion fun _ => W) (centre f)` by
   `have hU : (({()} : Finset Unit).biUnion fun _ => W) = W := by simp` and `depOn_centre hW`,
   `hFI` by `lev_centredIn_of_inL20 ⟨depOn_centre hW, by rw [mlExt_centre, sub_self]⟩`.
   `simp only [Finset.prod_singleton] at hb`.
2. `shift μ (centre f) θ = shift μ f θ`: `simp only [shift, mlExt_centre]; ring`.
   `nullVar (centre f) = nullVar f`:
   `rw [lev_nullVar_of_centred (f := centre f) (by rw [mlExt_centre, sub_self]), mlExt_centre_sq]`.
3. Square: `pow_le_pow_left₀ (abs_nonneg _) hb 2`, `sq_abs`, `mul_pow`, `Real.sq_sqrt (nullVar_nonneg f)`,
   `Real.sq_sqrt` of `0 ≤ blockChi2 (μ θ) W` (prove `1 ≤ ∏ (1 + yᵢ²)` by `Finset.one_le_prod'`-style
   `Finset.prod_le_prod₀` against the constant `1`, as in `ProdBlock.one_le_prod_one_add_sq`, which is private),
   then `mul_comm`. Note `blockChi2 (μ θ) W` unfolds by `rfl` to the product form of the statement.
4. `wch_window_chi2`: apply step 1 with `Θ = Unit`, `μ = fun _ => y`, `θ = ()`; `shift (fun _ => y) f () = mlExt f y - mlExt f 0`
   holds by `rfl`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

omit [Fintype ι] [DecidableEq ι] in
/-- The window product `∏_{i ∈ W} (1 + yᵢ²)` is at least `1`. -/
private lemma wch_one_le_prod (y : ι → ℝ) (W : Finset ι) : 1 ≤ ∏ i ∈ W, (1 + y i ^ 2) := by
  have h := Finset.prod_le_prod₀ (s := W) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + y i ^ 2)
    (fun i _ => zero_le_one) (fun i _ => by show (1 : ℝ) ≤ 1 + y i ^ 2; linarith [sq_nonneg (y i)])
  simpa using h

/-- Window chi-square bound for the response at one label. -/
theorem wch_window_chi2_shift (μ : Θ → ι → ℝ) {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f) (θ : Θ) :
    shift μ f θ ^ 2 ≤ (∏ i ∈ W, (1 + μ θ i ^ 2) - 1) * nullVar f := by
  -- one block `W` (`κ = Unit`, `s = {()}`) for the centred function `centre f`
  have hU : (({()} : Finset Unit).biUnion fun _ => W) = W := by simp
  have hFI : ∀ t ∈ ({()} : Finset Unit), CentredIn ((fun _ : Unit => W) t) (centre f) := by
    intro t _
    exact lev_centredIn_of_inL20 ⟨depOn_centre hW, by rw [mlExt_centre, sub_self]⟩
  have hb := block_shift_bound μ ({()} : Finset Unit) (Finset.singleton_nonempty ()) (fun _ => W)
    (fun a _ b _ hab => absurd (Subsingleton.elim a b) hab) (centre f)
    (by rw [hU]; exact depOn_centre hW) hFI θ
  simp only [Finset.prod_singleton] at hb
  have hsh : shift μ (centre f) θ = shift μ f θ := by
    simp only [shift, mlExt_centre]
    ring
  have hnv : nullVar (centre f) = nullVar f := by
    rw [lev_nullVar_of_centred (f := centre f) (by rw [mlExt_centre, sub_self]), mlExt_centre_sq]
  rw [hsh, hnv] at hb
  have hP : 0 ≤ blockChi2 (μ θ) W := by
    unfold blockChi2
    linarith [wch_one_le_prod (μ θ) W]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (nullVar_nonneg f), Real.sq_sqrt hP] at hsq
  exact hsq.trans_eq (mul_comm _ _)

/-- Window chi-square bound at an arbitrary real mean vector `y`. -/
theorem wch_window_chi2 (y : ι → ℝ) {W : Finset ι} {f : (ι → Bool) → ℝ} (hW : DepOn W f) :
    (mlExt f y - mlExt f 0) ^ 2 ≤ (∏ i ∈ W, (1 + y i ^ 2) - 1) * nullVar f := by
  have h := wch_window_chi2_shift (Θ := Unit) (fun _ => y) hW ()
  exact h

end GwExponent.Algebra
