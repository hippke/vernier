-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuDegree
import GwExponent.Algebra.NuErr
import GwExponent.Algebra.NuWalshT
import GwExponent.Algebra.SpineSpread
import GwExponent.Algebra.SpineTau

/-!
# NORMN Thm 7 (finite form): spread detectors under the existence hypothesis (N*) (package `NuThm`)

Source: NORMN.md Thm 3 (existence version), Thm 4 (approximate version) and Thm 7 (finite form), on top of MLS
Thm 4.3. Generic labels: `∑ μ² ≤ h²`, frame bound `C0 h^{2ℓ}` at every `ℓ ≥ 8` (`C0` contains MLS's `1/N`).

Statement `nu_size_bound`. `f` any cube function (every function on the cube is multilinear: (H1) is automatic
here), `σ² = nullVar f > 0`, `(c, K)`-spread, window `[j_lo, j_hi]` with `8 ≤ j_lo`, (L), (U) as in MLS Thm 4.3,
depths `d j ≥ 1`. For each `j` in the window: frames `Fr j : Ω j → TFrame ι j r` (valid, `d j` levels; the
permutation-closed family is `{π_* Fr j ρ}`, `M_j = |Ω j|` orbits), and (N*):
`walshT f j = Sym(∑ t) + E_j`, `∑ ‖t‖ ≤ N'' √(j!) σ`, `‖E_j‖ ≤ ε_j √(j!) σ`, with
`∑_j √(C0 h^{2j}/j!) ε_j ≤ c/16` (NORMN's `∑ √(C_0 λ_j) ε_j ≤ c/16`). Then
`1 < 4 K r C0 ∑_j M_j d_j / τ_j`, `τ_j = tauJ c W (2N'') h j d_j = min 1 ((c √(j!)/(16 W N'' h^j))^{2/d_j})`.
This is NORMN's `r ≥ N_lab / (4 K C_0 ∑_j M_j d_j/τ_j)` with strict inequality.

Proof plan (as MLS Thm 4.3 / `SpineThm`, with the error term of Thm 4).
1. `W := j_hi - j_lo + 1 > 0`; for `j` in the window `τ_j > 0` (`tauJ_pos`, `2N'' > 0`) and
   `2N'' h^j √τ_j^{d_j} ≤ c √(j!)/(8W)` (`tauJ_bound`, needs `1 ≤ d_j`).
2. For each window `j`: `nu_degree_level` gives `Er_j` (`‖Er_j‖ ≤ ε_j √(j!) σ`) and `E_j` (`choose`, for `j` outside
   the window take `∅` / `0`, via `if` or `Finset.biUnion` over `Icc` with membership proofs: use
   `∀ j ∈ Icc jlo jhi, ∃ …` then `choose` with dependent membership, or `Classical.choose` inside `if h : j ∈ Icc …`).
   `E := (Icc jlo jhi).biUnion E_j`; mass `|E| ≤ ∑_j |Θ| M_j d_j r C0/τ_j` (`card_biUnion_le_real`).
3. Off `E`, for window `j`: `tEval (walshT f j) = j! degPart f j` (`nu_tEval_walshT`), so
   `|degPart f j (μθ)| ≤ (N'' √(j!) σ h^j √τ^d + |tEval Er_j (μθ)|)/j! ≤ cσ/(16W) + |tEval Er_j (μθ)|/j!`
   (`√(j!)² = j!`, `Real.sq_sqrt`, `div_le_div_of_nonneg_right`).
4. Error: `eθ |tEval Er_j| ≤ √(C0 h^{2j}) ‖Er_j‖` (`nu_err_resp` with `hF j`, `8 ≤ j`), and
   `√(C0 h^{2j}) ε_j √(j!) σ / j! = √(C0 h^{2j}/j!) ε_j σ` (`Real.sqrt_div'`, `Real.sqrt_mul_self`); summed `≤ cσ/16`.
5. `shift_eq_sum_degPart` (Walsh.lean), split `Icc 1 |ι|` into `Ico 1 jlo`, the window, `Ioc jhi |ι|` (window
   terms beyond `|ι|` are `0`-or-nonnegative extra terms: `degPart` vanishes there, `powersetCard_eq_empty`);
   `eθ (if θ ∈ E then 0 else |shift|) ≤ cσ/8 + cσ/8 + W · cσ/(16W) + cσ/16 = 3cσ/8` (monotonicity and
   additivity of `eθ`: unfold, `Finset.sum_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_div`).
6. `spread_mass_lower` (SpineSpread): `1 < 4K |E|/|Θ|`; `|Θ| > 0` (else `gap = 0` contradicts spread with
   `c σ > 0`); `|E|/|Θ| ≤ ∑_j M_j d_j r C0/τ_j` (`div_le_iff₀`); rearrange (`Finset.mul_sum`).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- The uniform average is additive. -/
private lemma eθ_add_aux (φ ψ : Θ → ℝ) : eθ (fun θ => φ θ + ψ θ) = eθ φ + eθ ψ := by
  unfold eθ
  rw [Finset.sum_add_distrib, add_div]

/-- The uniform average commutes with a finite sum. -/
private lemma eθ_sum_aux {α : Type*} (s : Finset α) (φ : α → Θ → ℝ) :
    eθ (fun θ => ∑ a ∈ s, φ a θ) = ∑ a ∈ s, eθ (φ a) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

/-- The uniform average commutes with division by a constant. -/
private lemma eθ_div_aux (φ : Θ → ℝ) (a : ℝ) : eθ (fun θ => φ θ / a) = eθ φ / a := by
  unfold eθ
  rw [← Finset.sum_div, div_right_comm]

/-- The uniform average is monotone. -/
private lemma eθ_mono_aux {φ ψ : Θ → ℝ} (h : ∀ θ, φ θ ≤ ψ θ) : eθ φ ≤ eθ ψ := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- The uniform average of a nonnegative constant is at most the constant. -/
private lemma eθ_const_aux {k : ℝ} (hk : 0 ≤ k) : eθ (fun _ : Θ => k) ≤ k := by
  unfold eθ
  rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h | h
  · simp [h, hk]
  · have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel_left₀ k hpos.ne')

/-- One window degree off the exceptional set: `|F_j(μ_θ)| ≤ |Er(μ_θ)|/F + k σ` with `F = j!`. -/
private lemma window_point_aux {F dp E A σ k : ℝ} (hF : 0 < F) (hσ : 0 ≤ σ)
    (hd : |F * dp - E| ≤ Real.sqrt F * σ * A) (hA : A ≤ k * Real.sqrt F) :
    |dp| ≤ |E| / F + k * σ := by
  have hsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF.le
  have hs0 : 0 ≤ Real.sqrt F := Real.sqrt_nonneg _
  have hb : Real.sqrt F * σ * A ≤ F * (k * σ) := by
    have h := mul_le_mul_of_nonneg_left hA (mul_nonneg hs0 hσ)
    have e : Real.sqrt F * σ * (k * Real.sqrt F) = (Real.sqrt F * Real.sqrt F) * (k * σ) := by ring
    rw [e, hsq] at h
    exact h
  have h1 : |F * dp| ≤ |E| + F * (k * σ) := by
    have h2 := abs_add_le (F * dp - E) E
    rw [sub_add_cancel] at h2
    linarith
  rw [abs_mul, abs_of_pos hF] at h1
  have h3 : |dp| ≤ (|E| + F * (k * σ)) / F := by
    rw [le_div_iff₀ hF]; linarith
  calc |dp| ≤ (|E| + F * (k * σ)) / F := h3
    _ = |E| / F + k * σ := by rw [add_div, mul_div_cancel_left₀ _ hF.ne']

/-- The error term of one degree: `E_θ |Er(μ_θ)| / F ≤ √(K/F) ε σ` from the response bound and `‖Er‖ ≤ ε √F σ`. -/
private lemma err_term_aux {K F ε σ T X : ℝ} (hF : 0 < F)
    (h1 : X ≤ Real.sqrt K * T) (hT : T ≤ ε * Real.sqrt F * σ) :
    X / F ≤ Real.sqrt (K / F) * ε * σ := by
  have hsq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF.le
  have h2 : X / F ≤ Real.sqrt K * (ε * Real.sqrt F * σ) / F :=
    div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg _))) hF.le
  have h3 : Real.sqrt K * (ε * Real.sqrt F * σ) / F = Real.sqrt (K / F) * ε * σ := by
    have hs : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
    rw [Real.sqrt_div' K hF.le]
    have e : Real.sqrt K * (ε * Real.sqrt F * σ) / F
        = Real.sqrt K * ε * σ * Real.sqrt F / (Real.sqrt F * Real.sqrt F) := by
      rw [hsq]; ring
    rw [e]
    field_simp
  linarith

theorem nu_size_bound (μ : Θ → ι → ℝ) {h C0 c K N : ℝ} (hh : 0 < h) (hμ : ∀ θ, ∑ i, μ θ i ^ 2 ≤ h ^ 2)
    (hC0 : 0 ≤ C0) (hF : ∀ ℓ, 8 ≤ ℓ → FrameBound μ ℓ (C0 * h ^ (2 * ℓ))) (hc : 0 < c) (hK : 0 < K)
    (hN : 0 < N) (f : (ι → Bool) → ℝ) (hσ : 0 < nullVar f) (hsp : IsSpread μ f c K)
    {jlo jhi : ℕ} (hlo : 8 ≤ jlo) (hlh : jlo ≤ jhi)
    (hL : eθ (fun θ => ∑ j ∈ Ico 1 jlo, |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (hU : eθ (fun θ => ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|) ≤ c * Real.sqrt (nullVar f) / 8)
    (d : ℕ → ℕ) (hd : ∀ j ∈ Icc jlo jhi, 1 ≤ d j) {r : ℕ} (Ω : ℕ → Type*) [∀ j, Fintype (Ω j)]
    (Fr : (j : ℕ) → Ω j → TFrame ι j r)
    (hval : ∀ j ∈ Icc jlo jhi, ∀ ρ, (Fr j ρ).Valid ∧ (Fr j ρ).D + 1 = d j)
    (ε : ℕ → ℝ)
    (hdec : ∀ j ∈ Icc jlo jhi, NuDecomp (walshT f j) (Fr j)
      (N * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f))
      (ε j * Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar f)))
    (herr : ∑ j ∈ Icc jlo jhi, Real.sqrt (C0 * h ^ (2 * j) / (j.factorial : ℝ)) * ε j ≤ c / 16) :
    1 < 4 * K * r * C0 *
      ∑ j ∈ Icc jlo jhi, (Fintype.card (Ω j) : ℝ) * d j / tauJ c ((jhi : ℝ) - jlo + 1) (2 * N) h j (d j) := by
  have hσpos : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.mpr hσ
  set σ := Real.sqrt (nullVar f) with hσdef
  have hσ0 : 0 ≤ σ := hσpos.le
  set W : ℝ := (jhi : ℝ) - jlo + 1 with hWdef
  have hjlo : (jlo : ℝ) ≤ jhi := by exact_mod_cast hlh
  have hW : 0 < W := by rw [hWdef]; linarith
  have hWne : W ≠ 0 := hW.ne'
  have hN2 : 0 < 2 * N := by linarith
  have hcardW : ((Icc jlo jhi).card : ℝ) = W := by
    rw [Nat.card_Icc, Nat.cast_sub (show jlo ≤ jhi + 1 by omega), Nat.cast_add, Nat.cast_one, hWdef]
    ring
  -- per-degree data: the exceptional set and the error tensor of `nu_degree_level`
  have key : ∀ j : ℕ, ∃ (Er : (Fin j → ι) → ℝ) (E : Finset Θ), j ∈ Icc jlo jhi →
      tNorm Er ≤ ε j * Real.sqrt (j.factorial : ℝ) * σ ∧
      (E.card : ℝ) ≤ Fintype.card Θ * (Fintype.card (Ω j) * (d j * r * C0 / tauJ c W (2 * N) h j (d j))) ∧
      ∀ θ ∉ E, |tEval (walshT f j) (μ θ) - tEval Er (μ θ)| ≤
        N * Real.sqrt (j.factorial : ℝ) * σ * h ^ j * Real.sqrt (tauJ c W (2 * N) h j (d j)) ^ d j := by
    intro j
    by_cases hj : j ∈ Icc jlo jhi
    · have hτ : 0 < tauJ c W (2 * N) h j (d j) := tauJ_pos hc hW hN2 hh j (d j)
      obtain ⟨Er, hEr, E, hcard, hoff⟩ :=
        nu_degree_level μ hh hμ hC0 hF hτ (Fr j) (hval j hj) (hdec j hj)
      exact ⟨Er, E, fun _ => ⟨hEr, hcard, hoff⟩⟩
    · exact ⟨0, ∅, fun hm => absurd hm hj⟩
  choose Er E hE using key
  set S : ℝ := ∑ j ∈ Icc jlo jhi, (Fintype.card (Ω j) : ℝ) * d j / tauJ c W (2 * N) h j (d j) with hSdef
  set Etot : Finset Θ := (Icc jlo jhi).biUnion E with hEtot
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    div_nonneg (by positivity) (tauJ_pos hc hW hN2 hh j (d j)).le
  -- the mass of the exceptional set
  have hcardE : (Etot.card : ℝ) ≤ Fintype.card Θ * ((r : ℝ) * C0 * S) := by
    have h1 : (Etot.card : ℝ) ≤ ∑ j ∈ Icc jlo jhi, (Fintype.card Θ : ℝ) *
        (Fintype.card (Ω j) * (d j * r * C0 / tauJ c W (2 * N) h j (d j))) :=
      card_biUnion_le_real (Icc jlo jhi) E
        (fun j => (Fintype.card Θ : ℝ) * (Fintype.card (Ω j) * (d j * r * C0 / tauJ c W (2 * N) h j (d j))))
        (fun j hj => (hE j hj).2.1)
    have h2 : ∑ j ∈ Icc jlo jhi, (Fintype.card Θ : ℝ) *
        (Fintype.card (Ω j) * (d j * r * C0 / tauJ c W (2 * N) h j (d j)))
        = Fintype.card Θ * ((r : ℝ) * C0 * S) := by
      rw [hSdef, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    linarith
  have hfrac : (Etot.card : ℝ) / Fintype.card Θ ≤ (r : ℝ) * C0 * S := by
    apply div_le_of_le_mul₀ (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) hS0)
    linarith [hcardE, mul_comm ((Fintype.card Θ : ℝ)) ((r : ℝ) * C0 * S)]
  -- the shift off the exceptional set, pointwise
  have hpt : ∀ θ : Θ, (if θ ∈ Etot then (0 : ℝ) else |shift μ f θ|) ≤
      (∑ j ∈ Ico 1 jlo, |degPart f j (μ θ)| + ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|)
        + ∑ j ∈ Icc jlo jhi, |tEval (Er j) (μ θ)| / (j.factorial : ℝ) + c * σ / 16 := by
    intro θ
    by_cases hθ : θ ∈ Etot
    · rw [if_pos hθ]
      have h0 : 0 ≤ c * σ / 16 := div_nonneg (mul_nonneg hc.le hσ0) (by norm_num)
      have h1 : 0 ≤ ∑ j ∈ Ico 1 jlo, |degPart f j (μ θ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h3 : 0 ≤ ∑ j ∈ Icc jlo jhi, |tEval (Er j) (μ θ)| / (j.factorial : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · rw [if_neg hθ]
      have hθE : ∀ j ∈ Icc jlo jhi, θ ∉ E j := fun j hj hm => hθ (Finset.mem_biUnion.2 ⟨j, hj, hm⟩)
      have hsh : |shift μ f θ| ≤ ∑ j ∈ Icc 1 (Fintype.card ι), |degPart f j (μ θ)| := by
        rw [shift_eq_sum_degPart]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsub : Icc 1 (Fintype.card ι) ⊆ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι) := by
        intro a ha
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
        omega
      have hd1 : Disjoint (Ico 1 jlo) (Icc jlo jhi) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_Ico, Finset.mem_Icc] at ha hb
        omega
      have hd2 : Disjoint (Ico 1 jlo ∪ Icc jlo jhi) (Ioc jhi (Fintype.card ι)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioc] at ha hb
        omega
      have hunion : ∑ j ∈ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)|
          = ∑ j ∈ Ico 1 jlo, |degPart f j (μ θ)| + ∑ j ∈ Icc jlo jhi, |degPart f j (μ θ)|
            + ∑ j ∈ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| := by
        rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have hle : ∑ j ∈ Icc 1 (Fintype.card ι), |degPart f j (μ θ)|
          ≤ ∑ j ∈ (Ico 1 jlo ∪ Icc jlo jhi) ∪ Ioc jhi (Fintype.card ι), |degPart f j (μ θ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      have hwin : ∑ j ∈ Icc jlo jhi, |degPart f j (μ θ)|
          ≤ ∑ j ∈ Icc jlo jhi, (|tEval (Er j) (μ θ)| / (j.factorial : ℝ) + (c / (16 * W)) * σ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hEj := (hE j hj).2.2 θ (hθE j hj)
        have hb := tauJ_bound (c := c) (W := W) (N := 2 * N) (h := h) (j := j) hc hW hN2 hh (hd j hj)
        have hA : N * h ^ j * Real.sqrt (tauJ c W (2 * N) h j (d j)) ^ d j
            ≤ c / (16 * W) * Real.sqrt (j.factorial : ℝ) := by
          have e1 : c * Real.sqrt (j.factorial : ℝ) / (8 * W)
              = 2 * (c / (16 * W) * Real.sqrt (j.factorial : ℝ)) := by
            field_simp
            ring
          linarith
        have hdv : |(j.factorial : ℝ) * degPart f j (μ θ) - tEval (Er j) (μ θ)|
            ≤ Real.sqrt (j.factorial : ℝ) * σ * (N * h ^ j * Real.sqrt (tauJ c W (2 * N) h j (d j)) ^ d j) := by
          rw [nu_tEval_walshT] at hEj
          refine le_trans hEj (le_of_eq ?_)
          ring
        exact window_point_aux (by exact_mod_cast Nat.factorial_pos j) hσ0 hdv hA
      have hconst : ∑ j ∈ Icc jlo jhi, (c / (16 * W)) * σ = c * σ / 16 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardW]
        field_simp
      rw [Finset.sum_add_distrib, hconst] at hwin
      linarith
  -- the mean of the shift off the exceptional set
  have hQ_part : eθ (fun θ => ∑ j ∈ Icc jlo jhi, |tEval (Er j) (μ θ)| / (j.factorial : ℝ)) ≤ c / 16 * σ := by
    rw [eθ_sum_aux]
    calc ∑ j ∈ Icc jlo jhi, eθ (fun θ => |tEval (Er j) (μ θ)| / (j.factorial : ℝ))
        ≤ ∑ j ∈ Icc jlo jhi, Real.sqrt (C0 * h ^ (2 * j) / (j.factorial : ℝ)) * ε j * σ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [eθ_div_aux]
          exact err_term_aux (Nat.cast_pos.mpr (Nat.factorial_pos j))
            (nu_err_resp μ (K := C0 * h ^ (2 * j)) (mul_nonneg hC0 (pow_nonneg hh.le _))
              (hF j (le_trans hlo (Finset.mem_Icc.mp hj).1)) (Er j))
            ((hE j hj).1)
      _ = (∑ j ∈ Icc jlo jhi, Real.sqrt (C0 * h ^ (2 * j) / (j.factorial : ℝ)) * ε j) * σ := by
          rw [Finset.sum_mul]
      _ ≤ c / 16 * σ := mul_le_mul_of_nonneg_right herr hσ0
  have hmain := eθ_mono_aux hpt
  simp only [eθ_add_aux] at hmain
  have hk0 : (0 : ℝ) ≤ c * σ / 16 := div_nonneg (mul_nonneg hc.le hσ0) (by norm_num)
  have hg : eθ (fun θ => if θ ∈ Etot then (0 : ℝ) else |shift μ f θ|) ≤ 3 * c * σ / 8 := by
    linarith [eθ_const_aux (Θ := Θ) hk0, hL, hU, hQ_part, hmain]
  have hfin := spread_mass_lower μ f hc hK hσ hsp Etot hg
  have hK4 : 0 ≤ 4 * K := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac hK4
  have e4 : 4 * K * r * C0 * S = 4 * K * ((r : ℝ) * C0 * S) := by ring
  rw [e4]
  linarith

end GwExponent.Algebra
