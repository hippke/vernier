-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.DetCCMean
import GwExponent.Algebra.CCSDefs

/-!
# Null variance and spread criterion of the colour-coded product, without `SQDefs` (package `CCSNull`, PROVED)

Verbatim copies (renamed `ccs_*`) of the proved `DetCCVar` (`cc_nullVar`), `DetCCSpread` (`cc_shift`,
`cc_isSpread_iff`) and `DetSpreadAux.isSpread_mono`. Reason: `DetCCVar` imports `DetSpreadAux`, which imports
`SQDegParts`/`SQDefs`; `SQDefs` and part Str's `StrSlice` both declare `GwExponent.Algebra.slice`, so no file can
import both `DetCCVar` and `StrMain` (name clash in the frozen tree, reported in the design report).
This file imports only `DetCCMean` (compatible with `StrMain`), so `CCSMain` can combine the existence result with
`str_lower_asymp`. Already proved (no sorry).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local copy of `mlExt_zero_eq_expect_null` (DetSpreadAux), to avoid importing `SQDefs`. -/
theorem ccsn_mlExt_zero_eq (f : (ι → Bool) → ℝ) :
    mlExt f 0 = GwExponent.Streaming.expect nullLaw f := by
  rfl

/-- `expect` is additive in the function. -/
private lemma ccsn_expect_add (P : (ι → Bool) → ℝ) (f g : (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => f x + g x) = GwExponent.Streaming.expect P f + GwExponent.Streaming.expect P g := by
  unfold GwExponent.Streaming.expect
  simp only [mul_add, Finset.sum_add_distrib]

/-- `expect` commutes with a constant factor. -/
private lemma ccsn_expect_const_mul (P : (ι → Bool) → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => c * f x) = c * GwExponent.Streaming.expect P f := by
  unfold GwExponent.Streaming.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `expect` commutes with a finite sum of functions. -/
private lemma ccsn_expect_sum {κ : Type*} (P : (ι → Bool) → ℝ) (s : Finset κ) (g : κ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, GwExponent.Streaming.expect P (g k) := by
  unfold GwExponent.Streaming.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- `expect` commutes with a list sum (induction on the list). -/
private lemma ccsn_expect_list {Λ : Type*} (P : (ι → Bool) → ℝ) (l : List Λ) (G : Λ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => (l.map (fun θ => G θ x)).sum) = (l.map (fun θ => GwExponent.Streaming.expect P (G θ))).sum := by
  induction l with
  | nil => simp [GwExponent.Streaming.expect]
  | cons θ l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ccsn_expect_add, ih]

/-- Square of a list sum as a double list sum of products. -/
private lemma ccsn_sq_list {Λ : Type*} (l : List Λ) (f : Λ → ℝ) :
    (l.map f).sum ^ 2 = (l.map (fun θ => (l.map (fun θ' => f θ * f θ')).sum)).sum := by
  rw [sq, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro θ _
  rw [List.sum_map_mul_left]

/-- Squared list sum under `expect`: the double list sum of pairwise expectations. -/
private lemma ccsn_expect_sq_list {Λ : Type*} (P : (ι → Bool) → ℝ) (l : List Λ) (G : Λ → (ι → Bool) → ℝ) :
    GwExponent.Streaming.expect P (fun x => (l.map (fun θ => G θ x)).sum ^ 2) =
      (l.map (fun θ => (l.map (fun θ' => GwExponent.Streaming.expect P (fun x => G θ x * G θ' x))).sum)).sum := by
  have h1 : ∀ x, (l.map (fun θ => G θ x)).sum ^ 2 =
      (l.map (fun θ => (l.map (fun θ' => G θ x * G θ' x)).sum)).sum :=
    fun x => ccsn_sq_list l (fun θ => G θ x)
  simp only [h1, ccsn_expect_list]

/-- The coordinate-block inner product `⟨a, sgn x⟩_c` depends only on the letters of colour `c`. -/
private lemma ccsn_depOn_ccLin (a : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) :
    DepOn (Finset.univ.filter (fun i => addr i / 2 ^ e = c)) (fun x => ccLin a addr e c (fun i => sgn (x i))) := by
  intro x x' h
  unfold ccLin
  exact Finset.sum_congr rfl fun i hi => by simp [h i hi]

/-- Second moment of two signs under the fair law: `E₀[sgn xᵢ sgn xⱼ] = [i = j]`. -/
theorem ccs_expect_sgn_mul (i j : ι) :
    expect nullLaw (fun x => sgn (x i) * sgn (x j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    subst hij
    have hone : ∀ x : ι → Bool, sgn (x i) * sgn (x i) = 1 := by
      intro x
      cases x i <;> norm_num [sgn]
    simp only [hone]
    unfold GwExponent.Streaming.expect
    simp only [mul_one]
    exact prodLaw_sum_one (fun _ : ι => (0 : ℝ))
  · rw [if_neg hij]
    have hdisj : (({i, j} : Finset ι) : Set ι).PairwiseDisjoint (fun t => ({t} : Finset ι)) := by
      intro a _ b _ hab
      exact Finset.disjoint_singleton.2 hab
    have hdep : ∀ t ∈ ({i, j} : Finset ι), DepOn ({t} : Finset ι) (fun x => sgn (x t)) := by
      intro t _ x x' h
      simp only [h t (Finset.mem_singleton_self t)]
    have hm := mlExt_prod_of_depOn ({i, j} : Finset ι) (fun t => ({t} : Finset ι)) hdisj
      (fun t x => sgn (x t)) hdep 0
    simp only [Finset.prod_pair hij, mlExt_sgn, Pi.zero_apply] at hm
    rw [← ccsn_mlExt_zero_eq, hm]
    ring

theorem ccs_null_ccLin_mul (a b : ι → ℝ) (addr : ι → ℕ) (e c : ℕ) :
    expect nullLaw (fun x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) =
      ccLin a addr e c b := by
  have key : ∀ i j : ι, expect nullLaw (fun x => a i * sgn (x i) * (b j * sgn (x j))) =
      a i * b j * (if i = j then 1 else 0) := by
    intro i j
    have hfun : (fun x : ι → Bool => a i * sgn (x i) * (b j * sgn (x j))) =
        fun x => (a i * b j) * (sgn (x i) * sgn (x j)) := by
      funext x
      ring
    rw [hfun, ccsn_expect_const_mul, ccs_expect_sgn_mul]
  unfold ccLin
  simp only [Finset.sum_mul_sum, ccsn_expect_sum, key]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hi]

/-- Null mean of the colour-coded product is zero (`F(0) = 0` and `F(0) = E₀ f`). -/
private lemma ccsn_expect_cc_zero {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    expect nullLaw (cubeFn (ccExpr l wt a addr d e).toCirc) = 0 := by
  rw [← ccsn_mlExt_zero_eq, cc_mlExt_zero]

/-- Null second moment of one pair of labels: `E₀[(wt θ ∏_c ⟨a_θ, sgn x⟩_c) (wt θ' ∏_c ⟨a_θ', sgn x⟩_c)]
= wt θ wt θ' ∏_c ⟨a_θ, a_θ'⟩_c` (the colour blocks are disjoint and factorise under `E₀`). -/
private lemma ccsn_expect_pair (wt : ℝ) (wt' : ℝ) (a b : ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    expect nullLaw (fun x => (wt * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c (fun i => sgn (x i))) *
        (wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin b addr e c (fun i => sgn (x i)))) =
      wt * wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c b := by
  have hsplit : ∀ x : ι → Bool, (wt * ∏ c ∈ Finset.range (2 ^ d), ccLin a addr e c (fun i => sgn (x i))) *
      (wt' * ∏ c ∈ Finset.range (2 ^ d), ccLin b addr e c (fun i => sgn (x i))) =
      (wt * wt') * ∏ c ∈ Finset.range (2 ^ d),
        (ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) := by
    intro x
    rw [Finset.prod_mul_distrib]
    ring
  have hdisj : ((Finset.range (2 ^ d) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c)) := by
    intro c _ c' _ hcc'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter] at hi hi'
    exact hcc' (hi.2.symm.trans hi'.2)
  have hdep : ∀ c ∈ Finset.range (2 ^ d), DepOn (Finset.univ.filter (fun i => addr i / 2 ^ e = c))
      (fun x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) :=
    fun c _ x x' h => congrArg₂ (· * ·) (ccsn_depOn_ccLin a addr e c x x' h) (ccsn_depOn_ccLin b addr e c x x' h)
  simp only [hsplit]
  rw [ccsn_expect_const_mul, ← ccsn_mlExt_zero_eq,
    mlExt_prod_of_depOn (Finset.range (2 ^ d)) (fun c => Finset.univ.filter (fun i => addr i / 2 ^ e = c))
      hdisj (fun c x => ccLin a addr e c (fun i => sgn (x i)) * ccLin b addr e c (fun i => sgn (x i))) hdep 0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [ccsn_mlExt_zero_eq]
  exact ccs_null_ccLin_mul a b addr e c

theorem ccs_nullVar {Λ : Type*} (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) :
    nullVar (cubeFn (ccExpr l wt a addr d e).toCirc) = ccVar l wt a addr d e := by
  have hpt : ∀ x : ι → Bool, cubeFn (ccExpr l wt a addr d e).toCirc x =
      (l.map (fun θ => wt θ * ∏ c ∈ Finset.range (2 ^ d), ccLin (a θ) addr e c (fun i => sgn (x i)))).sum :=
    fun x => cc_eval l wt a addr d e (fun i => sgn (x i))
  unfold nullVar
  rw [ccsn_expect_cc_zero]
  simp only [hpt, ccsn_expect_sq_list, ccsn_expect_pair, ccVar, sub_zero, zero_pow two_ne_zero]



/-- Copy of `cc_shift` (DetCCSpread). -/
theorem ccs_shift {Θ : Type*} {Λ : Type*} (μ : Θ → ι → ℝ) (l : List Λ) (wt : Λ → ℝ) (a : Λ → ι → ℝ)
    (addr : ι → ℕ) (d e : ℕ) (θ : Θ) :
    shift μ (cubeFn (ccExpr l wt a addr d e).toCirc) θ = ccPoly l wt a addr d e (μ θ) := by
  unfold shift
  rw [cc_mlExt, cc_mlExt_zero, sub_zero]

/-- Copy of `cc_isSpread_iff` (DetCCSpread). -/
theorem ccs_isSpread_iff {Θ : Type*} [Fintype Θ] {Λ : Type*} (μ : Θ → ι → ℝ) (l : List Λ) (wt : Λ → ℝ)
    (a : Λ → ι → ℝ) (addr : ι → ℕ) (d e : ℕ) (c K : ℝ) :
    IsSpread μ (cubeFn (ccExpr l wt a addr d e).toCirc) c K ↔
      (c * Real.sqrt (ccVar l wt a addr d e) ≤ eθ (fun θ => ccPoly l wt a addr d e (μ θ)) ∧
        eθ (fun θ => ccPoly l wt a addr d e (μ θ) ^ 2) ≤
          K * eθ (fun θ => ccPoly l wt a addr d e (μ θ)) ^ 2) := by
  have hsq : (fun θ => shift μ (cubeFn (ccExpr l wt a addr d e).toCirc) θ ^ 2) =
      fun θ => ccPoly l wt a addr d e (μ θ) ^ 2 := by
    funext θ
    rw [ccs_shift]
  have hg : gap μ (cubeFn (ccExpr l wt a addr d e).toCirc) =
      eθ (fun θ => ccPoly l wt a addr d e (μ θ)) := by
    unfold gap
    congr 1
    funext θ
    rw [ccs_shift]
  unfold IsSpread
  rw [ccs_nullVar, hg, hsq]

/-- Copy of `isSpread_mono` (DetSpreadAux). -/
theorem ccs_isSpread_mono {Θ : Type*} [Fintype Θ] {μ : Θ → ι → ℝ} {f : (ι → Bool) → ℝ} {c K c' K' : ℝ}
    (hs : IsSpread μ f c K) (hc : c' ≤ c) (hK : K ≤ K') : IsSpread μ f c' K' := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨?_, ?_⟩
  · calc c' * Real.sqrt (nullVar f) ≤ c * Real.sqrt (nullVar f) :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ ≤ gap μ f := h1
  · calc eθ (fun θ => shift μ f θ ^ 2) ≤ K * gap μ f ^ 2 := h2
      _ ≤ K' * gap μ f ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

end GwExponent.Algebra
