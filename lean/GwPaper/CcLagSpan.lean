-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CcDefs

/-!
# CcLagSpan: monomials are combinations of Laguerre polynomials (package)

Statement `cc_pow_mem_lag_span`: for every `k` there are reals `β_0, …, β_k` with
`x^k = Σ_{m ≤ k} β_m L_m(x)` for all real `x`.

Used by CcCompleteMgf (orthogonality to all `L_m` implies vanishing moments).

## Proof plan (strong induction on `k`)
1. Split off the top term of `lagL k`: `lagL k x = (-1)^k / k! * x^k + Σ_{i<k} c_i x^i` with
   `c_i = (-1)^i C(k+1, k-i)/i!` (`Finset.sum_range_succ`, `Nat.sub_self`, `Nat.choose_zero_right`).
2. Hence `x^k = (-1)^k k! (lagL k x - Σ_{i<k} c_i x^i)` (`(-1)^k * (-1)^k = 1`, `k! ≠ 0`; `field_simp`).
3. By the induction hypothesis each `x^i` (`i < k`) equals `Σ_{m ≤ i} β^{(i)}_m L_m(x)`; extend each `β^{(i)}` by zero
   to `range (k+1)` (`Finset.sum_subset` with `range (i+1) ⊆ range (k+1)` and the zero extension
   `fun m => if m ≤ i then β^{(i)} m else 0`), swap the finite sums (`Finset.sum_comm`) and collect coefficients:
   `β_m = (-1)^k k! (δ_{mk} - Σ_{i<k} c_i β^{(i)}_m)`.
   Use `Classical.choose` on the IH (`Nat.strong_induction_on`), or prove the stronger statement
   `∀ k, ∀ i ≤ k, ∃ β, ∀ x, x^i = Σ_{m ∈ range (k+1)} β m * lagL m x` by ordinary induction on `k`.
-/

noncomputable section

namespace GwPaper.Cr

/-- `f` is a combination of `L_0, …, L_k`. -/
private def ccLsP (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ β : ℕ → ℝ, ∀ x : ℝ, f x = ∑ m ∈ Finset.range (k + 1), β m * lagL m x

private lemma ccLsP_add {k : ℕ} {f g : ℝ → ℝ} (hf : ccLsP k f) (hg : ccLsP k g) :
    ccLsP k (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun m => a m + b m, fun x => ?_⟩
  show f x + g x = _
  rw [ha x, hb x, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma ccLsP_smul {k : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : ccLsP k f) :
    ccLsP k (fun x => c * f x) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun m => c * a m, fun x => ?_⟩
  show c * f x = _
  rw [ha x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma ccLsP_mono {k l : ℕ} (hkl : k ≤ l) {f : ℝ → ℝ} (hf : ccLsP k f) :
    ccLsP l f := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun m => if m ≤ k then a m else 0, fun x => ?_⟩
  rw [ha x]
  have h1 : ∑ m ∈ Finset.range (k + 1), a m * lagL m x
      = ∑ m ∈ Finset.range (k + 1), (if m ≤ k then a m else 0) * lagL m x := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp [this]
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkl)) ?_
  intro m hm hm'
  simp only [Finset.mem_range] at hm'
  have : ¬ m ≤ k := fun h => hm' (Nat.lt_succ_of_le h)
  simp [this]

private lemma ccLsP_sub {k : ℕ} {f g : ℝ → ℝ} (hf : ccLsP k f) (hg : ccLsP k g) :
    ccLsP k (fun x => f x - g x) := by
  have := ccLsP_add hf (ccLsP_smul (-1) hg)
  convert this using 2 with x
  ring

private lemma ccLsP_sum {k : ℕ} (s : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (h : ∀ i ∈ s, ccLsP k (f i)) : ccLsP k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x => by simp⟩
  | insert a s ha ih =>
    have h1 := ccLsP_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert h1 using 2 with x
    rw [Finset.sum_insert ha]

private lemma ccLsP_lagL (k : ℕ) : ccLsP k (fun x => lagL k x) := by
  refine ⟨fun m => if m = k then 1 else 0, fun x => ?_⟩
  simp

private lemma ccLs_main (k : ℕ) : ∀ i ≤ k, ccLsP k (fun x => x ^ i) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i k with hik | hik
    · exact ccLsP_mono (le_of_lt hik) (ih i hik i le_rfl)
    · have hik' : i = k := le_antisymm hi hik
      subst hik'
      set g : ℕ → ℝ → ℝ := fun j x =>
        (-1 : ℝ) ^ j * (((i + 1).choose (i - j) : ℕ) : ℝ) * x ^ j / (j.factorial : ℝ) with hg
      have hL : ∀ x, lagL i x = ∑ j ∈ Finset.range i, g j x + (-1 : ℝ) ^ i * x ^ i / (i.factorial : ℝ) := by
        intro x
        unfold lagL
        rw [Finset.sum_range_succ]
        simp [hg]
      have hx : ∀ x, x ^ i = (-1 : ℝ) ^ i * (i.factorial : ℝ) * (lagL i x - ∑ j ∈ Finset.range i, g j x) := by
        intro x
        rw [hL x]
        have hf : (i.factorial : ℝ) ≠ 0 := by positivity
        have h2 : ((-1 : ℝ) ^ i) * (-1 : ℝ) ^ i = 1 := by
          rw [← mul_pow]; simp
        field_simp
        linear_combination (-(x ^ i)) * h2
      have hs : ccLsP i (fun x => ∑ j ∈ Finset.range i, g j x) := by
        apply ccLsP_sum
        intro j hj
        have hj' : j < i := Finset.mem_range.mp hj
        have := ccLsP_smul ((-1 : ℝ) ^ j * (((i + 1).choose (i - j) : ℕ) : ℝ) / (j.factorial : ℝ))
          (ccLsP_mono (le_of_lt hj') (ih j hj' j le_rfl))
        convert this using 2 with x
        simp only [hg]
        ring
      have := ccLsP_smul ((-1 : ℝ) ^ i * (i.factorial : ℝ)) (ccLsP_sub (ccLsP_lagL i) hs)
      convert this using 2 with x
      exact hx x

theorem cc_pow_mem_lag_span (k : ℕ) :
    ∃ β : ℕ → ℝ, ∀ x : ℝ, x ^ k = ∑ m ∈ Finset.range (k + 1), β m * lagL m x := by
  obtain ⟨β, hβ⟩ := ccLs_main k k le_rfl
  exact ⟨β, hβ⟩

end GwPaper.Cr
