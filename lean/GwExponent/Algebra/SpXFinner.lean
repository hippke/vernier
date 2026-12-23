-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXDefs

/-!
# Discrete Finner inequality with exponent 2 (package `SpXFinner`)

Source: the `l²` bond accounting of SPINE2.md Lemma 2.4 (states `R^{r'_t} ⊗ (R^{2n})^{open bonds}`, cores
`Core_t ⊗ Id_passing`). Equivalent form used here: for nonnegative factors `F_t` (`t ∈ τs`), each depending only on the
letters of the bonds `M t`, and every bond in at least two of the `M t`:
`∑_{λ} ∏_t F_t(λ) ≤ ∏_t ‖F_t‖₂`,  `‖F_t‖₂² = ∑_{λ on M t} F_t(λ)²` (`sumOn`).
(With all factors `F_t(λ) = ‖Core_t(λ)‖_F` this is exactly the open-bond transfer-matrix bound of SPINE2.)

Proof plan (induction on `nb`).
1. `nb = 0`: one assignment; `sumOn i0 ∅ (F²) = F²` (piFinset over `Fin 0`), `√(F²) = F` for `F ≥ 0`.
2. Step: split `λ = Fin.cons l λ'` (`Fin.consEquiv`/`Fintype.sum_prod_type'` with `Fin.cons_zero`, `Fin.cons_succ`).
   Let `A = {t : 0 ∈ M t}` (`|A| ≥ 2`). For fixed `λ'`: `∑_l ∏_{t∈A} F_t(l, λ') ≤ ∏_{t∈A} √(∑_l F_t(l, λ')²)`
   (`sum_prod_le_prod_sqrt` below: Cauchy-Schwarz for two factors `inner_mul_le_norm_mul_norm` /
   `Finset.sum_mul_sq_le_sq_mul_sq`, the others bounded by `F ≤ √(∑ F²)`).
3. New factors `F'_t(λ') = √(∑_l F_t(l, λ')²)` for `t ∈ A`, `F'_t = F_t(i0, ·)` otherwise; they depend on
   `M t` shifted down (`Fin.succ` preimage), each bond `b'` of `Fin nb` keeps its coverage count, and
   `sumOn (F'²) = sumOn (F²)` (sum over `l` absorbed; for `t ∉ A` the `0`-th letter is the dummy `i0`).
   Apply the induction hypothesis.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cauchy-Schwarz for `≥ 2` nonnegative factors (one summation variable). -/
theorem sum_prod_le_prod_sqrt {α : Type*} [Fintype α] (A : Finset ℕ) (hA : 2 ≤ A.card) (f : ℕ → α → ℝ)
    (hf : ∀ t ∈ A, ∀ x, 0 ≤ f t x) :
    ∑ x, ∏ t ∈ A, f t x ≤ ∏ t ∈ A, Real.sqrt (∑ x, f t x ^ 2) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
  have hbA : b ∈ A.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  -- each factor is bounded by its own `l²` norm
  have hle : ∀ t ∈ A, ∀ x, f t x ≤ Real.sqrt (∑ y, f t y ^ 2) := by
    intro t ht x
    have h1 : f t x ^ 2 ≤ ∑ y, f t y ^ 2 :=
      Finset.single_le_sum (f := fun y => f t y ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    have h2 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (hf t ht x)] at h2
  -- the factors other than `a`, `b`
  have hKnn : 0 ≤ ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) :=
    Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _
  have hR : ∀ x, ∏ t ∈ (A.erase a).erase b, f t x ≤ ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) := by
    intro x
    exact Finset.prod_le_prod₀ (fun t ht => hf t (mem_of_mem_erase (mem_of_mem_erase ht)) x)
      (fun t ht => hle t (mem_of_mem_erase (mem_of_mem_erase ht)) x)
  -- Cauchy-Schwarz for the two factors `a`, `b`
  have hCS : ∑ x, f a x * f b x ≤ Real.sqrt (∑ x, f a x ^ 2) * Real.sqrt (∑ x, f b x ^ 2) := by
    have h := Real.abs_le_sqrt (x := ∑ x, f a x * f b x) (y := (∑ x, f a x ^ 2) * ∑ x, f b x ^ 2)
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    rw [Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _)] at h
    exact le_trans (le_abs_self _) h
  have hsplit : ∀ x, ∏ t ∈ A, f t x = (f a x * f b x) * ∏ t ∈ (A.erase a).erase b, f t x := by
    intro x
    rw [← Finset.mul_prod_erase A (fun t => f t x) ha,
      ← Finset.mul_prod_erase (A.erase a) (fun t => f t x) hbA]
    ring
  have hsplit' : ∏ t ∈ A, Real.sqrt (∑ y, f t y ^ 2)
      = (Real.sqrt (∑ x, f a x ^ 2) * Real.sqrt (∑ x, f b x ^ 2))
        * ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) := by
    rw [← Finset.mul_prod_erase A (fun t => Real.sqrt (∑ y, f t y ^ 2)) ha,
      ← Finset.mul_prod_erase (A.erase a) (fun t => Real.sqrt (∑ y, f t y ^ 2)) hbA]
    ring
  calc ∑ x, ∏ t ∈ A, f t x
      = ∑ x, (f a x * f b x) * ∏ t ∈ (A.erase a).erase b, f t x :=
        Finset.sum_congr rfl fun x _ => hsplit x
    _ ≤ ∑ x, (f a x * f b x) * ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hR x) (mul_nonneg (hf a ha x) (hf b (mem_of_mem_erase hbA) x))
    _ = (∑ x, f a x * f b x) * ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ (Real.sqrt (∑ x, f a x ^ 2) * Real.sqrt (∑ x, f b x ^ 2))
        * ∏ t ∈ (A.erase a).erase b, Real.sqrt (∑ y, f t y ^ 2) :=
        mul_le_mul_of_nonneg_right hCS hKnn
    _ = ∏ t ∈ A, Real.sqrt (∑ x, f t x ^ 2) := hsplit'.symm

/-! ### Helpers for the induction -/

/-- Indicator form of `sumOn`: sum over all assignments, keeping those equal to `i0` off `M`. -/
private theorem sumOn_eq_sum_ite {nb : ℕ} (i0 : ι) (M : Finset (Fin nb)) (F : (Fin nb → ι) → ℝ) :
    sumOn i0 M F = ∑ asg : Fin nb → ι, if ∀ b, b ∉ M → asg b = i0 then F asg else 0 := by
  unfold sumOn
  rw [← Finset.sum_filter]
  congr 1
  ext asg
  simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h b hb
    have := h b
    rw [if_neg hb] at this
    exact Finset.mem_singleton.1 this
  · intro h b
    split_ifs with hbM
    · exact Finset.mem_univ _
    · exact Finset.mem_singleton.2 (h b hbM)

/-- Splitting a sum over functions `Fin (n+1) → ι` into the value at `0` and the tail. -/
private theorem sum_cons {n : ℕ} (g : (Fin (n + 1) → ι) → ℝ) :
    ∑ asg : Fin (n + 1) → ι, g asg = ∑ l : ι, ∑ y : Fin n → ι, g (Fin.cons l y : Fin (n + 1) → ι) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Two assignments `cons l asg` and `cons l' asg'` agree on `M` if the tails agree on the shifted bonds
and the head letters agree whenever bond `0` is in `M`. -/
private theorem cons_agree {n : ℕ} (M : Finset (Fin (n + 1))) (l l' : ι) (asg asg' : Fin n → ι)
    (hl : (0 : Fin (n + 1)) ∈ M → l = l') (h : ∀ b : Fin n, b.succ ∈ M → asg b = asg' b) :
    ∀ b ∈ M, (Fin.cons l asg : Fin (n + 1) → ι) b = (Fin.cons l' asg' : Fin (n + 1) → ι) b := by
  intro b hb
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · simpa using hl hb
  · simpa using h b' hb

/-- The bonds `b ≠ 0` of `M`, shifted down to `Fin n`. -/
private def dropBond {n : ℕ} (M : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter (fun b => b.succ ∈ M)

private theorem mem_dropBond {n : ℕ} (M : Finset (Fin (n + 1))) (b : Fin n) :
    b ∈ dropBond M ↔ b.succ ∈ M := by
  simp [dropBond]

/-- Contract bond `0` of the factor `F` (on `Fin (n+1)` bonds): sum its letter `l` in `ℓ²`, or put the dummy
letter `i0` there when `0 ∉ M`. Depends only on the bonds in `dropBond M`. -/
private noncomputable def foldF {n : ℕ} (i0 : ι) (M : Finset (Fin (n + 1))) (F : (Fin (n + 1) → ι) → ℝ) :
    (Fin n → ι) → ℝ :=
  fun y => if (0 : Fin (n + 1)) ∈ M then Real.sqrt (∑ l : ι, F (Fin.cons l y : Fin (n + 1) → ι) ^ 2)
    else F (Fin.cons i0 y : Fin (n + 1) → ι)

/-- `foldF` depends only on the shifted bonds. -/
private theorem foldF_bondDep {n : ℕ} (i0 : ι) (M : Finset (Fin (n + 1))) (F : (Fin (n + 1) → ι) → ℝ)
    (hdep : BondDep M F) : BondDep (dropBond M) (foldF i0 M F) := by
  intro asg asg' hag
  unfold foldF
  by_cases h0 : (0 : Fin (n + 1)) ∈ M
  · rw [if_pos h0, if_pos h0]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    exact congrArg (· ^ 2)
      (hdep _ _ (cons_agree M l l asg asg' (fun _ => rfl) (fun b hb => hag b ((mem_dropBond M b).2 hb))))
  · rw [if_neg h0, if_neg h0]
    exact hdep _ _ (cons_agree M i0 i0 asg asg' (fun h => absurd h h0)
      (fun b hb => hag b ((mem_dropBond M b).2 hb)))

/-- `foldF` is nonnegative when `F` is. -/
private theorem foldF_nonneg {n : ℕ} (i0 : ι) (M : Finset (Fin (n + 1))) (F : (Fin (n + 1) → ι) → ℝ)
    (hF : ∀ x, 0 ≤ F x) (y : Fin n → ι) : 0 ≤ foldF i0 M F y := by
  unfold foldF
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact hF _

/-- The `ℓ²` bond sum of the folded factor is the bond sum of `F` on `M`. -/
private theorem sumOn_foldF {n : ℕ} (i0 : ι) (M : Finset (Fin (n + 1))) (F : (Fin (n + 1) → ι) → ℝ) :
    sumOn i0 (dropBond M) (fun y => foldF i0 M F y ^ 2) = sumOn i0 M (fun x => F x ^ 2) := by
  rw [sumOn_eq_sum_ite, sumOn_eq_sum_ite, sum_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : (0 : Fin (n + 1)) ∈ M
  · -- bond `0` is summed: the head letter is free
    have hc : ∀ l : ι, (∀ b, b ∉ M → (Fin.cons l y : Fin (n + 1) → ι) b = i0)
        ↔ (∀ b, b ∉ dropBond M → y b = i0) := by
      intro l
      constructor
      · intro h b hb
        have h' : b.succ ∉ M := by rwa [mem_dropBond] at hb
        simpa using h b.succ h'
      · intro h b hb
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact absurd h0 hb
        · simpa using h b' (by rwa [mem_dropBond])
    have hsum : ∀ l : ι, (if ∀ b, b ∉ M → (Fin.cons l y : Fin (n + 1) → ι) b = i0
        then F (Fin.cons l y : Fin (n + 1) → ι) ^ 2 else 0)
        = if ∀ b, b ∉ dropBond M → y b = i0 then F (Fin.cons l y : Fin (n + 1) → ι) ^ 2 else 0 :=
      fun l => if_congr (hc l) rfl rfl
    rw [Finset.sum_congr rfl fun l _ => hsum l]
    split_ifs with hP
    · simp only [foldF, if_pos h0]
      exact Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg _)
    · simp
  · -- bond `0` is not in `M`: the head letter is the dummy `i0`
    have hc : ∀ l : ι, (∀ b, b ∉ M → (Fin.cons l y : Fin (n + 1) → ι) b = i0)
        ↔ (l = i0 ∧ ∀ b, b ∉ dropBond M → y b = i0) := by
      intro l
      constructor
      · intro h
        refine ⟨?_, fun b hb => ?_⟩
        · simpa using h 0 h0
        · have h' : b.succ ∉ M := by rwa [mem_dropBond] at hb
          simpa using h b.succ h'
      · rintro ⟨rfl, h⟩ b hb
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · simp
        · simpa using h b' (by rwa [mem_dropBond])
    have hsum : ∀ l : ι, (if ∀ b, b ∉ M → (Fin.cons l y : Fin (n + 1) → ι) b = i0
        then F (Fin.cons l y : Fin (n + 1) → ι) ^ 2 else 0)
        = if l = i0 ∧ (∀ b, b ∉ dropBond M → y b = i0) then F (Fin.cons l y : Fin (n + 1) → ι) ^ 2 else 0 :=
      fun l => if_congr (hc l) rfl rfl
    have hsum2 : ∀ g : ι → ℝ, ∑ l : ι, (if l = i0 ∧ (∀ b, b ∉ dropBond M → y b = i0) then g l else 0)
        = if (∀ b, b ∉ dropBond M → y b = i0) then g i0 else 0 := by
      intro g
      by_cases hP : (∀ b, b ∉ dropBond M → y b = i0)
      · rw [if_pos hP, Finset.sum_eq_single i0 (fun l _ hl => if_neg (fun h => hl h.1))
          (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, hP⟩]
      · rw [if_neg hP]
        exact Finset.sum_eq_zero fun l _ => if_neg (fun h => hP h.2)
    rw [Finset.sum_congr rfl fun l _ => hsum l, hsum2 (fun l => F (Fin.cons l y : Fin (n + 1) → ι) ^ 2)]
    simp only [foldF, if_neg h0]

/-- Finner's inequality with exponent 2 on a fixed number `nb` of bonds (induction on `nb`). -/
private theorem finner_aux : ∀ (nb : ℕ) (i0 : ι) (τs : Finset ℕ) (M : ℕ → Finset (Fin nb))
    (F : ℕ → (Fin nb → ι) → ℝ), (∀ t ∈ τs, ∀ x, 0 ≤ F t x) → (∀ t ∈ τs, BondDep (M t) (F t)) →
    (∀ b : Fin nb, 2 ≤ (τs.filter (fun t => b ∈ M t)).card) →
    ∑ x : Fin nb → ι, ∏ t ∈ τs, F t x ≤ ∏ t ∈ τs, Real.sqrt (sumOn i0 (M t) (fun x => F t x ^ 2))
  | 0, i0, τs, M, F, hF0, _, _ => by
    rw [Fintype.sum_unique]
    refine le_of_eq (Finset.prod_congr rfl fun t ht => ?_)
    rw [sumOn_eq_sum_ite, Fintype.sum_unique]
    simp [Real.sqrt_sq (hF0 t ht default)]
  | nb + 1, i0, τs, M, F, hF0, hdep, hcov => by
    -- one step: the bond `0` summed, the remaining factors folded into `Fin nb`
    have step : ∀ y : Fin nb → ι, ∑ l : ι, ∏ t ∈ τs, F t (Fin.cons l y : Fin (nb + 1) → ι)
        ≤ ∏ t ∈ τs, foldF i0 (M t) (F t) y := by
      intro y
      have hA := hcov 0
      have hL : ∀ l : ι, ∏ t ∈ τs, F t (Fin.cons l y : Fin (nb + 1) → ι)
          = (∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t), F t (Fin.cons l y : Fin (nb + 1) → ι))
            * ∏ t ∈ τs.filter (fun t => ¬ (0 : Fin (nb + 1)) ∈ M t),
                F t (Fin.cons i0 y : Fin (nb + 1) → ι) := by
        intro l
        rw [← Finset.prod_filter_mul_prod_filter_not τs (fun t => (0 : Fin (nb + 1)) ∈ M t)]
        congr 1
        refine Finset.prod_congr rfl fun t ht => ?_
        have hn := (Finset.mem_filter.1 ht).2
        exact hdep t (Finset.mem_filter.1 ht).1 _ _
          (cons_agree (M t) l i0 y y (fun h => absurd h hn) (fun b _ => rfl))
      have hCS : ∑ l : ι, ∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
            F t (Fin.cons l y : Fin (nb + 1) → ι)
          ≤ ∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
            Real.sqrt (∑ l : ι, F t (Fin.cons l y : Fin (nb + 1) → ι) ^ 2) :=
        sum_prod_le_prod_sqrt _ hA (fun t l => F t (Fin.cons l y : Fin (nb + 1) → ι))
          (fun t ht l => hF0 t (Finset.mem_filter.1 ht).1 _)
      have hR : ∏ t ∈ τs, foldF i0 (M t) (F t) y
          = (∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
              Real.sqrt (∑ l : ι, F t (Fin.cons l y : Fin (nb + 1) → ι) ^ 2))
            * ∏ t ∈ τs.filter (fun t => ¬ (0 : Fin (nb + 1)) ∈ M t),
                F t (Fin.cons i0 y : Fin (nb + 1) → ι) := by
        rw [← Finset.prod_filter_mul_prod_filter_not τs (fun t => (0 : Fin (nb + 1)) ∈ M t)]
        congr 1
        · refine Finset.prod_congr rfl fun t ht => ?_
          simp only [foldF, if_pos (Finset.mem_filter.1 ht).2]
        · refine Finset.prod_congr rfl fun t ht => ?_
          simp only [foldF, if_neg (Finset.mem_filter.1 ht).2]
      calc ∑ l : ι, ∏ t ∈ τs, F t (Fin.cons l y : Fin (nb + 1) → ι)
          = ∑ l : ι, (∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
              F t (Fin.cons l y : Fin (nb + 1) → ι))
            * ∏ t ∈ τs.filter (fun t => ¬ (0 : Fin (nb + 1)) ∈ M t),
                F t (Fin.cons i0 y : Fin (nb + 1) → ι) :=
              Finset.sum_congr rfl fun l _ => hL l
        _ = (∑ l : ι, ∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
              F t (Fin.cons l y : Fin (nb + 1) → ι))
            * ∏ t ∈ τs.filter (fun t => ¬ (0 : Fin (nb + 1)) ∈ M t),
                F t (Fin.cons i0 y : Fin (nb + 1) → ι) := by
              rw [Finset.sum_mul]
        _ ≤ (∏ t ∈ τs.filter (fun t => (0 : Fin (nb + 1)) ∈ M t),
              Real.sqrt (∑ l : ι, F t (Fin.cons l y : Fin (nb + 1) → ι) ^ 2))
            * ∏ t ∈ τs.filter (fun t => ¬ (0 : Fin (nb + 1)) ∈ M t),
                F t (Fin.cons i0 y : Fin (nb + 1) → ι) := by
              refine mul_le_mul_of_nonneg_right hCS ?_
              exact Finset.prod_nonneg fun t ht => hF0 t (Finset.mem_filter.1 ht).1 _
        _ = ∏ t ∈ τs, foldF i0 (M t) (F t) y := hR.symm
    have hLHS : ∑ x : Fin (nb + 1) → ι, ∏ t ∈ τs, F t x
        = ∑ y : Fin nb → ι, ∑ l : ι, ∏ t ∈ τs, F t (Fin.cons l y : Fin (nb + 1) → ι) := by
      rw [sum_cons, Finset.sum_comm]
    have hstep : ∑ x : Fin (nb + 1) → ι, ∏ t ∈ τs, F t x
        ≤ ∑ y : Fin nb → ι, ∏ t ∈ τs, foldF i0 (M t) (F t) y := by
      rw [hLHS]
      exact Finset.sum_le_sum fun y _ => step y
    have hIH := finner_aux nb i0 τs (fun t => dropBond (M t)) (fun t => foldF i0 (M t) (F t))
      (fun t ht y => foldF_nonneg i0 (M t) (F t) (fun x => hF0 t ht x) y)
      (fun t ht => foldF_bondDep i0 (M t) (F t) (hdep t ht))
      (fun b => by simpa only [mem_dropBond] using hcov b.succ)
    refine hstep.trans (hIH.trans (le_of_eq (Finset.prod_congr rfl fun t _ => ?_)))
    exact congrArg Real.sqrt (sumOn_foldF i0 (M t) (F t))

/-- Discrete Finner inequality with exponent 2 (`F_t` nonnegative, bonds covered at least twice). -/
theorem finner_two {nb : ℕ} (i0 : ι) (τs : Finset ℕ) (M : ℕ → Finset (Fin nb)) (F : ℕ → (Fin nb → ι) → ℝ)
    (hF0 : ∀ t ∈ τs, ∀ x, 0 ≤ F t x) (hdep : ∀ t ∈ τs, BondDep (M t) (F t))
    (hcov : ∀ b : Fin nb, 2 ≤ (τs.filter (fun t => b ∈ M t)).card) :
    ∑ x : Fin nb → ι, ∏ t ∈ τs, F t x ≤ ∏ t ∈ τs, Real.sqrt (sumOn i0 (M t) (fun x => F t x ^ 2)) := by
  exact finner_aux nb i0 τs M F hF0 hdep hcov

end GwExponent.Algebra
