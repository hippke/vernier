-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXExpand
import GwExponent.Algebra.SpinePolEval

/-!
# Multilinear output: only all-singleton patterns are active (package `SpXReduce`)

Source: SPINE2.md sect. 2.1 (after Lemma 2.2: "If p is multilinear, the only active patterns are the all-singleton
ones with D = j") and "Consistency" after Thm 2.5. Under H1 the pattern sum collapses to MLS Lemma 2.1 (b):
`patSum C Dtop j μ = (1/j!) ⟨P_j, μ^{⊗j}⟩` for `j ≤ Dtop`, i.e. Spine's `tEval_polTensor`.

Proof plan.
1. `patLam_eq_zero_of_ML`: `polTensor_eq` (SpinePolEval) gives `P_D w = 0` unless `w` is injective; a block `B` with
   `2 ≤ |B|` and `blkF μ w B e ≠ 0` forces `w` constant on `B`, so `w` is not injective (`Finset.one_lt_card`).
   Every summand of `patLam` is `0` (`List.prod_eq_zero` for the factor of that block, or `P_D w = 0`).
2. `patsFrom_singletons`: the only pattern on `univ : Finset (Fin D)` with all blocks singletons is
   `Psing D = (List.finRange D).map (fun a => ({a}, 1))`; it has degree `D`, weight `1` (`kapC_values`), and
   `patLam (Psing D) T μ = tEval T μ` (`blkF μ w {a} 1 = μ (w a)`; `List.prod_map` over `finRange`,
   `Fin.prod_univ_eq_prod_range`/`List.prod_ofFn`). Uniqueness by induction on the fuel in `patsN`: the first block
   contains `min s` and is a singleton, so it is `{min s}`.
3. `patSum_of_ML`: in `patSum` only `D = j` and `P = Psing j` survive; `Finset.sum_eq_single`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a multilinear circuit, a pattern with a block of size at least `2` has `Λ_P(P_D) ≡ 0`. -/
theorem patLam_eq_zero_of_ML {C : Circuit ι} (hC : IsML (toPoly C)) {D : ℕ} (P : List (Finset (Fin D) × ℕ))
    (hP : ∃ Be ∈ P, 2 ≤ Be.1.card) (μ : ι → ℝ) : patLam P (polTensor C D) μ = 0 := by
  obtain ⟨Be, hBe, hcard⟩ := hP
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  unfold patLam
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hinj : Function.Injective i
  · have hF : patF μ i P = 0 := by
      unfold patF
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨Be, hBe, ?_⟩
      unfold blkF
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      intro h
      exact hab (hinj (by rw [h a ha, h b hb]))
    rw [hF, mul_zero]
  · rw [polTensor_eq hC D i, if_neg hinj, zero_mul]

/-! ### Helpers: the all-singleton pattern -/

section Helpers

variable {D : ℕ}

/-- The all-singleton pattern on `s` with fuel `n`: blocks `{min s}` (`e = 1`), recursively on `s \ {min s}`. -/
noncomputable def sglPat : ℕ → Finset (Fin D) → List (Finset (Fin D) × ℕ)
  | 0, _ => []
  | n + 1, s => if h : s.Nonempty then ({s.min' h}, 1) :: sglPat n (s.erase (s.min' h)) else []

/-- Unfolding `sglPat` on a nonempty set. -/
private theorem sr_sglPat_succ (n : ℕ) (s : Finset (Fin D)) (h : s.Nonempty) :
    sglPat (n + 1) s = ({s.min' h}, 1) :: sglPat n (s.erase (s.min' h)) := by
  rw [sglPat, dif_pos h]

/-- Unfolding `sglPat` on the empty set. -/
private theorem sr_sglPat_succ_empty (n : ℕ) (s : Finset (Fin D)) (h : ¬ s.Nonempty) :
    sglPat (n + 1) s = [] := by
  rw [sglPat, dif_neg h]

/-- `κ_{1,1} = 1`. -/
private theorem sr_kapC_one_one : kapC 1 1 = 1 := by
  simp [kapC, kapP, kapVec, momP]

/-- `κ_{0,e} = 0`: a pattern with an empty block has weight zero. -/
private theorem sr_kapC_zero (e : ℕ) : kapC 0 e = 0 := by
  simp [kapC, kapP, kapVec]

/-- The weight of a cons is the product of the head and the tail. -/
private theorem sr_patKap_cons (Be : Finset (Fin D) × ℕ) (P : List (Finset (Fin D) × ℕ)) :
    patKap (Be :: P) = kapC Be.1.card Be.2 * patKap P := by
  simp [patKap]

/-- The degree of a cons is the head exponent plus the tail degree. -/
private theorem sr_patDeg_cons (Be : Finset (Fin D) × ℕ) (P : List (Finset (Fin D) × ℕ)) :
    patDeg (Be :: P) = Be.2 + patDeg P := by
  simp [patDeg]

/-- The block factor of a cons is the head block factor times the tail factor. -/
private theorem sr_patF_cons (μ : ι → ℝ) (i : Fin D → ι)
    (Be : Finset (Fin D) × ℕ) (P : List (Finset (Fin D) × ℕ)) :
    patF μ i (Be :: P) = blkF μ i Be.1 Be.2 * patF μ i P := by
  simp [patF]

/-- A singleton block with exponent `1` contributes `μ` at its letter. -/
private theorem sr_blkF_singleton (μ : ι → ℝ) (i : Fin D → ι)
    (a : Fin D) : blkF μ i {a} 1 = μ (i a) := by
  simp [blkF]

/-- Uniqueness: every pattern on `s` with all blocks singletons equals `sglPat n s` (same fuel `n`). -/
private theorem sr_patsN_sgl (n : ℕ) : ∀ (s : Finset (Fin D)) (P : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → (∀ Be ∈ P, Be.1.card = 1) → P = sglPat n s := by
  induction n with
  | zero =>
    intro s P hP _
    rw [patsN] at hP
    split_ifs at hP with hs
    · rw [Finset.mem_singleton] at hP
      subst hP
      rfl
    · simp at hP
  | succ n ih =>
    intro s P hP hall
    rw [patsN] at hP
    by_cases hne : s.Nonempty
    · rw [dif_pos hne] at hP
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at hP
      obtain ⟨B, ⟨hBs, hmin⟩, e, he, P', hP', rfl⟩ := hP
      have hB : B.card = 1 := hall (B, e) (by simp)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hB
      have hamin : s.min' hne = a := Finset.mem_singleton.1 hmin
      have he1 : e = 1 := by
        rw [Finset.card_singleton] at he
        simp [admE] at he
        omega
      subst he1
      rw [Finset.sdiff_singleton_eq_erase, ← hamin] at hP'
      have hP'eq := ih (s.erase (s.min' hne)) P' hP' (fun Be hBe => hall Be (by simp [hBe]))
      rw [sr_sglPat_succ n s hne, hP'eq, hamin]
    · rw [dif_neg hne] at hP
      simp only [Finset.mem_singleton] at hP
      subst hP
      exact (sr_sglPat_succ_empty n s hne).symm

/-- The all-singleton pattern on `s` lies in `patsN n s` once `|s| ≤ n`. -/
private theorem sr_sglPat_mem (n : ℕ) : ∀ (s : Finset (Fin D)), s.card ≤ n → sglPat n s ∈ patsN n s := by
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hs0
    simp [sglPat, patsN]
  | succ n ih =>
    intro s hs
    by_cases hne : s.Nonempty
    · rw [sr_sglPat_succ n s hne, patsN, dif_pos hne]
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      refine ⟨{s.min' hne}, ⟨Finset.singleton_subset_iff.2 (s.min'_mem hne), Finset.mem_singleton_self _⟩,
        1, ?_, sglPat n (s.erase (s.min' hne)), ?_, rfl⟩
      · simp [admE]
      · rw [Finset.sdiff_singleton_eq_erase]
        apply ih
        rw [Finset.card_erase_of_mem (s.min'_mem hne)]
        have := Finset.card_pos.2 hne
        omega
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hs0
      simp [sglPat, patsN]

/-- Degree of the all-singleton pattern: the number of its blocks, i.e. `|s|`. -/
private theorem sr_sglPat_deg (n : ℕ) : ∀ (s : Finset (Fin D)), s.card ≤ n → patDeg (sglPat n s) = s.card := by
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hs0
    simp [sglPat, patDeg]
  | succ n ih =>
    intro s hs
    by_cases hne : s.Nonempty
    · have hcard := Finset.card_pos.2 hne
      rw [sr_sglPat_succ n s hne, sr_patDeg_cons, ih _ (by rw [Finset.card_erase_of_mem (s.min'_mem hne)]; omega),
        Finset.card_erase_of_mem (s.min'_mem hne)]
      simp only
      omega
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hs0
      simp [sr_sglPat_succ_empty n _ hne, patDeg]

/-- Weight of the all-singleton pattern is `1`. -/
private theorem sr_sglPat_kap (n : ℕ) (s : Finset (Fin D)) : patKap (sglPat n s) = 1 := by
  induction n generalizing s with
  | zero => simp [sglPat, patKap]
  | succ n ih =>
    by_cases hne : s.Nonempty
    · rw [sr_sglPat_succ n s hne, sr_patKap_cons, ih]
      simp [sr_kapC_one_one]
    · rw [sr_sglPat_succ_empty n s hne]
      simp [patKap]

/-- Block product of the all-singleton pattern: `∏_{a ∈ s} μ (i a)`. -/
private theorem sr_sglPat_F (μ : ι → ℝ) (i : Fin D → ι)
    (n : ℕ) : ∀ (s : Finset (Fin D)), s.card ≤ n → patF μ i (sglPat n s) = ∏ a ∈ s, μ (i a) := by
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hs0
    simp [sglPat, patF]
  | succ n ih =>
    intro s hs
    by_cases hne : s.Nonempty
    · have hcard := Finset.card_pos.2 hne
      rw [sr_sglPat_succ n s hne, sr_patF_cons, ih _ (by rw [Finset.card_erase_of_mem (s.min'_mem hne)]; omega)]
      simp only
      rw [sr_blkF_singleton]
      exact Finset.mul_prod_erase s (fun a => μ (i a)) (s.min'_mem hne)
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      subst hs0
      simp [sr_sglPat_succ_empty n _ hne, patF]

/-- The all-singleton pattern on `univ : Finset (Fin D)` is a pattern of `patsFrom`. -/
private theorem sr_sglPat_mem_univ : sglPat D (univ : Finset (Fin D)) ∈ patsFrom (univ : Finset (Fin D)) := by
  unfold patsFrom
  rw [Finset.card_univ, Fintype.card_fin]
  exact sr_sglPat_mem D univ (by simp)

/-- Uniqueness for `patsFrom univ`. -/
private theorem sr_patsFrom_sgl (P : List (Finset (Fin D) × ℕ)) (hP : P ∈ patsFrom (univ : Finset (Fin D)))
    (hall : ∀ Be ∈ P, Be.1.card = 1) : P = sglPat D (univ : Finset (Fin D)) := by
  unfold patsFrom at hP
  have h := sr_patsN_sgl (univ : Finset (Fin D)).card univ P hP hall
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Degree of the all-singleton pattern on `univ` is `D`. -/
private theorem sr_sglPat_deg_univ : patDeg (sglPat D (univ : Finset (Fin D))) = D := by
  rw [sr_sglPat_deg D univ (by simp)]
  simp

/-- `Λ_{Psing}(T) = tEval T` (the all-singleton pattern is the plain contraction). -/
private theorem sr_patLam_sgl (T : (Fin D → ι) → ℝ) (μ : ι → ℝ) :
    patLam (sglPat D (univ : Finset (Fin D))) T μ = tEval T μ := by
  unfold patLam tEval
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sr_sglPat_F μ i D univ (by simp)]

/-- A pattern with a block of size `≠ 1` has zero contribution: an empty block gives weight `0`, a block of size
`≥ 2` gives `Λ = 0` (`patLam_eq_zero_of_ML`). -/
private theorem sr_patKap_patLam_eq_zero {C : Circuit ι} (hC : IsML (toPoly C)) (P : List (Finset (Fin D) × ℕ))
    (hP : ∃ Be ∈ P, Be.1.card ≠ 1) (μ : ι → ℝ) : patKap P * patLam P (polTensor C D) μ = 0 := by
  by_cases h0 : ∃ Be ∈ P, Be.1.card = 0
  · obtain ⟨Be, hBe, hc⟩ := h0
    have hk : patKap P = 0 := by
      unfold patKap
      apply List.prod_eq_zero
      rw [List.mem_map]
      exact ⟨Be, hBe, by simp [hc, sr_kapC_zero]⟩
    rw [hk, zero_mul]
  · push_neg at h0
    obtain ⟨Be, hBe, hc1⟩ := hP
    have h2 : ∃ Be ∈ P, 2 ≤ Be.1.card := ⟨Be, hBe, by have := h0 Be hBe; omega⟩
    rw [patLam_eq_zero_of_ML hC P h2 μ, mul_zero]

/-- The inner sum over the degree-`j` patterns of `patsFrom univ`: only `D = j` contributes, with value
`tEval (polTensor C D) μ`. -/
private theorem sr_inner_eq {C : Circuit ι} (hC : IsML (toPoly C)) (j : ℕ) (μ : ι → ℝ) :
    ∑ P ∈ (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j),
      patKap P * patLam P (polTensor C D) μ = if D = j then tEval (polTensor C D) μ else 0 := by
  by_cases hDj : D = j
  · rw [if_pos hDj]
    rw [Finset.sum_eq_single (sglPat D (univ : Finset (Fin D)))]
    · rw [sr_sglPat_kap, one_mul, sr_patLam_sgl]
    · intro P hP hne
      rw [Finset.mem_filter] at hP
      by_cases hall : ∀ Be ∈ P, Be.1.card = 1
      · exact absurd (sr_patsFrom_sgl P hP.1 hall) hne
      · push_neg at hall
        obtain ⟨Be, hBe, hc⟩ := hall
        exact sr_patKap_patLam_eq_zero hC P ⟨Be, hBe, hc⟩ μ
    · intro hn
      exact absurd (Finset.mem_filter.2 ⟨sr_sglPat_mem_univ, sr_sglPat_deg_univ.trans hDj⟩) hn
  · rw [if_neg hDj]
    apply Finset.sum_eq_zero
    intro P hP
    rw [Finset.mem_filter] at hP
    by_cases hall : ∀ Be ∈ P, Be.1.card = 1
    · have hPeq := sr_patsFrom_sgl P hP.1 hall
      subst hPeq
      have hd := hP.2
      rw [sr_sglPat_deg_univ] at hd
      exact absurd hd hDj
    · push_neg at hall
      obtain ⟨Be, hBe, hc⟩ := hall
      exact sr_patKap_patLam_eq_zero hC P ⟨Be, hBe, hc⟩ μ

end Helpers

theorem patSum_of_ML {C : Circuit ι} (hC : IsML (toPoly C)) {Dtop j : ℕ} (hj : j ≤ Dtop) (μ : ι → ℝ) :
    patSum C Dtop j μ = (1 / (j.factorial : ℝ)) * tEval (polTensor C j) μ := by
  unfold patSum
  rw [Finset.sum_eq_single j]
  · rw [sr_inner_eq hC j μ, if_pos rfl]
  · intro D _ hne
    rw [sr_inner_eq hC j μ, if_neg hne, mul_zero]
  · intro hj'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) hj'

end GwExponent.Algebra
