-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.SpXReduce
import GwExponent.Algebra.SpXWOne
import GwExponent.Algebra.SpXKappa
import GwExponent.Algebra.Walsh

/-!
# For multilinear output, (N_X) follows from MLS's (N) (package `SpXNReduce`)

Source: SPINE2.md Thm 2.5, "Consistency": if `p` is multilinear, the only active patterns are the all-singleton ones
with `D = j`; then `w ≡ 1`, `C = id`, and (N_X) reads `∑_c ‖T_c‖ ≤ N'' √(j!) σ`, implied by (N) because
`‖P_j‖ = √(j!) ‖f_j‖ ≤ √(j!) σ`. Statement: Spine's (N) at degree `j` with constant `N ≥ 0` implies
`nXSum i0 C Dmax j ≤ N σ / √(j!)` (for `1 ≤ j ≤ Dmax`).

Proof plan.
1. Active patterns under H1: `patLam_eq_zero_of_ML` kills every pattern with a block of size `≥ 2`; the all-singleton
   pattern on `Fin D` has degree `D`, so only `D = j`, `P = Psing j` remains (as in `patSum_of_ML`), and it is active
   iff `polTensor C j ≠ 0` (its `patLam` is `tEval (polTensor C j)`, a nonzero polynomial function iff the
   coefficients are nonzero: `polTensor_eq`, `walsh` coefficients, `MvPolynomial.funext`-type argument; if inactive
   the sum is `0 ≤` RHS).
2. `wtStd (Psing j) = fun _ => 1` (each block `{a}` with `e = 1`: the filter `· < a` of `{a}` is empty);
   `IsTrace` fails (`e = 1 ≠ 0`), so `contrPC = id` (`List.filter_eq_nil`); `patKap (Psing j) = 1` (`kapC_values`).
   `chainsW_one`, `chainTermW_one` turn the chain sum into Spine's `∑_{c ∈ chains j (dSp j)} tNorm (chainTerm C c)`.
3. (N): `≤ N tNorm (polTensor C j) = N √(j! · degNormSq) ≤ N √(j!) σ` (`tNormSq_polTensor`, `degNormSq_le_nullVar`,
   `Real.sqrt_le_sqrt`, `Real.sqrt_mul`); divide by `j!`: `√(j!)/j! = 1/√(j!)`.
-/

open Finset

namespace GwExponent.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Helpers

variable {D : ℕ}

/-- `admE 1 = {1}`: a singleton block carries exponent `1`. -/
private theorem sn_admE_one {e : ℕ} (he : e ∈ admE 1) : e = 1 := by
  simp [admE] at he
  omega

/-- Unfolding one step of `patsN` (fuel `n + 1`): the empty pattern, or a first block `B ∋ min s`. -/
private theorem sn_patsN_succ {n : ℕ} {s : Finset (Fin D)} {P : List (Finset (Fin D) × ℕ)}
    (h : P ∈ patsN (n + 1) s) :
    (s = ∅ ∧ P = []) ∨ ∃ hs : s.Nonempty, ∃ (B : Finset (Fin D)) (e : ℕ) (Q : List (Finset (Fin D) × ℕ)),
      P = (B, e) :: Q ∧ s.min' hs ∈ B ∧ B ⊆ s ∧ e ∈ admE B.card ∧ Q ∈ patsN n (s \ B) := by
  rw [patsN] at h
  by_cases hs : s.Nonempty
  · rw [dif_pos hs] at h
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image] at h
    obtain ⟨B, ⟨hBs, hmin⟩, e, he, Q, hQ, rfl⟩ := h
    exact Or.inr ⟨hs, B, e, Q, rfl, hmin, hBs, he, hQ⟩
  · rw [dif_neg hs] at h
    refine Or.inl ⟨Finset.not_nonempty_iff_eq_empty.1 hs, ?_⟩
    simpa using h

/-- The only pattern at fuel `0` is the empty one, on `s = ∅`. -/
private theorem sn_patsN_zero {s : Finset (Fin D)} {P : List (Finset (Fin D) × ℕ)} (h : P ∈ patsN 0 s) :
    s = ∅ ∧ P = [] := by
  rw [patsN] at h
  split_ifs at h with hs
  · exact ⟨hs, by simpa using h⟩
  · simp at h

/-- Every block of a pattern is nonempty (it contains the least element of its set). -/
private theorem sn_blocks_nonempty : ∀ (n : ℕ) (s : Finset (Fin D)) (P : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → ∀ Be ∈ P, Be.1.Nonempty
  | 0, s, P, h => by
    obtain ⟨-, rfl⟩ := sn_patsN_zero h
    simp
  | n + 1, s, P, h => by
    rcases sn_patsN_succ h with ⟨-, rfl⟩ | ⟨hs, B, e, Q, rfl, hmin, -, -, hQ⟩
    · simp
    · intro Be hBe
      rcases List.mem_cons.1 hBe with rfl | hBe
      · exact ⟨_, hmin⟩
      · exact sn_blocks_nonempty n _ Q hQ Be hBe

/-- A block of cardinality `1` containing `m` is `{m}`. -/
private theorem sn_card_one_block {B : Finset (Fin D)} {m : Fin D} (hm : m ∈ B) (hB : B.card = 1) :
    B = {m} := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hB
  rw [Finset.mem_singleton] at hm
  rw [hm]

/-- For a pattern on `s` with all blocks singletons: all exponents are `1`, its length is `|s|`,
and every point of `s` is covered by a block. -/
private theorem sn_facts : ∀ (n : ℕ) (s : Finset (Fin D)) (P : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → (∀ Be ∈ P, Be.1.card = 1) →
      (∀ Be ∈ P, Be.2 = 1) ∧ P.length = s.card ∧ ∀ a ∈ s, ∃ Be ∈ P, a ∈ Be.1
  | 0, s, P, h, _ => by
    obtain ⟨rfl, rfl⟩ := sn_patsN_zero h
    simp
  | n + 1, s, P, h, hall => by
    rcases sn_patsN_succ h with ⟨rfl, rfl⟩ | ⟨hs, B, e, Q, rfl, hmin, hBs, he, hQ⟩
    · simp
    · have hB1 : B.card = 1 := hall (B, e) (by simp)
      have he1 : e = 1 := by
        rw [hB1] at he
        exact sn_admE_one he
      obtain ⟨hQe, hQlen, hQcov⟩ := sn_facts n (s \ B) Q hQ
        (fun Be hBe => hall Be (by simp [hBe]))
      refine ⟨?_, ?_, ?_⟩
      · intro Be hBe
        rcases List.mem_cons.1 hBe with rfl | hBe
        · exact he1
        · exact hQe Be hBe
      · have hBle : B.card ≤ s.card := Finset.card_le_card hBs
        rw [List.length_cons, hQlen, Finset.card_sdiff_of_subset hBs]
        omega
      · intro a ha
        by_cases haB : a ∈ B
        · exact ⟨(B, e), by simp, haB⟩
        · obtain ⟨Be, hBe, hcov⟩ := hQcov a (Finset.mem_sdiff.2 ⟨ha, haB⟩)
          exact ⟨Be, List.mem_cons_of_mem _ hBe, hcov⟩

/-- Two patterns on the same set with all blocks singletons coincide. -/
private theorem sn_unique : ∀ (n : ℕ) (s : Finset (Fin D)) (P Q : List (Finset (Fin D) × ℕ)),
    P ∈ patsN n s → Q ∈ patsN n s → (∀ Be ∈ P, Be.1.card = 1) → (∀ Be ∈ Q, Be.1.card = 1) → P = Q
  | 0, s, P, Q, hP, hQ, _, _ => by
    obtain ⟨-, rfl⟩ := sn_patsN_zero hP
    obtain ⟨-, rfl⟩ := sn_patsN_zero hQ
    rfl
  | n + 1, s, P, Q, hP, hQ, hPc, hQc => by
    rcases sn_patsN_succ hP with ⟨rfl, rfl⟩ | ⟨hs, B, e, R, rfl, hmin, hBs, he, hR⟩
    · rcases sn_patsN_succ hQ with ⟨-, rfl⟩ | ⟨hs', B', e', R', rfl, hmin', hBs', he', hR'⟩
      · rfl
      · exact absurd hs' Finset.not_nonempty_empty
    · rcases sn_patsN_succ hQ with ⟨rfl, rfl⟩ | ⟨hs', B', e', R', rfl, hmin', hBs', he', hR'⟩
      · exact absurd hs Finset.not_nonempty_empty
      · have hB1 : B.card = 1 := hPc (B, e) (by simp)
        have hB1' : B'.card = 1 := hQc (B', e') (by simp)
        have hBB : B = B' :=
          (sn_card_one_block hmin hB1).trans (sn_card_one_block hmin' hB1').symm
        have he1 : e = 1 := by
          rw [hB1] at he
          exact sn_admE_one he
        have he1' : e' = 1 := by
          rw [hB1'] at he'
          exact sn_admE_one he'
        subst hBB
        subst he1
        subst he1'
        have hRR : R = R' :=
          sn_unique n (s \ B) R R' hR hR' (fun Be hBe => hPc Be (by simp [hBe]))
            (fun Be hBe => hQc Be (by simp [hBe]))
        rw [hRR]

/-- An active pattern has only singleton blocks: `patLam_eq_zero_of_ML` kills blocks of size `≥ 2`,
and blocks are nonempty. -/
private theorem sn_active_card_one {C : Circuit ι} (hC : IsML (toPoly C)) {n : ℕ} {s : Finset (Fin D)}
    {P : List (Finset (Fin D) × ℕ)} (hP : P ∈ patsN n s) (hact : IsActive C P) :
    ∀ Be ∈ P, Be.1.card = 1 := by
  intro Be hBe
  obtain ⟨μ, hμ⟩ := hact
  have hpos := Finset.card_pos.2 (sn_blocks_nonempty n s P hP Be hBe)
  by_contra hne1
  exact hμ (patLam_eq_zero_of_ML hC P ⟨Be, hBe, by omega⟩ μ)

/-- The degree of a pattern with all exponents `1` is its length. -/
private theorem sn_patDeg_of_one : ∀ P : List (Finset (Fin D) × ℕ), (∀ Be ∈ P, Be.2 = 1) →
    patDeg P = P.length
  | [], _ => rfl
  | Be :: P, h => by
    have h1 : Be.2 = 1 := h Be (by simp)
    have h2 := sn_patDeg_of_one P (fun Be' hBe' => h Be' (by simp [hBe']))
    simp only [patDeg, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    omega

/-- Weight of a pattern with singleton blocks of exponent `1` covering everything: `wtStd P = 1`. -/
private theorem sn_wtStd_one {P : List (Finset (Fin D) × ℕ)} (hcard : ∀ Be ∈ P, Be.1.card = 1)
    (he : ∀ Be ∈ P, Be.2 = 1) (hcov : ∀ a, ∃ Be ∈ P, a ∈ Be.1) : wtStd P = fun _ => 1 := by
  funext a
  obtain ⟨Be, hBe, ha⟩ := hcov a
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hcard Be hBe)
  have hax : a = x := by
    rw [hx, Finset.mem_singleton] at ha
    exact ha
  have hc : ∃ Be ∈ P, a ∈ Be.1 ∧ (Be.1.filter (fun a' => a' < a)).card < Be.2 := by
    refine ⟨Be, hBe, ha, ?_⟩
    rw [he Be hBe, hx, hax]
    simp
  show wtStd P a = 1
  unfold wtStd
  rw [if_pos hc]

/-- A pattern whose blocks are all `e = 1` has no internal traces: `contrPC` is the identity. -/
private theorem sn_contrPC_id (i0 : ι) {P : List (Finset (Fin D) × ℕ)} (he : ∀ Be ∈ P, Be.2 = 1)
    (c : List (Finset (Fin D))) (T : (Fin D → ι) → ℝ) : contrPC i0 P c T = T := by
  classical
  have hnil : P.filter (fun Be => decide (IsTrace c Be)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro Be hBe htr
    have h0 : Be.2 = 0 := (of_decide_eq_true htr).1
    rw [he Be hBe] at h0
    exact one_ne_zero h0
  unfold contrPC
  rw [hnil]
  rfl

/-- The weight of a pattern with all blocks singletons of exponent `1` is `1`. -/
private theorem sn_patKap_one {P : List (Finset (Fin D) × ℕ)} (hcard : ∀ Be ∈ P, Be.1.card = 1)
    (he : ∀ Be ∈ P, Be.2 = 1) : patKap P = 1 := by
  unfold patKap
  apply List.prod_eq_one
  intro x hx
  obtain ⟨Be, hBe, rfl⟩ := List.mem_map.1 hx
  rw [hcard Be hBe, he Be hBe]
  exact kapC_values.1

end Helpers

theorem nX_of_N {C : Circuit ι} (hC : IsML (toPoly C)) (i0 : ι) {Dmax j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Dmax)
    {N : ℝ} (hN0 : 0 ≤ N)
    (hN : polTensor C j ≠ 0 →
      ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) ≤ N * tNorm (polTensor C j)) :
    nXSum i0 C Dmax j ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ) := by
  classical
  have hF : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hsF : 0 < Real.sqrt (j.factorial : ℝ) := Real.sqrt_pos.2 hF
  have hss : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
    Real.mul_self_sqrt hF.le
  have hRHS : 0 ≤ N * Real.sqrt (nullVar (cubeFn C)) / Real.sqrt (j.factorial : ℝ) := by positivity
  unfold nXSum
  rw [Finset.sum_eq_single j]
  · -- the degree-`j` term: only the all-singleton pattern survives
    by_cases hne : ((patsFrom (univ : Finset (Fin j))).filter
        (fun P => patDeg P = j ∧ IsActive C P)).Nonempty
    · obtain ⟨P0, hP0⟩ := hne
      have huniq : ∀ P ∈ (patsFrom (univ : Finset (Fin j))).filter (fun P => patDeg P = j ∧ IsActive C P),
          ∀ Q ∈ (patsFrom (univ : Finset (Fin j))).filter (fun P => patDeg P = j ∧ IsActive C P),
          P = Q := by
        intro P hP Q hQ
        obtain ⟨hPm, -, hPa⟩ := Finset.mem_filter.1 hP
        obtain ⟨hQm, -, hQa⟩ := Finset.mem_filter.1 hQ
        unfold patsFrom at hPm hQm
        exact sn_unique _ _ P Q hPm hQm (sn_active_card_one hC hPm hPa) (sn_active_card_one hC hQm hQa)
      have hsum : ∀ P ∈ (patsFrom (univ : Finset (Fin j))).filter (fun P => patDeg P = j ∧ IsActive C P),
          |patKap P| * ∑ c ∈ chainsW (wtStd P) (dSp j), tNorm (contrPC i0 P c (chainTermW (wtStd P) C c))
            = ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch) := by
        intro P hP
        obtain ⟨hmem, -, hact⟩ := Finset.mem_filter.1 hP
        unfold patsFrom at hmem
        have hall := sn_active_card_one hC hmem hact
        obtain ⟨he, -, hcov⟩ := sn_facts _ _ P hmem hall
        have hw := sn_wtStd_one hall he (fun a => hcov a (Finset.mem_univ a))
        have hk := sn_patKap_one hall he
        simp only [hw, chainsW_one, sn_contrPC_id i0 he, chainTermW_one, hk, abs_one, one_mul]
      have hcard1 : ((patsFrom (univ : Finset (Fin j))).filter
          (fun P => patDeg P = j ∧ IsActive C P)).card = 1 :=
        Finset.card_eq_one.2 ⟨P0, Finset.eq_singleton_iff_unique_mem.2 ⟨hP0, fun Q hQ => huniq Q hQ P0 hP0⟩⟩
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, hcard1, one_smul]
      -- the active pattern forces `polTensor C j ≠ 0`
      obtain ⟨μ, hμ⟩ := (Finset.mem_filter.1 hP0).2.2
      have hpol : polTensor C j ≠ 0 := by
        intro h0
        apply hμ
        rw [h0]
        simp [patLam]
      have hV := hN hpol
      have hdeg : degNormSq (cubeFn C) j ≤ nullVar (cubeFn C) := degNormSq_le_nullVar _ hj1
      have htn : tNorm (polTensor C j) ≤ Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := by
        unfold tNorm
        rw [tNormSq_polTensor hC j]
        calc Real.sqrt ((j.factorial : ℝ) * degNormSq (cubeFn C) j)
            ≤ Real.sqrt ((j.factorial : ℝ) * nullVar (cubeFn C)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdeg hF.le)
          _ = Real.sqrt (j.factorial : ℝ) * Real.sqrt (nullVar (cubeFn C)) := Real.sqrt_mul hF.le _
      have hV' := hV.trans (mul_le_mul_of_nonneg_left htn hN0)
      generalize Real.sqrt (j.factorial : ℝ) = s at hsF hss hV' ⊢
      generalize (nullVar (cubeFn C)) = x at hV' ⊢
      have hs0 : s ≠ 0 := hsF.ne'
      rw [← hss]
      calc 1 / (s * s) * ∑ ch ∈ chains j (dSp j), tNorm (chainTerm C ch)
          ≤ 1 / (s * s) * (N * (s * Real.sqrt x)) := mul_le_mul_of_nonneg_left hV' (by positivity)
        _ = N * Real.sqrt x / s := by field_simp
    · -- no active all-singleton pattern: the term vanishes
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, mul_zero]
      exact hRHS
  · -- other formal degrees `D ≠ j`: every pattern of degree `j` has `D` singleton blocks, so `D = j`
    intro D _ hD
    have hempty : (patsFrom (univ : Finset (Fin D))).filter (fun P => patDeg P = j ∧ IsActive C P) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro P hP
      obtain ⟨hmem, hdeg, hact⟩ := Finset.mem_filter.1 hP
      unfold patsFrom at hmem
      have hall := sn_active_card_one hC hmem hact
      obtain ⟨he, hlen, -⟩ := sn_facts _ _ P hmem hall
      rw [Finset.card_univ, Fintype.card_fin] at hlen
      rw [sn_patDeg_of_one P he, hlen] at hdeg
      exact hD hdeg
    rw [hempty, Finset.sum_empty, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega : j < Dmax + 1)) h

end GwExponent.Algebra
