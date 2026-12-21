-- SPDX-License-Identifier: GPL-3.0-or-later
/-
Q9: a monotone upper bound of the noncentral chi-square tail and the right Riemann sum.

* `UBnd J t λ = 1 - Σ_{j<J} p_j(λ/2) (1 - chiSf (j+1) t)`; `Qtail_le_UBnd`: `Qtail t λ ≤ UBnd J t λ`
 (the omitted Poisson mass is bounded by its total, each chi-square tail by 1).
* `UBnd_monotoneOn`: `UBnd J t` is non-decreasing in `λ ≥ 0` (Abel summation against the Poisson CDF).
* `riemann_upper`: for a function bounded on `[0,1]` by a monotone `b ≥ 0`, its lower integral over
 `[0,1]` is at most the right Riemann sum `(1/M) Σ_{k<M} b((k+1)/M)`.
-/
import GwQ1.Certificate

noncomputable section

namespace GwQ9

open MeasureTheory Real Set Finset GwQ1
open scoped ENNReal

/-- Upper bound of the noncentral tail, truncated at `J` Poisson terms. -/
def UBnd (J : ℕ) (t lam : ℝ) : ℝ :=
  1 - ∑ j ∈ range J, poisW (lam / 2) j * (1 - chiSf (j + 1) t)

theorem Qtail_le_UBnd (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    Qtail t lam ≤ UBnd J t lam := by
  have hμ : 0 ≤ lam / 2 := by positivity
  have hs := summable_tail_terms ht hlam
  have hsplit := hs.sum_add_tsum_nat_add J
  have hsP := (summable_poisW (lam / 2)).sum_add_tsum_nat_add J
  rw [tsum_poisW] at hsP
  have htail : ∑' i, poisW (lam / 2) (i + J) * chiSf (i + J + 1) t ≤
      ∑' i, poisW (lam / 2) (i + J) := by
    refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff J).2 hs)
      ((summable_nat_add_iff J).2 (summable_poisW (lam / 2)))
    calc poisW (lam / 2) (i + J) * chiSf (i + J + 1) t ≤ poisW (lam / 2) (i + J) * 1 :=
          mul_le_mul_of_nonneg_left (chiSf_le_one _ ht) (poisW_nonneg hμ _)
      _ = poisW (lam / 2) (i + J) := mul_one _
  have hexp : ∑ j ∈ range J, poisW (lam / 2) j * (1 - chiSf (j + 1) t) =
      ∑ j ∈ range J, poisW (lam / 2) j - ∑ j ∈ range J, poisW (lam / 2) j * chiSf (j + 1) t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold UBnd Qtail
  rw [← hsplit, hexp]
  linarith

/-- Abel summation: `Σ_{j≤J} p_j a_j = Σ_{j≤J} F_j (a_j - a_{j+1}) + F_J a_{J+1}`,
`F_j = P(Poisson(λ/2) ≤ j) = chiSf j λ`. -/
lemma abel_poisW (a : ℕ → ℝ) (lam : ℝ) : ∀ J : ℕ,
    ∑ j ∈ range (J + 1), poisW (lam / 2) j * a j =
      ∑ j ∈ range (J + 1), chiSf j lam * (a j - a (j + 1)) + chiSf J lam * a (J + 1) := by
  intro J
  induction J with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, chiSf_eq_sum_poisW]
    ring
  | succ J ih =>
    have hF : chiSf (J + 1) lam = chiSf J lam + poisW (lam / 2) (J + 1) := by
      rw [chiSf_eq_sum_poisW, chiSf_eq_sum_poisW, Finset.sum_range_succ _ (J + 1)]
    rw [Finset.sum_range_succ (fun j => poisW (lam / 2) j * a j) (J + 1), ih,
      Finset.sum_range_succ (fun j => chiSf j lam * (a j - a (j + 1))) (J + 1), hF]
    ring

theorem UBnd_monotoneOn (J : ℕ) {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (UBnd J t) (Ici 0) := by
  intro x hx y hy hxy
  rcases J with _ | J
  · simp [UBnd]
  set a : ℕ → ℝ := fun j => 1 - chiSf (j + 1) t with ha
  have key : ∀ lam, UBnd (J + 1) t lam =
      1 - (∑ j ∈ range (J + 1), chiSf j lam * (a j - a (j + 1)) + chiSf J lam * a (J + 1)) := by
    intro lam
    unfold UBnd
    rw [← abel_poisW a lam J]
  rw [key, key]
  have hd : ∀ j, 0 ≤ a j - a (j + 1) := by
    intro j
    simp only [ha]
    have := chiSf_mono_index ht (show j + 1 ≤ j + 1 + 1 by omega)
    linarith
  have ha0 : 0 ≤ a (J + 1) := by
    simp only [ha]; linarith [chiSf_le_one (J + 1 + 1) ht]
  have hsum : ∑ j ∈ range (J + 1), chiSf j y * (a j - a (j + 1)) ≤
      ∑ j ∈ range (J + 1), chiSf j x * (a j - a (j + 1)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (chiSf_antitoneOn j hx hy hxy) (hd j)
  have hlast : chiSf J y * a (J + 1) ≤ chiSf J x * a (J + 1) :=
    mul_le_mul_of_nonneg_right (chiSf_antitoneOn J hx hy hxy) ha0
  linarith

theorem UBnd_nonneg (J : ℕ) {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ UBnd J t lam :=
  le_trans (tsum_nonneg fun j => mul_nonneg (poisW_nonneg (by positivity) j) (chiSf_nonneg _ ht))
    (Qtail_le_UBnd J ht hlam)

/-- Right Riemann sums of a monotone majorant bound a lower integral from above. -/
theorem riemann_upper (f : ℝ → ℝ≥0∞) (b : ℝ → ℝ) (hb : MonotoneOn b (Icc 0 1))
    (hb0 : ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ b c)
    (hf : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ ENNReal.ofReal (b c)) (M : ℕ) (hM : 0 < M) :
    ∫⁻ c in Icc (0 : ℝ) 1, f c ≤ ENNReal.ofReal ((∑ k ∈ Finset.range M, b ((k + 1 : ℕ) / M)) / M) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnode : ∀ k : ℕ, k < M → ((k + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hMpos]; exact_mod_cast hk
  have key : ∀ K : ℕ, K ≤ M →
      ∫⁻ c in Ico (0 : ℝ) (K / M), f c ≤
        ENNReal.ofReal ((∑ k ∈ Finset.range K, b ((k + 1 : ℕ) / M)) / M) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have hK' : K < M := hK
      have hKle : (K : ℝ) / M ≤ ((K + 1 : ℕ) : ℝ) / M := by
        apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith
      have h0 : (0 : ℝ) ≤ (K : ℝ) / M := by positivity
      have hunion : Ico (0 : ℝ) (((K + 1 : ℕ) : ℝ) / M) =
          Ico (0 : ℝ) (K / M) ∪ Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M) :=
        (Ico_union_Ico_eq_Ico h0 hKle).symm
      rw [hunion, lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
      have hbK := hb0 _ (hnode K hK')
      have hpiece : ∫⁻ c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), f c ≤
          ENNReal.ofReal (b (((K + 1 : ℕ) : ℝ) / M) / M) := by
        have hconst : ∫⁻ c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), f c ≤
            ∫⁻ _c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M),
              ENNReal.ofReal (b (((K + 1 : ℕ) : ℝ) / M)) := by
          refine setLIntegral_mono' measurableSet_Ico fun c hc => ?_
          have hc1 : c ∈ Icc (0 : ℝ) 1 :=
            ⟨le_trans h0 hc.1, le_trans (le_of_lt hc.2) (hnode K hK').2⟩
          exact (hf c hc1).trans (ENNReal.ofReal_le_ofReal (hb hc1 (hnode K hK') hc.2.le))
        refine hconst.trans (le_of_eq ?_)
        rw [setLIntegral_const, Real.volume_Ico]
        have : ((K + 1 : ℕ) : ℝ) / M - K / M = 1 / M := by push_cast; ring
        rw [this, ← ENNReal.ofReal_mul hbK]
        congr 1
        ring
      have hS0 : 0 ≤ (∑ k ∈ Finset.range K, b ((k + 1 : ℕ) / M)) / M :=
        div_nonneg (Finset.sum_nonneg fun k hk =>
          hb0 _ (hnode k (lt_trans (Finset.mem_range.1 hk) hK'))) hMpos.le
      calc (∫⁻ c in Ico (0 : ℝ) (K / M), f c) + ∫⁻ c in Ico ((K : ℝ) / M) (((K + 1 : ℕ) : ℝ) / M), f c
          ≤ ENNReal.ofReal ((∑ k ∈ Finset.range K, b ((k + 1 : ℕ) / M)) / M) +
              ENNReal.ofReal (b (((K + 1 : ℕ) : ℝ) / M) / M) :=
            add_le_add (ih (Nat.le_of_succ_le hK)) hpiece
        _ = ENNReal.ofReal ((∑ k ∈ Finset.range (K + 1), b ((k + 1 : ℕ) / M)) / M) := by
            rw [← ENNReal.ofReal_add hS0 (div_nonneg hbK hMpos.le), Finset.sum_range_succ, add_div]
  calc ∫⁻ c in Icc (0 : ℝ) 1, f c = ∫⁻ c in Ico (0 : ℝ) (M / M), f c := by
        rw [div_self hMpos.ne']
        exact setLIntegral_congr Ico_ae_eq_Icc.symm
    _ ≤ _ := key M le_rfl

end GwQ9
