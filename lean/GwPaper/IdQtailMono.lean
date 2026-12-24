-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ9.UBnd

/-!
# IdQtailMono (sub-part Id, group Ik): monotonicity of the non-central tail `Qtail t λ`

`GwQ1.Qtail t λ = Σ_j p_j(λ/2) · chiSf (j+1) t` (`= P(ncx2 λ > t)` by `GwQ1.ncx2_Ioi`).
* `id_Qtail_monotoneOn`: non-decreasing in `λ ≥ 0` (for `t ≥ 0`);
* `id_Qtail_antitoneOn`: non-increasing in `t ≥ 0` (for `λ ≥ 0`);
* `id_Qtail_nonneg`, `id_Qtail_le_one`: `0 ≤ Qtail t λ ≤ 1`.

## Proof plan
* `id_Qtail_nonneg`: `tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg (by positivity) j) (GwQ1.chiSf_nonneg _ ht)`
  (copy of `GwQ9.Qtail_nonneg`, which lives in the heavier `GwQ9.NP`).
* `id_Qtail_le_one`: termwise `poisW · chiSf ≤ poisW` (`GwQ1.chiSf_le_one`), `Summable.tsum_le_tsum` against
  `GwQ1.summable_poisW` (with `GwQ1.summable_tail_terms ht hlam`), `GwQ1.tsum_poisW`.
  (Alternatively `GwQ9.Qtail_le_UBnd 0` and `UBnd 0 t λ = 1` by `simp [GwQ9.UBnd]`.)
* `id_Qtail_antitoneOn`: for `0 ≤ a ≤ b`: `Summable.tsum_le_tsum` with termwise
  `mul_le_mul_of_nonneg_left (GwQ1.chiSf_antitoneOn (j+1) ha hb hab) (GwQ1.poisW_nonneg _ j)`, summability
  `GwQ1.summable_tail_terms hb hlam` and `… ha hlam`.
* `id_Qtail_monotoneOn` (the only real step). Fix `0 ≤ a ≤ b`. For every `J`:
  `Qtail t a ≤ GwQ9.UBnd J t a ≤ GwQ9.UBnd J t b` (`GwQ9.Qtail_le_UBnd J ht ha`, `GwQ9.UBnd_monotoneOn J ht ha hb hab`).
  Claim `Tendsto (fun J => GwQ9.UBnd J t b) atTop (𝓝 (Qtail t b))`. Write `u j := poisW (b/2) j * (1 - chiSf (j+1) t)`
  (summable: `0 ≤ u j ≤ poisW (b/2) j`). Then `Qtail t b = 1 - Σ' u` (from `tsum_poisW` and `Summable.tsum_sub`:
  `Σ' (poisW - poisW·S) = Σ' poisW - Σ' poisW·S`), and `UBnd J t b = 1 - Σ_{j<J} u j`; the partial sums tend to
  `Σ' u` (`(hu.hasSum).tendsto_sum_nat`), so `UBnd J t b → 1 - Σ' u` (`Tendsto.const_sub`).
  Conclude with `ge_of_tendsto hlim (Filter.Eventually.of_forall fun J => …)` (`Qtail t a ≤ UBnd J t b` for all `J`).
-/

open MeasureTheory Real Set Filter Topology Finset

noncomputable section

namespace GwPaper.Ik

/-- The non-central tail is non-negative. -/
theorem id_Qtail_nonneg {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : 0 ≤ GwQ1.Qtail t lam := by
  exact tsum_nonneg fun j => mul_nonneg (GwQ1.poisW_nonneg (by positivity) j) (GwQ1.chiSf_nonneg _ ht)

/-- The non-central tail is at most `1`. -/
theorem id_Qtail_le_one {t lam : ℝ} (ht : 0 ≤ t) (hlam : 0 ≤ lam) : GwQ1.Qtail t lam ≤ 1 := by
  have hμ : 0 ≤ lam / 2 := by positivity
  unfold GwQ1.Qtail
  calc ∑' j, GwQ1.poisW (lam / 2) j * GwQ1.chiSf (j + 1) t ≤ ∑' j, GwQ1.poisW (lam / 2) j := by
        refine Summable.tsum_le_tsum (fun j => ?_) (GwQ1.summable_tail_terms ht hlam)
          (GwQ1.summable_poisW _)
        calc GwQ1.poisW (lam / 2) j * GwQ1.chiSf (j + 1) t ≤ GwQ1.poisW (lam / 2) j * 1 :=
              mul_le_mul_of_nonneg_left (GwQ1.chiSf_le_one _ ht) (GwQ1.poisW_nonneg hμ _)
          _ = GwQ1.poisW (lam / 2) j := mul_one _
    _ = 1 := GwQ1.tsum_poisW _

/-- The non-central tail decreases in the threshold. -/
theorem id_Qtail_antitoneOn {lam : ℝ} (hlam : 0 ≤ lam) : AntitoneOn (fun t => GwQ1.Qtail t lam) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hμ : 0 ≤ lam / 2 := by positivity
  exact Summable.tsum_le_tsum (fun j =>
    mul_le_mul_of_nonneg_left (GwQ1.chiSf_antitoneOn (j + 1) ha hb hab) (GwQ1.poisW_nonneg hμ j))
    (GwQ1.summable_tail_terms hb' hlam) (GwQ1.summable_tail_terms ha' hlam)

/-- The non-central tail increases in the non-centrality. -/
theorem id_Qtail_monotoneOn {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (GwQ1.Qtail t) (Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have hμ : 0 ≤ b / 2 := by positivity
  set u : ℕ → ℝ := fun j => GwQ1.poisW (b / 2) j * (1 - GwQ1.chiSf (j + 1) t) with hu_def
  have hu_eq : ∀ j, u j = GwQ1.poisW (b / 2) j - GwQ1.poisW (b / 2) j * GwQ1.chiSf (j + 1) t := by
    intro j; simp only [hu_def]; ring
  have hu : Summable u := by
    have := (GwQ1.summable_poisW (b / 2)).sub (GwQ1.summable_tail_terms ht hb')
    exact this.congr fun j => (hu_eq j).symm
  have hQ : GwQ1.Qtail t b = 1 - ∑' j, u j := by
    have h1 : ∑' j, u j = ∑' j, GwQ1.poisW (b / 2) j - ∑' j, GwQ1.poisW (b / 2) j * GwQ1.chiSf (j + 1) t := by
      rw [← Summable.tsum_sub (GwQ1.summable_poisW _) (GwQ1.summable_tail_terms ht hb')]
      exact tsum_congr hu_eq
    rw [h1, GwQ1.tsum_poisW]
    unfold GwQ1.Qtail
    ring
  have hlim : Tendsto (fun J => GwQ9.UBnd J t b) atTop (𝓝 (GwQ1.Qtail t b)) := by
    rw [hQ]
    have := hu.hasSum.tendsto_sum_nat.const_sub 1
    simpa [GwQ9.UBnd, hu_def] using this
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun J =>
    (GwQ9.Qtail_le_UBnd J ht ha').trans (GwQ9.UBnd_monotoneOn J ht ha hb hab))

end GwPaper.Ik
