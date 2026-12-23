-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.YcClassEst
import GwExponent.Algebra.YcDiscard
import GwExponent.Algebra.YcEnergy
import GwExponent.Algebra.YcDecomp
import GwExponent.Algebra.YcCount

/-!
# Yc package `YcFinal`: assembly of the extension estimate for `k = 3, 4, 5`, net sign `≠ 0`

Statements:
* `yc_idx_est`: for a label `c ∈ ycIdx k T` and `g ∈ L¹ ∩ L²` vanishing off `ycQ k T c`:
  `∫_{ℝ³} |E_k g|^{12/k} ≤ ycKcls (∫|g|²)^{6/k}` (`yc_class_est` with `R = 2^r`, `δ = 2^n`, `n ≤ -1`).
* `yc_final`: the statement of `yc_ext_nonbalanced` (`YcMain.lean`, frozen), with `C = (ycKcls + 8L³) ycCN`, `a = 4`.

Source: architect plan steps 1 and 4; EXTENSION.md B2 last paragraph.

Proof plan:
* `yc_idx_est`: unpack `c = (a, b, m, r, n)` and `hc : c ∈ ycIdx k T` (`Finset.mem_filter`, `Finset.mem_product`,
  `Finset.mem_Icc`): `a, b, m` distinct, `n ≤ -1`. `R = 2^r > 0` (`zpow_pos`), `δ = 2^n > 0`,
  `δ ≤ 2^{-1} = 1/2` (`zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)`, `zpow_neg_one`). Apply `yc_class_est`
  (`ycQ` unfolds to `ycClass a b m (2^r) (2^n) (ycJ T)`).
* `yc_final`: `refine ⟨(ycKcls + 8 * L ^ 3) * ycCN, by positivity (ycKcls, ycCN > 0 by norm_num), 4, ?_⟩`;
  intro `k hk3 hk5 ε hε T hT f hf1 hf2 hfsupp`. Put `q = 12/k` (`1 ≤ q` since `k ≤ 5`; `q/2 = 6/k` by `ring`),
  `s = ycIdx k T`, `w c = ycW s (ycQ k T) c`, `D = ycDisc k T`.
  Index type `Option (YcIdx k)`, `s' = s.insertNone`; `G none = yeExt ε (D.indicator f)`,
  `G (some c) = yeExt ε (w c · f)`; `e none = ∫⁻ ‖D.indicator f‖ₑ²`, `e (some c) = ∫⁻ ‖w c · f‖ₑ²`.
  1. `yeExt ε f λ = ∑_{o ∈ s'} G o λ` (`yc_ext_decomp`, `Finset.sum_insertNone`, `add_comm`); `lintegral_congr`.
  2. `ya_sum_pieces (volume.restrict (yeBox L)) s' G hG q hq (K := ofReal (ycKcls + 8L³)) e hpiece
     (E := ∫⁻ ‖f‖ₑ²) hE`, where
     * `hG`: continuity (`yc_extG_continuous` with `yc_yeF_measurable`, integrability from `yc_wf_integrable`
       (`yc_Q_measurableSet`) and `yc_disc_integrable`), `.measurable.aemeasurable`.
     * `hpiece (some c)`: `setLIntegral_le_lintegral` then `yc_idx_est` (support: `yc_wf_support`; `yc_wf_integrable`,
       `yc_wf_memLp`), and `ofReal ycKcls ≤ ofReal (ycKcls + 8L³)` (`ENNReal.ofReal_le_ofReal`, `8L³ ≥ 0`).
     * `hpiece none`: `ya_box_trivial volume (yeF ε) (yc_yeF_measurable ε) (D.indicator f) D (yc_disc_measurableSet k T)
       (fun x hx => Set.indicator_of_notMem hx f) (yc_disc_memLp hf2) L q (by linarith) (by positivity)`:
       `≤ ofReal ((2L)³) (volume D · e none)^{q/2}`; `volume D ≤ 1` (`yc_disc_volume`), so
       `(volume D · e)^{q/2} ≤ e^{q/2}` (`ENNReal.rpow_le_rpow`, `mul_le_of_le_one_left`), `(2L)³ = 8L³ ≤ ycKcls + 8L³`.
     * `hE`: `Finset.sum_insertNone`, `yc_energy volume s (ycQ k T) (yc_Q_measurableSet k T) D (yc_disc_measurableSet k T)
       (fun x hx => (Set.mem_sdiff x).1 hx |>.2) f hf1.aemeasurable` (rearranged with `add_comm`).
  3. `#s' = #s + 1` (`Finset.card_insertNone`); `yc_count_bound hk3 hk5 hT`:
     `(#s + 1)^{q/2} ≤ ofReal (ycCN (1 + log T)⁴)`; `mul_le_mul` / `gcongr`.
  4. Constants: `ofReal (ycKcls + 8L³) * ofReal (ycCN (1+log T)⁴) = ofReal ((ycKcls + 8L³) ycCN (1+log T)⁴)`
     (`← ENNReal.ofReal_mul`, nonneg, `ring_nf`), and `E^{q/2} = (∫⁻ ‖f‖ₑ ^ 2)^{6/k}`.
-/

open MeasureTheory
open scoped ENNReal

namespace GwExponent.Algebra

theorem yc_idx_est {k : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (ε : Fin k → Bool) (hε : yeNet ε ≠ 0) {T : ℝ}
    {c : YcIdx k} (hc : c ∈ ycIdx k T) (g : (Fin k → ℝ) → ℂ) (hg1 : Integrable g) (hg2 : MemLp g 2)
    (hgQ : ∀ x, x ∉ ycQ k T c → g x = 0) :
    ∫⁻ lam, ‖yeExt ε g lam‖ₑ ^ ((12 : ℝ) / k) ≤
      ENNReal.ofReal ycKcls * (∫⁻ x, ‖g x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
  obtain ⟨a, b, m, r, n⟩ := c
  simp only [ycIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
  obtain ⟨⟨-, -, -, -, -, hn⟩, hab, ham, hbm⟩ := hc
  have hδ2 : (2 : ℝ) ^ n ≤ 1 / 2 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn
      _ = 1 / 2 := by norm_num
  exact yc_class_est hk3 hk5 ε hε hab ham hbm (zpow_pos (by norm_num) r) (zpow_pos (by norm_num) n)
    hδ2 (ycJ T) g hg1 hg2 hgQ

/-- The decomposition pieces indexed by `Option (YcIdx k)`: `none` is the discarded part, `some c` the
weighted class `c`. -/
private noncomputable def ycG {k : ℕ} (ε : Fin k → Bool) (T : ℝ) (f : (Fin k → ℝ) → ℂ) :
    Option (YcIdx k) → (ℝ × ℝ × ℝ) → ℂ :=
  fun o => Option.elim o (yeExt ε ((ycDisc k T).indicator f))
    (fun c => yeExt ε (fun x => (ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x))

/-- The energies of the pieces. -/
private noncomputable def ycE {k : ℕ} (T : ℝ) (f : (Fin k → ℝ) → ℂ) : Option (YcIdx k) → ℝ≥0∞ :=
  fun o => Option.elim o (∫⁻ x, ‖(ycDisc k T).indicator f x‖ₑ ^ 2)
    (fun c => ∫⁻ x, ‖(ycW (ycIdx k T) (ycQ k T) c x : ℂ) * f x‖ₑ ^ 2)

theorem yc_final (L : ℝ) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ a : ℕ, ∀ (k : ℕ), 3 ≤ k → k ≤ 5 → ∀ ε : Fin k → Bool, yeNet ε ≠ 0 →
      ∀ T : ℝ, 2 ≤ T → ∀ f : (Fin k → ℝ) → ℂ, Integrable f → MemLp f 2 →
        (∀ x, x ∉ yeCube k T → f x = 0) →
        ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k) ≤
          ENNReal.ofReal (C * (1 + Real.log T) ^ a) * (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
  have hK0 : 0 ≤ ycKcls := by unfold ycKcls ycN2; norm_num
  have hCN0 : 0 ≤ ycCN := by unfold ycCN; norm_num
  have hL3 : 0 ≤ 8 * L ^ 3 := by positivity
  refine ⟨(ycKcls + 8 * L ^ 3) * ycCN, by positivity, 4, ?_⟩
  intro k hk3 hk5 ε hε T hT f hf1 hf2 hfsupp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk5' : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
  have hq1 : (1 : ℝ) ≤ 12 / k := by rw [le_div_iff₀ hkpos]; linarith
  have hq2 : (12 : ℝ) / k / 2 = 6 / k := by ring
  set s := ycIdx k T with hs
  set D := ycDisc k T with hD
  set w : YcIdx k → (Fin k → ℝ) → ℝ := fun c => ycW s (ycQ k T) c with hw
  have hDm : MeasurableSet D := yc_disc_measurableSet k T
  have hQm := yc_Q_measurableSet k T
  have hDdisj : ∀ x ∈ D, x ∉ ⋃ c ∈ s, ycQ k T c := fun x hx => ((Set.mem_sdiff x).1 hx).2
  -- the decomposition
  have hdec : ∀ lam, yeExt ε f lam = ∑ o ∈ s.insertNone, ycG ε T f o lam := by
    intro lam
    rw [Finset.sum_insertNone, yc_ext_decomp ε f hf1 hfsupp lam, add_comm]
    rfl
  have hG : ∀ o, AEMeasurable (ycG ε T f o) (volume.restrict (yeBox L)) := by
    intro o
    cases o with
    | none =>
      exact (yc_extG_continuous volume (yeF ε) (yc_yeF_measurable ε) _
        (yc_disc_integrable hf1)).measurable.aemeasurable
    | some c =>
      exact (yc_extG_continuous volume (yeF ε) (yc_yeF_measurable ε) _
        (yc_wf_integrable s (ycQ k T) hQm c hf1)).measurable.aemeasurable
  have hpiece : ∀ o ∈ s.insertNone, ∫⁻ lam, ‖ycG ε T f o lam‖ₑ ^ ((12 : ℝ) / k) ∂(volume.restrict (yeBox L)) ≤
      ENNReal.ofReal (ycKcls + 8 * L ^ 3) * ycE T f o ^ ((12 : ℝ) / k / 2) := by
    intro o ho
    cases o with
    | none =>
      have h := ya_box_trivial volume (yeF ε) (yc_yeF_measurable ε) (D.indicator f) D hDm
        (fun x hx => Set.indicator_of_notMem hx f) (yc_disc_memLp hf2) L ((12 : ℝ) / k) (by linarith)
        (by linarith)
      have hvol : volume D ≤ 1 := yc_disc_volume hk3 hk5 hT
      refine h.trans ?_
      have h1 : (volume D * ∫⁻ x, ‖D.indicator f x‖ₑ ^ 2) ≤ ∫⁻ x, ‖D.indicator f x‖ₑ ^ 2 :=
        mul_le_of_le_one_left zero_le hvol
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : (0 : ℝ) ≤ 12 / k / 2)
      have h3 : ENNReal.ofReal ((2 * L) ^ 3) ≤ ENNReal.ofReal (ycKcls + 8 * L ^ 3) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
      exact mul_le_mul h3 h2 zero_le zero_le
    | some c =>
      have hc : c ∈ s := by simpa using ho
      have h := yc_idx_est hk3 hk5 ε hε hc _ (yc_wf_integrable s (ycQ k T) hQm c hf1)
        (yc_wf_memLp s (ycQ k T) hQm c hf2) (fun x hx => yc_wf_support s (ycQ k T) c f x hx)
      rw [hq2]
      refine (setLIntegral_le_lintegral _ _).trans (h.trans ?_)
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have hE : ∑ o ∈ s.insertNone, ycE T f o ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [Finset.sum_insertNone, add_comm]
    exact yc_energy volume s (ycQ k T) hQm D hDm hDdisj f hf1.aemeasurable
  have hsum := ya_sum_pieces (volume.restrict (yeBox L)) s.insertNone (ycG ε T f) hG ((12 : ℝ) / k) hq1
    (ENNReal.ofReal (ycKcls + 8 * L ^ 3)) (ycE T f) hpiece _ hE
  rw [Finset.card_insertNone, hq2] at hsum
  have hcount := yc_count_bound hk3 hk5 hT
  calc ∫⁻ lam in yeBox L, ‖yeExt ε f lam‖ₑ ^ ((12 : ℝ) / k)
      = ∫⁻ lam, ‖∑ o ∈ s.insertNone, ycG ε T f o lam‖ₑ ^ ((12 : ℝ) / k) ∂(volume.restrict (yeBox L)) := by
        simp_rw [hdec]
    _ ≤ _ := hsum
    _ ≤ ENNReal.ofReal (ycKcls + 8 * L ^ 3) * ENNReal.ofReal (ycCN * (1 + Real.log T) ^ 4) *
          (∫⁻ x, ‖f x‖ₑ ^ 2) ^ ((6 : ℝ) / k) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end GwExponent.Algebra
