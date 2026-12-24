-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SbEll
import GwPaper.SbRho4

/-!
# SbNcx2Dens: the noncentral χ²₄ law has density `ell λ` with respect to χ²₄

`ncx2 λ = Σ_j Pois(λ/2)(j) • chi2 (j+1)` (GwQ1/Noncentral.lean) and
`densF (j+1) = densF 1 · (x/2)^j/(j+1)!`, so the Poisson mixture of densities is
`densF 1 (x) · e^{-λ/2} Σ_j (λx/4)^j/(j!(j+1)!) = densF 1 (x) · ell λ x`.
This is the 1-D identity behind `lmix_iso` (it replaces the sphere-moment computation of the original plan).

Source: GwQ1/Noncentral.lean (`ncx2`, `poisW`), GwQ1/Erlang.lean (`chi2`, `chiDens`, `densF`).

## Proof plan
* `sbDensF_succ`: `unfold GwQ1.densF`; `Nat.factorial_one`, `pow_succ`; `field_simp; ring`.
* `sbPoisW_term`: `unfold GwQ1.poisW`; `neg_div`, `mul_pow`, `div_pow`; `field_simp; ring`
  (`(lam/2)^j (x/2)^j = (lam*x/4)^j`).
* `sbNcx2_eq_withDensity`: unfold `GwQ1.ncx2`, `GwQ1.chi2`; rewrite each summand
  `ofReal (poisW _ j) • volume.withDensity (ofReal ∘ chiDens (j+1))` as
  `volume.withDensity (fun x => ofReal (poisW _ j) * ofReal (chiDens (j+1) x))` (`withDensity_smul`, reversed);
  `Measure.sum` of withDensities = withDensity of the `tsum` (`(withDensity_tsum _).symm`, measurability by
  `fun_prop`/`Measurable.ennreal_ofReal`). RHS: `(withDensity_mul volume hf hg).symm`. Then `congr 1; funext x`:
  case `x ≤ 0`: all `chiDens _ x = 0` (`GwQ1.chiDens`, `if_neg`), both sides `0` (`ENNReal.tsum_zero`/`simp`);
  case `0 < x`: `ofReal a * ofReal b = ofReal (a*b)` (`ENNReal.ofReal_mul`), `sbDensF_succ`, `sbPoisW_term`,
  then `ENNReal.ofReal_tsum_of_nonneg` (terms `≥ 0` since `x > 0`, `lam ≥ 0`; summability from
  `sbBesF_summable 1 (lam*x/4)` times constants: `Summable.mul_left`) and `tsum_mul_left`;
  finally `sbEll_eq` / unfold `ell` (`Real.toNNReal` coercion: `Real.coe_toNNReal _ hlam`).
-/

set_option linter.unusedVariables false

noncomputable section

open MeasureTheory Finset Real
open scoped BigOperators ENNReal

namespace GwPaper.Sg

theorem sbDensF_succ (j : ℕ) (x : ℝ) :
    GwQ1.densF (j + 1) x = GwQ1.densF 1 x * ((x / 2) ^ j / ((j + 1).factorial : ℝ)) := by
  unfold GwQ1.densF
  rw [Nat.factorial_one, pow_succ]
  have h1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j + 1 + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast [Nat.factorial_succ]
  ring

theorem sbPoisW_term (lam x : ℝ) (j : ℕ) :
    GwQ1.poisW (lam / 2) j * ((x / 2) ^ j / ((j + 1).factorial : ℝ)) =
      Real.exp (-lam / 2) * ((lam * x / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) := by
  unfold GwQ1.poisW
  have h1 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  have e : Real.exp (-(lam / 2)) = Real.exp (-lam / 2) := by rw [neg_div]
  rw [e]
  have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, div_pow, div_pow, mul_pow]
  field_simp
  rw [h4]
  ring

theorem sbNcx2_eq_withDensity {lam : ℝ} (hlam : 0 ≤ lam) :
    GwQ1.ncx2 lam.toNNReal = (GwQ1.chi2 1).withDensity (fun x => ENNReal.ofReal (ell lam x)) := by
  have hm : ∀ n : ℕ, Measurable (fun x : ℝ => ENNReal.ofReal (GwQ1.chiDens n x)) := by
    intro n
    unfold GwQ1.chiDens GwQ1.densF
    refine Measurable.ennreal_ofReal ?_
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  have hlam' : ((lam.toNNReal : NNReal) : ℝ) = lam := Real.coe_toNNReal _ hlam
  unfold GwQ1.ncx2 GwQ1.chi2
  have h1 : ∀ j : ℕ, ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j) •
      volume.withDensity (fun x => ENNReal.ofReal (GwQ1.chiDens (j + 1) x)) =
      volume.withDensity (fun x => ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j) *
        ENNReal.ofReal (GwQ1.chiDens (j + 1) x)) := by
    intro j
    have := withDensity_smul (μ := volume)
      (ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j)) (hm (j + 1))
    exact this.symm
  simp only [h1]
  have hsum : Measure.sum (fun j : ℕ => volume.withDensity (fun x => ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j) *
        ENNReal.ofReal (GwQ1.chiDens (j + 1) x))) =
      volume.withDensity (fun x => ∑' j : ℕ, ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j) *
        ENNReal.ofReal (GwQ1.chiDens (j + 1) x)) := by
    have := withDensity_tsum (μ := volume) (f := fun (j : ℕ) (x : ℝ) => ENNReal.ofReal (GwQ1.poisW ((lam.toNNReal : ℝ) / 2) j) *
        ENNReal.ofReal (GwQ1.chiDens (j + 1) x)) (fun j => (hm (j + 1)).const_mul _)
    rw [← this]
    congr 1
    funext x
    exact Pi.tsum_apply (Pi.summable.2 fun _ => CompleteLattice.summable)
  rw [hsum]
  have hell : Measurable (fun x : ℝ => ENNReal.ofReal (ell lam x)) :=
    (sbEll_continuous lam).measurable.ennreal_ofReal
  rw [← withDensity_mul _ (hm 1) hell]
  congr 1
  funext x
  rw [hlam']
  show _ = ENNReal.ofReal (GwQ1.chiDens 1 x) * ENNReal.ofReal (ell lam x)
  by_cases hx : 0 < x
  · have hc : ∀ n, GwQ1.chiDens n x = GwQ1.densF n x := fun n => if_pos hx
    simp only [hc]
    have hd : 0 ≤ GwQ1.densF 1 x := GwQ1.densF_nonneg 1 hx.le
    have hterm : ∀ j : ℕ, ENNReal.ofReal (GwQ1.poisW (lam / 2) j) *
        ENNReal.ofReal (GwQ1.densF (j + 1) x) =
        ENNReal.ofReal (GwQ1.densF 1 x * (Real.exp (-lam / 2) *
          ((lam * x / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))))) := by
      intro j
      rw [← ENNReal.ofReal_mul (GwQ1.poisW_nonneg (by positivity) j), sbDensF_succ,
        ← sbPoisW_term]
      congr 1; ring
    simp only [hterm]
    have hnn : ∀ j : ℕ, 0 ≤ GwQ1.densF 1 x * (Real.exp (-lam / 2) *
          ((lam * x / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) := by
      intro j
      have : 0 ≤ lam * x / 4 := by positivity
      positivity
    have hsm : Summable (fun j : ℕ => GwQ1.densF 1 x * (Real.exp (-lam / 2) *
          ((lam * x / 4) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))))) := by
      have := ((sbBesF_summable 1 (lam * x / 4)).mul_left (Real.exp (-lam / 2))).mul_left
        (GwQ1.densF 1 x)
      simpa [sbBesF] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsm, ← ENNReal.ofReal_mul hd]
    congr 1
    rw [tsum_mul_left, tsum_mul_left]
    unfold ell
    rfl
  · have hc : ∀ n, GwQ1.chiDens n x = 0 := fun n => if_neg hx
    simp [hc]