-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TmView
import GwPaper.TmChain
import GwPaper.TmBlm

/-!
# Tm: the node-work lower bound for surrogate programs (threshold form of the chain bound)

If a surrogate program detects at depth `D` (population power `β`, size `α`, in every view) and every valid
non-start state with fewer than `Nstar` cells has small U(1) evidence at the quantile source `c = cq`,
  nb(s) · blm σ (rho2 D cq · frac s) ≤ −y0 + σ x2   for some σ ≥ smin,
then the node work satisfies
  C ≥ (1 − (1−β)/cq − α − e^{−y0} − τ) · Nstar · e^{−x2},   τ = e^{−y0} e^{−smin z} + √(2θ)/2,
for any `θ, z` with `exp(x2 + z) ≤ θ · Nmin`.

Proof plan (about 250 lines).
1. Evidence bounds for `c ∈ [0, cq]`: `rho2_mono`, `blm_mono`, `blm_nonneg`; `∑_b blm σ (lams s r b) = nb · blm σ (r frac)`
   (`Finset.sum_const`, `card_fin`). With `sigTail_cell_le` (exponent `σ`):
   (a) `sigTail_s(e^{x2}) ≤ e^{−y0}`; (b) for `l₁ = θ · cells s ≥ θ Nmin ≥ e^{x2+z}` (`cellsReal_le_cells`,
   `Nmin_le_cellsReal`): `sigTail_s(l₁) ≤ e^{−y0} e^{−σ z} ≤ e^{−y0} e^{−smin z}` (`Real.rpow_le_rpow`, `Real.exp_le_exp`).
2. End view: if `cells (chain last) < Nstar` then (start: `tvM_of_nb_zero` gives TV = 0; otherwise `tvM_rhoF_le` with
   `anc = id`, `fibreMax id = 1`, `l₁ = θ cells`) TV ≤ τ for all `c ≤ cq`; with `endPower_le_one` and `popMean_le`
   (B = α + τ): β ≤ (1 − cq) + cq (α + τ), i.e. `1 − (1−β)/cq − α − τ ≤ 0`; then the claimed left side is ≤ 0 ≤ C
   (`Nstar > 0`, `exp > 0`). So assume `Nstar ≤ cells (chain last)` (or the left side is ≤ 0).
3. `cells (chain 0) = 1 < Nstar` (`p.chain_zero`, `cells_start`). `exists_crossing` on `k ↦ (cells (chain k) : ℝ)`
   gives a step `k` with `cells a < Nstar ≤ cells b` (`a = chain k.castSucc`, `b = chain k.succ`).
4. In view `k`, for `c ∈ [0, cq]` (`power_sub_size_le` with `l₁ = θ cells a`, `l₂ = e^{x2}`; `fibreMax_le` and
   `cells a ≤ cells b` give `fibreMax · l₁ / cells b ≤ 2θ`): power − size ≤ τ + e^{−y0} + C e^{x2}/Nstar
   (start case: `sigTail_of_nb_zero`, `tvM_of_nb_zero`, `x2 > 0`). With `power_le_one`, `popMean_le` and the
   hypotheses `β ≤ popMean`, `size ≤ α`: β ≤ (1−cq) + cq (α + τ + e^{−y0} + C e^{x2}/Nstar). Rearrange (`cq > 0`,
   `field_simp`, `nlinarith`).
-/

open MeasureTheory Finset
open scoped ENNReal NNReal Real

noncomputable section

namespace GwPaper.Tm

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Step bound in total-variation form (power − size ≤ TV + tail + C l₂ / Nb). -/
private lemma tmp_step_tv (p : Program Y) (k : Fin p.K) (r : ℝ) (hr : 0 ≤ r) (l₂ : ℝ) (hl₂ : 0 ≤ l₂) :
    p.power k r - p.size k ≤
      Hitting.tvM (nullOf (p.chain k.castSucc)) (rhoF (cellLRnn (lams (p.chain k.castSucc) r)) (p.anc k)) +
        (sigTail (cellNull (p.chain k.castSucc).nb) (cellLRnn (lams (p.chain k.castSucc) r)) l₂ +
          p.C * l₂ / (cells (p.chain k.succ) : ℝ)) := by
  have hl : ∀ b, 0 ≤ lams (p.chain k.castSucc) r b := fun b => mul_nonneg hr (frac_nonneg _)
  have hNb : 0 < cells (p.chain k.succ) := one_le_cells _
  set ν := cellNull (p.chain k.castSucc).nb
  set lr := cellLRnn (lams (p.chain k.castSucc) r)
  have hlr : Measurable lr := measurable_cellLRnn _
  have hint := integrable_cellLRnn _ hl
  have h1 := integral_cellLRnn _ hl
  have hρ := measurable_rhoF (Na := cells (p.chain k.castSucc)) lr hlr (p.anc k)
  have hρi := integrable_rhoF ν lr hlr hint (p.anc k)
  have hρ1 := integral_rhoF ν lr hlr h1 (p.anc k)
  have h := Hitting.test_advantageM_le (p.prober k) (nullF _ ν) (rhoF lr (p.anc k)) p.Q0 p.Q1 hNb
    (p.prober_meas k) hρ hρi hρ1 p.hQ0 p.hQ1 p.C (p.test k) (p.test_meas k) (p.test_nonneg k) (p.test_le_one k)
  have h2 := Hitting.hitProbM_le_tail (p.prober k) (nullF _ ν) (rhoF lr (p.anc k)) p.Q0 p.Q1 (p.prober_meas k)
    hρ hρi p.hQ0 p.hQ1 p.C l₂ hl₂
  rw [tailProbM_rhoF ν lr hlr (p.anc k) hNb] at h2
  unfold Program.power Program.size
  unfold nullOf
  linarith

private lemma tmp_fibreMax_id (N : ℕ) : (fibreMax (id : Fin N → Fin N) : ℝ) ≤ 1 := by
  classical
  have : fibreMax (id : Fin N → Fin N) ≤ 1 := by
    unfold fibreMax
    refine Finset.sup_le fun a _ => ?_
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hx hy
    rw [hx, hy]
  exact_mod_cast this

/-- Evidence bound of a small state for all sources with `c ∈ [0, cq]`. -/
private lemma tmp_evid {s : St} {D cq σ y0 x2 : ℝ} (hσ : 0 ≤ σ)
    (hb : (s.nb : ℝ) * blm σ (rho2 D cq * s.frac) ≤ -y0 + σ * x2) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) cq)
    {l : ℝ} (hl : 0 < l) :
    sigTail (cellNull s.nb) (cellLRnn (lams s (rho2 D c))) l ≤ Real.exp (-y0 + σ * x2) / l ^ σ := by
  have hr := rho2_nonneg D c
  have hl' : ∀ b, 0 ≤ lams s (rho2 D c) b := fun b => mul_nonneg hr (frac_nonneg _)
  have h := sigTail_cell_le (lams s (rho2 D c)) hl' σ l hσ hl
  have hsum : ∑ b, blm σ (lams s (rho2 D c) b) = (s.nb : ℝ) * blm σ (rho2 D c * s.frac) := by
    simp [lams, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmono : (s.nb : ℝ) * blm σ (rho2 D c * s.frac) ≤ (s.nb : ℝ) * blm σ (rho2 D cq * s.frac) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply blm_mono σ hσ (mul_nonneg hr (frac_nonneg _))
    exact mul_le_mul_of_nonneg_right (rho2_mono D hc.1 hc.2) (frac_nonneg _)
  rw [hsum] at h
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
  exact Real.exp_le_exp.2 (hmono.trans hb)

private lemma tmp_evid_a {σ y0 x2 : ℝ} :
    Real.exp (-y0 + σ * x2) / Real.exp x2 ^ σ = Real.exp (-y0) := by
  rw [← Real.exp_mul, ← Real.exp_sub]; congr 1; ring

private lemma tmp_evid_b {σ smin y0 x2 z l : ℝ} (hσ : smin ≤ σ) (hsmin : 0 < smin) (hz : 0 ≤ z)
    (hl : Real.exp (x2 + z) ≤ l) :
    Real.exp (-y0 + σ * x2) / l ^ σ ≤ Real.exp (-y0) * Real.exp (-(smin * z)) := by
  have hσ0 : 0 ≤ σ := hsmin.le.trans hσ
  have hpow : Real.exp ((x2 + z) * σ) ≤ l ^ σ := by
    rw [Real.exp_mul]; exact Real.rpow_le_rpow (Real.exp_pos _).le hl hσ0
  calc Real.exp (-y0 + σ * x2) / l ^ σ ≤ Real.exp (-y0 + σ * x2) / Real.exp ((x2 + z) * σ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hpow
    _ = Real.exp (-y0 + -(σ * z)) := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-y0 + -(smin * z)) := by
        apply Real.exp_le_exp.2; nlinarith
    _ = _ := Real.exp_add _ _

theorem Program.node_work_ge (p : Program Y) {D β α cq θ smin Nstar x2 y0 z : ℝ}
    (hdet : p.DetectsAt D β α) (hcq0 : 0 < cq) (hcq1 : cq ≤ 1) (hθ : 0 < θ) (hsmin : 0 < smin)
    (hx2 : 0 < x2) (hz : 0 ≤ z) (hθN : Real.exp (x2 + z) ≤ θ * Nmin) (hN1 : 1 < Nstar)
    (hG : ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < Nstar →
      ∃ σ, smin ≤ σ ∧ (s.nb : ℝ) * blm σ (rho2 D cq * s.frac) ≤ -y0 + σ * x2) :
    (1 - (1 - β) / cq - α - Real.exp (-y0) -
        (Real.exp (-y0) * Real.exp (-(smin * z)) + Real.sqrt (2 * θ) / 2)) * Nstar * Real.exp (-x2)
      ≤ (p.C : ℝ) := by
  classical
  obtain ⟨hview, hβend, hsizeEnd⟩ := hdet
  set τ := Real.exp (-y0) * Real.exp (-(smin * z)) + Real.sqrt (2 * θ) / 2 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hNpos : 0 < Nstar := by linarith
  have hey0 : 0 ≤ Real.exp (-y0) := (Real.exp_pos _).le
  have hCe : 0 ≤ (p.C : ℝ) * Real.exp x2 / Nstar := by positivity
  have hα0 : 0 ≤ α := by
    refine le_trans ?_ hsizeEnd
    exact integral_nonneg fun f => p.endTest_nonneg f
  -- evidence bounds of a small non-start state
  have hsmall : ∀ s : St, s.Valid → s ≠ St.start → (cells s : ℝ) < Nstar → ∀ c ∈ Set.Icc (0 : ℝ) cq,
      sigTail (cellNull s.nb) (cellLRnn (lams s (rho2 D c))) (Real.exp x2) ≤ Real.exp (-y0) ∧
      sigTail (cellNull s.nb) (cellLRnn (lams s (rho2 D c))) (θ * cells s) ≤
        Real.exp (-y0) * Real.exp (-(smin * z)) := by
    intro s hv hs hlt c hc
    obtain ⟨σ, hσ, hb⟩ := hG s hv hs hlt
    have hσ0 : 0 ≤ σ := hsmin.le.trans hσ
    have hcl : Real.exp (x2 + z) ≤ θ * cells s :=
      hθN.trans (mul_le_mul_of_nonneg_left ((Nmin_le_cellsReal s hv hs).trans (cellsReal_le_cells s)) hθ.le)
    have hl1 : 0 < θ * (cells s : ℝ) := (Real.exp_pos _).trans_le hcl
    refine ⟨?_, ?_⟩
    · have := tmp_evid hσ0 hb hc (Real.exp_pos x2)
      rwa [tmp_evid_a] at this
    · exact (tmp_evid hσ0 hb hc hl1).trans (tmp_evid_b hσ hsmin hz hcl)
  suffices hβ : β ≤ (1 - cq) + cq * (α + Real.exp (-y0) + τ + p.C * Real.exp x2 / Nstar) by
    have hkey : 1 - (1 - β) / cq - α - Real.exp (-y0) - τ ≤ p.C * Real.exp x2 / Nstar := by
      have h1 : 1 - (α + Real.exp (-y0) + τ + p.C * Real.exp x2 / Nstar) ≤ (1 - β) / cq := by
        rw [le_div_iff₀ hcq0]; nlinarith
      linarith
    have hpos : 0 ≤ Nstar * Real.exp (-x2) := by positivity
    calc _ = (1 - (1 - β) / cq - α - Real.exp (-y0) - τ) * (Nstar * Real.exp (-x2)) := by ring
      _ ≤ (p.C * Real.exp x2 / Nstar) * (Nstar * Real.exp (-x2)) := mul_le_mul_of_nonneg_right hkey hpos
      _ = p.C * (Real.exp x2 * Real.exp (-x2)) := by field_simp
      _ = p.C := by rw [← Real.exp_add]; simp
  by_cases hend : (cells (p.chain (Fin.last p.K)) : ℝ) < Nstar
  · -- end view: the last state is small
    set s := p.chain (Fin.last p.K) with hs
    have hB : ∀ c ∈ Set.Icc (0 : ℝ) cq, p.endPower (rho2 D c) ≤ α + τ := by
      intro c hc
      have h := p.endPower_sub_endSize_le (rho2 D c) (rho2_nonneg D c)
      have htv : Hitting.tvM (nullOf s) (rhoF (cellLRnn (lams s (rho2 D c))) (id : Fin (cells s) → _)) ≤ τ := by
        by_cases hst : s = St.start
        · have hnb : s.nb = 0 := by rw [hst]; rfl
          rw [tvM_of_nb_zero s hnb (rho2 D c) _ (one_le_cells s)]; exact hτ0
        · have hl' : ∀ b, 0 ≤ lams s (rho2 D c) b := fun b => mul_nonneg (rho2_nonneg D c) (frac_nonneg _)
          have hcs : (0 : ℝ) < cells s := by exact_mod_cast one_le_cells s
          have h2 := tvM_rhoF_le (cellNull s.nb) (cellLRnn (lams s (rho2 D c))) (measurable_cellLRnn _)
            (integrable_cellLRnn _ hl') (integral_cellLRnn _ hl') (id : Fin (cells s) → _) (one_le_cells s)
            (θ * cells s) (by positivity)
          have h3 := (hsmall s (p.valid _) hst hend c hc).2
          have hsq : Real.sqrt ((fibreMax (id : Fin (cells s) → _) : ℝ) * (θ * cells s) / cells s) ≤
              Real.sqrt (2 * θ) := by
            apply Real.sqrt_le_sqrt
            rw [div_le_iff₀ hcs]
            have := tmp_fibreMax_id (cells s)
            have hθc : 0 ≤ θ * (cells s : ℝ) := by positivity
            nlinarith
          unfold nullOf
          rw [hτ]; linarith
      linarith
    have hpm := popMean_le (fun c => p.endPower (rho2 D c)) cq (α + τ) hcq0.le hcq1 (by linarith)
      (fun c _ => p.endPower_le_one _ (rho2_nonneg D c)) hB
    have : cq * (α + τ) ≤ cq * (α + Real.exp (-y0) + τ + p.C * Real.exp x2 / Nstar) :=
      mul_le_mul_of_nonneg_left (by linarith) hcq0.le
    linarith
  · -- crossing step
    rw [not_lt] at hend
    have h0 : (cells (p.chain 0) : ℝ) < Nstar := by
      rw [p.chain_zero, cells_start]; exact_mod_cast hN1
    obtain ⟨k, hka, hkb⟩ := exists_crossing (fun i => (cells (p.chain i) : ℝ)) Nstar h0 hend
    set a := p.chain k.castSucc with ha
    set b := p.chain k.succ with hb
    have hcb : (0 : ℝ) < cells b := hNpos.trans_le hkb
    have hB : ∀ c ∈ Set.Icc (0 : ℝ) cq,
        p.power k (rho2 D c) ≤ α + Real.exp (-y0) + τ + p.C * Real.exp x2 / Nstar := by
      intro c hc
      have h := tmp_step_tv p k (rho2 D c) (rho2_nonneg D c) (Real.exp x2) (Real.exp_pos _).le
      have hsz := (hview k).2
      have hCb : (p.C : ℝ) * Real.exp x2 / (cells b : ℝ) ≤ p.C * Real.exp x2 / Nstar :=
        div_le_div_of_nonneg_left (by positivity) hNpos hkb
      have hrest : Hitting.tvM (nullOf a) (rhoF (cellLRnn (lams a (rho2 D c))) (p.anc k)) +
          sigTail (cellNull a.nb) (cellLRnn (lams a (rho2 D c))) (Real.exp x2) ≤ Real.exp (-y0) + τ := by
        by_cases hst : a = St.start
        · have hnb : a.nb = 0 := by rw [hst]; rfl
          rw [tvM_of_nb_zero a hnb (rho2 D c) (p.anc k) (one_le_cells b),
            sigTail_of_nb_zero a hnb (rho2 D c) _ (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hx2)]
          linarith
        · have hl' : ∀ b, 0 ≤ lams a (rho2 D c) b := fun b => mul_nonneg (rho2_nonneg D c) (frac_nonneg _)
          have hca : (0 : ℝ) < cells a := by exact_mod_cast one_le_cells a
          have h2 := tvM_rhoF_le (cellNull a.nb) (cellLRnn (lams a (rho2 D c))) (measurable_cellLRnn _)
            (integrable_cellLRnn _ hl') (integral_cellLRnn _ hl') (p.anc k) (one_le_cells b)
            (θ * cells a) (by positivity)
          have h3 := hsmall a (p.valid _) hst hka c hc
          have hsq : Real.sqrt ((fibreMax (p.anc k) : ℝ) * (θ * cells a) / cells b) ≤ Real.sqrt (2 * θ) := by
            apply Real.sqrt_le_sqrt
            rw [div_le_iff₀ hcb]
            have hf := p.fibreMax_le k
            have hfa : (fibreMax (p.anc k) : ℝ) * cells a ≤ cells b + cells a := by
              have := mul_le_mul_of_nonneg_right hf hca.le
              rwa [add_mul, div_mul_cancel₀ _ hca.ne', one_mul] at this
            have hab : (cells a : ℝ) ≤ cells b := by linarith
            nlinarith
          unfold nullOf at h2 ⊢
          rw [hτ]; linarith
      linarith
    have hpm := popMean_le (fun c => p.power k (rho2 D c)) cq _ hcq0.le hcq1 (by positivity)
      (fun c _ => p.power_le_one k _ (rho2_nonneg D c)) hB
    linarith [(hview k).1]

end GwPaper.Tm
