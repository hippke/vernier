-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CjVdcRoot
import GwPaper.CdNorm
import GwPaper.CjDefs

/-!
# CjPiece: Lemma S for the cubic phase, piece by piece (package)

* `cj_piece_bound`: `CjPieceOK y α β ℓ → ‖∫_α^β e^{iφ_y}‖ ≤ ℓ`: the six cases of `CjPieceOK` are `cj_vdc_trivial`,
  `cj_vdc_inc`, `cj_vdc_dec_neg`, `cj_vdc_inc_right`, `cj_vdc_neg_right`, `cj_vdc_root` with `φ = cdPhi y`,
  `φ' = cjDPhi y`, `φ'' = cjDDPhi y` (`HasDerivAt` by `hasDerivAt_id`, `.pow`, `.const_mul`, `.add`; `ring_nf`).
  (In the trivial case `β - α ≤ ℓ` use `cj_vdc_trivial` and `le_trans`.)
* `cj_pieces_bound`: for a list of breakpoints `-1 = p₀ ≤ p₁ ≤ … ≤ p_n = 1` (a function `p : ℕ → ℝ` with
  `p 0 = -1`, `p n = 1`, monotone on `0..n`) and bounds `ℓ k` with `CjPieceOK y (p k) (p (k+1)) (ℓ k)`,
  `‖cdG y‖ ≤ ½ Σ_{k<n} ℓ k`: `intervalIntegral.sum_integral_adjacent_intervals`, `norm_sum_le`, `cj_piece_bound`.
-/

open MeasureTheory Real Set
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Cr

private theorem cjpc_hd (y : Θ) (v : ℝ) : HasDerivAt (cdPhi y) (cjDPhi y v) v := by
  have h := (((hasDerivAt_id v).const_mul (y 0)).add (((hasDerivAt_id v).pow 2).const_mul (y 1))).add
    (((hasDerivAt_id v).pow 3).const_mul (y 2))
  unfold cdPhi cjDPhi
  convert h using 1
  · ext s; simp
  · simp; ring

private theorem cjpc_hdd (y : Θ) (v : ℝ) : HasDerivAt (cjDPhi y) (cjDDPhi y v) v := by
  have h := (((hasDerivAt_id v).const_mul (2 * y 1)).const_add (y 0)).add
    (((hasDerivAt_id v).pow 2).const_mul (3 * y 2))
  unfold cjDPhi cjDDPhi
  convert h using 1
  · ext s; simp
  · simp; ring

private theorem cjpc_cont (y : Θ) : Continuous (cjDDPhi y) := by
  unfold cjDDPhi; fun_prop

theorem cj_piece_bound (y : Θ) (α β ℓ : ℝ) (h : CjPieceOK y α β ℓ) :
    ‖∫ v in α..β, Complex.exp (Complex.I * (cdPhi y v : ℂ))‖ ≤ ℓ := by
  obtain ⟨hab, hℓ, h⟩ := h
  have hd := cjpc_hd y
  have hdd := cjpc_hdd y
  have hc := cjpc_cont y
  rcases h with h | ⟨hs, h2⟩ | ⟨hs, h2⟩ | ⟨hs, h2⟩ | ⟨hs, h2⟩ | ⟨lam, hlam, h16, hsep⟩
  · exact (cj_vdc_trivial (cdPhi y) (continuous_iff_continuousAt.2 fun v => (hd v).continuousAt)
      α β hab).trans h
  · by_cases hb : α + ℓ ≤ β
    · exact cj_vdc_inc _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inr ⟨hb, h2⟩)
    · exact cj_vdc_inc _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inl (by linarith))
  · by_cases hb : α + ℓ ≤ β
    · exact cj_vdc_dec_neg _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inr ⟨hb, h2⟩)
    · exact cj_vdc_dec_neg _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inl (by linarith))
  · by_cases hb : α ≤ β - ℓ
    · exact cj_vdc_inc_right _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inr ⟨hb, h2⟩)
    · exact cj_vdc_inc_right _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inl (by linarith))
  · by_cases hb : α ≤ β - ℓ
    · exact cj_vdc_neg_right _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inr ⟨hb, h2⟩)
    · exact cj_vdc_neg_right _ _ _ α β ℓ hab hℓ hd hdd hc (fun v hv => (hs v hv).1)
        (fun v hv => (hs v hv).2) (Or.inl (by linarith))
  · exact cj_vdc_root _ _ _ α β ℓ lam hab hℓ hlam hd hdd hc h16 hsep

theorem cj_pieces_bound (y : Θ) (n : ℕ) (p ℓ : ℕ → ℝ) (h0 : p 0 = -1) (hn : p n = 1)
    (hok : ∀ k < n, CjPieceOK y (p k) (p (k + 1)) (ℓ k)) :
    ‖cdG y‖ ≤ (1 / 2) * ∑ k ∈ Finset.range n, ℓ k := by
  have hcont : Continuous fun v : ℝ => Complex.exp (Complex.I * (cdPhi y v : ℂ)) := by
    have : Continuous (cdPhi y) := continuous_iff_continuousAt.2 fun v => (cjpc_hd y v).continuousAt
    fun_prop
  have hsum : ∫ v in (-1 : ℝ)..1, Complex.exp (Complex.I * (cdPhi y v : ℂ)) =
      ∑ k ∈ Finset.range n, ∫ v in (p k)..(p (k + 1)), Complex.exp (Complex.I * (cdPhi y v : ℂ)) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := p)
      (f := fun v : ℝ => Complex.exp (Complex.I * (cdPhi y v : ℂ))) (μ := volume) (n := n)
      (fun k _ => hcont.intervalIntegrable _ _)
    rw [h0, hn] at this
    exact this.symm
  unfold cdG
  rw [norm_mul, hsum]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  exact cj_piece_bound y _ _ _ (hok k (Finset.mem_range.1 hk))

end GwPaper.Cr
