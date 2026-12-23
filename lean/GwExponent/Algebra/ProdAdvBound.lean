-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.ProdDegGen
import GwExponent.Algebra.Walsh
import GwExponent.Algebra.ProdDefs

/-!
# FACTORS (3.0): the L1-advantage of a window factor is at most `advB · N' · √(s + 1)` (package `ProdAdvBound`)

(F-L) `f` has Walsh weight only at degree `0` and at degrees in `[j0, J1]` (`j0 ≥ 1`). Then
  `E_θ |u_f(θ)| ≤ ∑_{j0 ≤ j ≤ J1} E_θ |F_j(μ_θ)|`                                   (`eθ_shift_le_degParts`).
With `j0 = 24`, a geometric frame `C0 H^k / Dn` for `μ`, and for each `j ∈ [24, J1]` a cut decomposition of
every colour-coded tensor with rank `R_j ≤ ρ_j (s + 1)` and norm `≤ N' σ_f` (H2_j; Circ supplies `R_j`, `ρ_j`):
  `γ₁(f) ≤ advB C0 H Dn ρ J1 · N' · √(s + 1)`                                         (`l1Adv_le_advB`).
In the notes' notation `advB ≈ B_q √(Λ_q / N_A)` with `B_q = D_q C_1^{D_q}`.
Source: FACTORS.md sect. 3, hypotheses (F-H1, H2, L) and (3.0). `s` is a real `≥ 0` (a circuit size, cast).

Proof plan.
1. `eθ_shift_le_degParts`: `shift_eq_sum_degPart`; `degPart f j = 0` for `1 ≤ j < j0` and `j > J1`
   (`degPart` is a sum of `walsh f S · …` over `|S| = j`, all zero by (F-L): `Finset.sum_eq_zero`), so the sum
   over `Icc 1 |ι|` reduces to `Icc j0 J1 ∩ Icc 1 |ι|` ⊆ `Icc j0 J1` (extra terms in `Icc j0 J1` beyond `|ι|`
   are `0` by `degPart_eq_zero_of_gt`; use `Finset.sum_subset`). Triangle inequality (`Finset.abs_sum_le_sum_abs`)
   and swap `eθ` with the finite sum (unfold `eθ`, `Finset.sum_comm`, `Finset.sum_div`).
2. `l1Adv_le_advB`: step 1, `degree_bound_gen` at each `j ∈ Icc 24 J1` with `R := R j`, then
   `√(R_j H^j/j!) ≤ √(ρ_j H^j/j!) √(s + 1)` (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `H ≥ 0`); sum
   (`Finset.sum_le_sum`, `Finset.sum_mul`) and divide by `σ_f > 0` (`div_le_iff₀`). `N' ≥ 0` is not needed
   separately: if `J1 < 24` both sides are `0`; otherwise `hdec` at `j = 24` and any `χ` gives `0 ≤ N' σ_f`.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [Fintype Θ]

/-- `eθ` is monotone (pointwise domination implies domination of the averages). -/
private lemma pa_eθ_mono {f g : Θ → ℝ} (h : ∀ θ, f θ ≤ g θ) : eθ f ≤ eθ g := by
  unfold eθ
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun θ _ => h θ) (Nat.cast_nonneg _)

/-- `eθ` commutes with a finite sum of functions of `θ`. -/
private lemma pa_eθ_sum (s : Finset ℕ) (g : ℕ → Θ → ℝ) :
    eθ (fun θ => ∑ j ∈ s, g j θ) = ∑ j ∈ s, eθ (g j) := by
  unfold eθ
  rw [Finset.sum_comm, Finset.sum_div]

theorem eθ_shift_le_degParts (μ : Θ → ι → ℝ) (f : (ι → Bool) → ℝ) {j0 J1 : ℕ} (hj0 : 1 ≤ j0)
    (hFL : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = 0 ∨ (j0 ≤ S.card ∧ S.card ≤ J1)) :
    eθ (fun θ => |shift μ f θ|) ≤ ∑ j ∈ Icc j0 J1, eθ (fun θ => |degPart f j (μ θ)|) := by
  -- degree parts of degree `j ≥ 1` outside `[j0, J1]` vanish identically
  have hzero : ∀ j, 1 ≤ j → (j < j0 ∨ J1 < j) → ∀ y : ι → ℝ, degPart f j y = 0 := by
    intro j hj hjT y
    unfold degPart
    refine Finset.sum_eq_zero fun S hS => ?_
    have hcard : S.card = j := (Finset.mem_powersetCard.1 hS).2
    have hw : walsh f S = 0 := by
      by_contra hne
      rcases hFL S hne with h0 | ⟨h1, h2⟩
      · omega
      · omega
    rw [hw, zero_mul]
  -- the degree sum over `[1, |ι|]` equals the sum over `[j0, J1]`
  have hshift : ∀ θ, shift μ f θ = ∑ j ∈ Icc j0 J1, degPart f j (μ θ) := by
    intro θ
    rw [shift_eq_sum_degPart]
    have h1 : ∑ j ∈ Icc 1 (Fintype.card ι), degPart f j (μ θ)
        = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc j0 J1, degPart f j (μ θ) := by
      refine Finset.sum_subset subset_union_left fun j hj hn => ?_
      rcases Finset.mem_union.1 hj with h | h
      · exact absurd h hn
      · have hc : Fintype.card ι < j := by
          rw [Finset.mem_Icc] at h hn
          omega
        exact degPart_eq_zero_of_gt f hc _
    have h2 : ∑ j ∈ Icc j0 J1, degPart f j (μ θ)
        = ∑ j ∈ Icc 1 (Fintype.card ι) ∪ Icc j0 J1, degPart f j (μ θ) := by
      refine (Finset.sum_subset subset_union_right fun j hj hn => ?_)
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hj
      rw [Finset.mem_Icc] at hn
      exact hzero j (by omega) (by omega) (μ θ)
    exact h1.trans h2.symm
  calc eθ (fun θ => |shift μ f θ|)
      ≤ eθ (fun θ => ∑ j ∈ Icc j0 J1, |degPart f j (μ θ)|) :=
        pa_eθ_mono fun θ => by
          rw [hshift θ]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Icc j0 J1, eθ (fun θ => |degPart f j (μ θ)|) := pa_eθ_sum _ _

theorem l1Adv_le_advB (μ : Θ → ι → ℝ) {C0 H Dn : ℝ} (hC0 : 0 ≤ C0) (hH : 0 ≤ H) (hD : 0 < Dn)
    (hfr : ∀ k, 8 ≤ k → FrameBound μ k (C0 * H ^ k / Dn)) (f : (ι → Bool) → ℝ) (hσ : 0 < nullVar f)
    {J1 : ℕ} (hFL : ∀ S : Finset ι, walsh f S ≠ 0 → S.card = 0 ∨ (24 ≤ S.card ∧ S.card ≤ J1))
    (ρ : ℕ → ℝ) (R : ℕ → ℕ) {sz N : ℝ} (hsz : 0 ≤ sz) (hR : ∀ j ∈ Icc 24 J1, (R j : ℝ) ≤ ρ j * (sz + 1))
    (hdec : ∀ j ∈ Icc 24 J1, ∀ χ : ι → Fin j, ∃ (K : ℕ) (Ts : Fin K → (Fin j → ι) → ℝ)
        (A : Fin K → Finset (Fin j)),
        IsCutDecomp (R j) (colTensor f χ) Ts A ∧ ∑ k, tNorm (Ts k) ≤ N * Real.sqrt (nullVar f)) :
    l1Adv μ f ≤ advB C0 H Dn ρ J1 * N * Real.sqrt (sz + 1) := by
  have hσ' : 0 < Real.sqrt (nullVar f) := Real.sqrt_pos.2 hσ
  have hsz1 : 0 < sz + 1 := by linarith
  -- per-degree bound, with the size factor `√(sz+1)` pulled out of the cut ranks
  have hterm : ∀ j ∈ Icc 24 J1, eθ (fun θ => |degPart f j (μ θ)|) ≤
      Real.exp j * C0 * Real.sqrt (2 ^ j) * Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ)) / Dn
        * Real.sqrt (sz + 1) * (N * Real.sqrt (nullVar f)) := by
    intro j hj
    have hj24 : 24 ≤ j := (Finset.mem_Icc.1 hj).1
    -- `N √σ ≥ 0`: it dominates a sum of square roots (the cut norms)
    have hNσ : 0 ≤ N * Real.sqrt (nullVar f) := by
      obtain ⟨K, Ts, A, _, hnorm⟩ := hdec j hj (fun _ => ⟨0, by omega⟩)
      have hnn : 0 ≤ ∑ k, tNorm (Ts k) :=
        Finset.sum_nonneg fun k _ => by unfold tNorm; exact Real.sqrt_nonneg _
      linarith
    have hdeg := degree_bound_gen μ hC0 hH hD hfr f hj24 (R := R j) (N := N) (hdec j hj)
    have hρnn : 0 ≤ ρ j := by
      have h1 : (R j : ℝ) ≤ ρ j * (sz + 1) := hR j hj
      have h2 : (0 : ℝ) ≤ R j := Nat.cast_nonneg _
      by_contra hneg
      push_neg at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hsz1]
    have hpos : 0 ≤ ρ j * H ^ j / (j.factorial : ℝ) :=
      div_nonneg (mul_nonneg hρnn (pow_nonneg hH j)) (Nat.cast_nonneg _)
    have hkey : (R j : ℝ) * H ^ j / (j.factorial : ℝ)
        ≤ (ρ j * H ^ j / (j.factorial : ℝ)) * (sz + 1) := by
      have hfac : 0 ≤ H ^ j / (j.factorial : ℝ) := div_nonneg (pow_nonneg hH j) (Nat.cast_nonneg _)
      have h1 : (R j : ℝ) ≤ ρ j * (sz + 1) := hR j hj
      calc (R j : ℝ) * H ^ j / (j.factorial : ℝ)
          = (R j : ℝ) * (H ^ j / (j.factorial : ℝ)) := by ring
        _ ≤ (ρ j * (sz + 1)) * (H ^ j / (j.factorial : ℝ)) := mul_le_mul_of_nonneg_right h1 hfac
        _ = (ρ j * H ^ j / (j.factorial : ℝ)) * (sz + 1) := by ring
    have hsq : Real.sqrt (R j * H ^ j / (j.factorial : ℝ))
        ≤ Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ)) * Real.sqrt (sz + 1) := by
      rw [← Real.sqrt_mul hpos]
      exact Real.sqrt_le_sqrt hkey
    have hK : 0 ≤ Real.exp j * C0 * Real.sqrt (2 ^ j) / Dn :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hC0) (Real.sqrt_nonneg _)) hD.le
    calc eθ (fun θ => |degPart f j (μ θ)|)
        ≤ Real.exp j * (C0 * Real.sqrt (2 ^ j) * Real.sqrt (R j * H ^ j / (j.factorial : ℝ)) / Dn)
            * (N * Real.sqrt (nullVar f)) := hdeg
      _ = (Real.exp j * C0 * Real.sqrt (2 ^ j) / Dn) * Real.sqrt (R j * H ^ j / (j.factorial : ℝ))
            * (N * Real.sqrt (nullVar f)) := by ring
      _ ≤ (Real.exp j * C0 * Real.sqrt (2 ^ j) / Dn)
            * (Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ)) * Real.sqrt (sz + 1))
            * (N * Real.sqrt (nullVar f)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK) hNσ
      _ = Real.exp j * C0 * Real.sqrt (2 ^ j) * Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ)) / Dn
            * Real.sqrt (sz + 1) * (N * Real.sqrt (nullVar f)) := by ring
  have hS := eθ_shift_le_degParts μ f (j0 := 24) (J1 := J1) (by norm_num) hFL
  have hsum := Finset.sum_le_sum hterm
  have hadv : advB C0 H Dn ρ J1 * N * Real.sqrt (sz + 1) * Real.sqrt (nullVar f)
      = ∑ j ∈ Icc 24 J1, (Real.exp j * C0 * Real.sqrt (2 ^ j) * Real.sqrt (ρ j * H ^ j / (j.factorial : ℝ))
          / Dn * Real.sqrt (sz + 1) * (N * Real.sqrt (nullVar f))) := by
    unfold advB
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfin : eθ (fun θ => |shift μ f θ|) ≤ advB C0 H Dn ρ J1 * N * Real.sqrt (sz + 1) * Real.sqrt (nullVar f) := by
    rw [hadv]
    exact hS.trans hsum
  unfold l1Adv
  rw [div_le_iff₀ hσ']
  exact hfin

end GwExponent.Algebra
