-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.YxExplicit
import GwPaper.YxAsympErr
import GwPaper.YxAsympCost
import GwPaper.YxDepth
import GwPaper.YwMain

/-!
# Part Yx, headline theorems: the converse sign-bit transfer to the GW BOX prior, and the two-sided equivalence

Paper, Appendix C ("Unrestricted digital algorithms"): "... so for unrestricted digital algorithms the question is
EQUIVALENT, up to polylogarithmic factors, to whether an average-case Boolean chirp problem on `2n = D^{6+o(1)}` bits
admits an `O(n^{2-ε})`-time algorithm." Part Yw proved the direction GW (box prior) -> Boolean (lattice prior) and the
converse only for the GW LATTICE prior (`yw_main_equiv` (iii)); this part completes the converse for the GW BOX prior
(fixed physical box `physBox` in span-`m` units, `yw_main_dictionary`); see
the design notes of part Yx. Cost model as in Yw: randomized Boolean circuits.
No named hypotheses.

Construction (`YxDefs`): read the sign bits; THIN them into `K = S³ R` copies (each sign goes to one uniformly chosen
copy, the other copies get fair coins; `q` index bits, `K ≤ 2^q`); rotate copy `k` in the sign domain by the guessed
label offset of its block (`S³` guesses on the grid of spacing `1/S`); run `Bc` on every copy; accept iff some block has
at least `T` accepting copies.

1. `yx_main_box_explicit`: explicit, every `m`, every Boolean test `Bc`: size `≤ yxCost`, null acceptance EXACTLY the
   threshold-OR on independent coins with `Bc`'s null acceptance `α₀` (at most `S³ R/(4(T - Rα₀)²)`), and box-prior
   acceptance at Gaussian amplitude `√π 2^q h` at least `(Δ/2)(1 - R/(4(Rτ-T)²)) - yxErr`, `Δ` = lattice gap of `Bc` at
   sign amplitude `h`.
2. `yx_main_converse_box` (asymptotic): for `a > 1/2`, a gap floor `Δ₀ ∈ (0,1]` and `ε > 0` there is `C` such that for
   all large `D` on the critical family `m = ⌈τ₀ D² log D⌉`: there are `q` with `2^q ≤ C (log n)^{6a}` and the depth
   `D' = yxDepth ∈ [D^{1-ε}, D]` (with `gwAmp m D' κ = √π 2^q (log n)^a`) such that every Boolean test circuit with lattice
   gap `Δ ≥ Δ₀` at `h = (log n)^a` gives a digital GW test circuit (any format `b`) with at most
   `2^q (|Bc| + 32 n log n)` gates, null acceptance `≤ ε` and BOX-prior acceptance `≥ Δ/2 - ε` at depth `D'`.
3. `yx_main_equiv_box`: `yw_main_equiv` (i), (ii) together with 2: the two-sided statement of the paper sentence for the
   GW box prior.

Proof plan. 1: `yx_bool_to_gw_box`. 2: put `ε₁ = min ε 1`, `C = 52 · 6⁶/(ε₁ Δ₀⁸)`; `yx_depth` (with `C`, `ε`) and
`yw_crit_asymp` (with `ε`; `critM τ₀ D ≥ τ₀ D² log D → ∞`, so `m` exceeds the thresholds `M` of `yx_asymp_err`,
`yx_asymp_cost` (both with `ε₁`) for large `D`). Take `S = yxS Δ₀ a m`, `R = yxRr Δ₀ ε₁ S`, `q = yxQ S R`, `r = ywR m`,
`h = yoH a m`. For `Bc` with gap `Δ ≥ Δ₀` and null acceptance `α₀`: `T = ⌈R (α₀ + Δ₀/8)⌉₊`, `τ = α₀ + 3Δ₀/8`. Then
(`yx_par_basic`, `yx_par_label`, `yx_par_q`): `τ ≤ α₀ + Δ/2 - yoLabelErr h (1/S)`; `R α₀ < T ≤ R(α₀ + Δ₀/8) + 1`;
`T ≤ R + 1` (`α₀ + Δ₀/8 ≤ α₀ + Δ = boolAlt ≤ 1`); `Rτ - T ≥ RΔ₀/4 - 1 ≥ RΔ₀/8` and `T - Rα₀ ≥ RΔ₀/8`, so both
Chebyshev terms are `≤ 16/(RΔ₀²) ≤ ε₁/S³` (`16 S³ ≤ ε₁ Δ₀² R`), the null bound is `≤ S³ · ε₁/S³ ≤ ε`, and the power is
`≥ (Δ/2)(1 - ε₁) - ε₁/2 ≥ Δ/2 - ε` (`Δ ≤ 1`). `A = yxTest m b q S R T r Bc`; amplitude `√π 2^q h = gwAmp m D' κ`
(`yx_depth`); size by `yx_asymp_cost`. 3: `yw_main_equiv` and 2 with `D₀ = max` of the two thresholds.
-/

open MeasureTheory ProbabilityTheory GwExponent.Streaming GwExponent.Algebra Filter

namespace GwPaper.Yw

private lemma yxm_expect_mem {m : ℕ} (a : CIdx m → ℝ) (ha : ∀ j, |a j| ≤ 1 / 2) (f : (CIdx m → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ expect (prodLaw a) f ∧ expect (prodLaw a) f ≤ 1 := by
  have hpos : ∀ x, 0 < prodLaw a x := fun x =>
    yo_prodLaw_pos a (fun j => lt_of_le_of_lt (ha j) (by norm_num)) x
  unfold expect
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hpos x).le (hf x).1
  · calc ∑ x, prodLaw a x * f x ≤ ∑ x, prodLaw a x :=
          Finset.sum_le_sum fun x _ => by nlinarith [hpos x, (hf x).2]
      _ = 1 := yo_prodLaw_sum a

private lemma yxm_alt {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (h0 : 0 ≤ h) (hh : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2)
    (B : RCirc) : boolAlt m h B ≤ 1 ∧ 0 ≤ boolNull (m := m) B := by
  have hf01 : ∀ w : CIdx m → Bool, 0 ≤ accR B (bBits w) ∧ accR B (bBits w) ≤ 1 := fun w => yw_accR_mem B _
  constructor
  · have : Nonempty (Label m) := ⟨(⟨0, hm⟩, ⟨0, by positivity⟩, ⟨0, by positivity⟩)⟩
    have hN : (0 : ℝ) < Fintype.card (Label m) := by exact_mod_cast Fintype.card_pos
    unfold boolAlt mixExpect
    rw [div_le_one hN]
    calc ∑ θ, expect (prodLaw (chirpMean m h θ)) (fun x => accR B (bBits x))
        ≤ ∑ θ : Label m, (1 : ℝ) := Finset.sum_le_sum fun θ _ =>
          (yxm_expect_mem _ (fun j => yo_chirp_abs_le_half m h0 hh θ j) _ hf01).2
      _ = _ := by simp
  · have := (yxm_expect_mem (m := m) (fun _ => (0 : ℝ)) (fun j => by simp) _ hf01).1
    exact this

private lemma yxm_cheb {R S : ℕ} {Δ₀ ε d : ℝ} (hS : 1 ≤ S) (hΔ0 : 0 < Δ₀) (hε : 0 < ε)
    (hR : 8 ≤ (R : ℝ) * Δ₀) (hSR : 16 * (S : ℝ) ^ 3 ≤ ε * Δ₀ ^ 2 * R) (hd : (R : ℝ) * Δ₀ / 8 ≤ d) :
    yxCheb R d ≤ ε / (S : ℝ) ^ 3 := by
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hS3 : (0 : ℝ) < (S : ℝ) ^ 3 := by positivity
  have hRpos : (0 : ℝ) < R := by
    by_contra hcon
    have : (R : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
    rw [this] at hR; linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  unfold yxCheb
  rw [div_le_div_iff₀ (by positivity) hS3]
  have hd2 : ((R : ℝ) * Δ₀ / 8) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have h3 : (R : ℝ) * (S : ℝ) ^ 3 ≤ ε * (R : ℝ) * (R : ℝ) * Δ₀ ^ 2 / 16 := by
    have : (R : ℝ) * (16 * (S : ℝ) ^ 3) ≤ (R : ℝ) * (ε * Δ₀ ^ 2 * R) :=
      mul_le_mul_of_nonneg_left hSR hRpos.le
    nlinarith
  have h4 : ε * (R : ℝ) * (R : ℝ) * Δ₀ ^ 2 / 16 ≤ ε * (4 * d ^ 2) := by
    have : ε * (((R : ℝ) * Δ₀ / 8) ^ 2 * 4) ≤ ε * (4 * d ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    nlinarith
  linarith

theorem yx_main_box_explicit (m b q S R T r : ℕ) (hm : 1 ≤ m) (hS : 1 ≤ S) (hK : S ^ 3 * R ≤ 2 ^ q) {h : ℝ}
    (h0 : 0 ≤ h) (hh : Real.sqrt 2 * 2 ^ q * h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2) (Bc : RCirc)
    (hB : Bc.N = 2 * m ^ 3) :
    (yxTest m b q S R T r Bc).N = (b + 1) * (2 * m ^ 3) ∧
      (yxTest m b q S R T r Bc).C.size ≤ yxCost m q S R T r Bc.C.size ∧
      dNull m b (yxTest m b q S R T r Bc) =
        combAcc (K := S ^ 3 * R) (thrOr (S ^ 3) R T) (fun _ => boolNull (m := m) Bc) ∧
      ((R : ℝ) * boolNull (m := m) Bc < T →
        dNull m b (yxTest m b q S R T r Bc) ≤ (S : ℝ) ^ 3 * yxCheb R (T - R * boolNull (m := m) Bc)) ∧
      (∀ τ : ℝ, 0 < boolAlt m h Bc - boolNull (m := m) Bc →
        τ ≤ boolNull (m := m) Bc + (boolAlt m h Bc - boolNull (m := m) Bc) / 2 - yoLabelErr h (1 / (S : ℝ)) →
        (T : ℝ) < R * τ → yxCheb R (R * τ - T) ≤ 1 →
        (boolAlt m h Bc - boolNull (m := m) Bc) / 2 * (1 - yxCheb R (R * τ - T)) - yxErr m q S R r h ≤
          dAltBox m b (Real.sqrt Real.pi * 2 ^ q * h) (yxTest m b q S R T r Bc)) := by
  exact yx_bool_to_gw_box m b q S R T r hm hS hK h0 hh Bc hB

theorem yx_main_converse_box {τ₀ κ a Δ₀ ε : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) (ha : 1 / 2 < a) (hΔ0 : 0 < Δ₀)
    (hΔ1 : Δ₀ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∃ q : ℕ, (2 : ℝ) ^ q ≤ C * Real.log ((critM τ₀ D : ℝ) ^ 3) ^ (6 * a) ∧
        gwAmp (critM τ₀ D) (yxDepth κ a q (critM τ₀ D)) κ = Real.sqrt Real.pi * 2 ^ q * yoH a (critM τ₀ D) ∧
        D ^ (1 - ε) ≤ yxDepth κ a q (critM τ₀ D) ∧ yxDepth κ a q (critM τ₀ D) ≤ D ∧
        ∀ (b : ℕ) (Bc : RCirc), Bc.N = 2 * critM τ₀ D ^ 3 →
          Δ₀ ≤ boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc - boolNull (m := critM τ₀ D) Bc →
          ∃ A : RCirc, A.N = (b + 1) * (2 * critM τ₀ D ^ 3) ∧
            (A.C.size : ℝ) ≤ 2 ^ q * ((Bc.C.size : ℝ) +
              32 * (critM τ₀ D : ℝ) ^ 3 * Real.log ((critM τ₀ D : ℝ) ^ 3)) ∧
            dNull (critM τ₀ D) b A ≤ ε ∧
            (boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc - boolNull (m := critM τ₀ D) Bc) / 2 - ε ≤
              dAltBox (critM τ₀ D) b (gwAmp (critM τ₀ D) (yxDepth κ a q (critM τ₀ D)) κ) A := by
  set ε₁ : ℝ := min ε 1 with hε₁
  have hε₁pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set C : ℝ := 52 * 6 ^ 6 / (ε₁ * Δ₀ ^ 8) with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨D1, hD1, hdep⟩ := yx_depth hτ hκ ha hε hCpos
  obtain ⟨D2, hD2, hcrit⟩ := yw_crit_asymp hτ hκ hε
  obtain ⟨M1, hM1⟩ := yx_asymp_err (a := a) (by linarith) hΔ0 hΔ1 hε₁pos hε₁1
  obtain ⟨M2, hM2⟩ := yx_asymp_cost (a := a) (by linarith) hΔ0 hΔ1 hε₁pos hε₁1
  refine ⟨C, hCpos, max (max D1 D2) (max (max (M1 : ℝ) (M2 : ℝ)) 1), ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (le_max_right _ _)
  intro D hD
  have hDD1 : D1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hDD2 : D2 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hDM1 : (M1 : ℝ) ≤ D :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hDM2 : (M2 : ℝ) ≤ D :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hD
  have hD1' : (1 : ℝ) ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨hm1, hD6, -, -, -⟩ := hcrit D hDD2
  set m := critM τ₀ D with hmdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hD2m : D ^ 2 ≤ (m : ℝ) := by
    by_contra hcon
    rw [not_le] at hcon
    have : (m : ℝ) ^ 3 < (D ^ 2) ^ 3 := pow_lt_pow_left₀ hcon hmpos.le (by norm_num)
    have e : (D ^ 2) ^ 3 = D ^ 6 := by ring
    linarith
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hMm1 : M1 ≤ m := by
    have : (M1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hMm2 : M2 ≤ m := by
    have : (M2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨hh1, hq, hamp, hRn, herr⟩ := hM1 m hMm1
  have hcost := hM2 m hMm2
  obtain ⟨hS1, hR1, hR8, hSR⟩ := yx_par_basic (a := a) (by linarith) hΔ0 hΔ1 hε₁pos hε₁1 m
  set S := yxS Δ₀ a m with hSdef
  set R := yxRr Δ₀ ε₁ S with hRdef
  set q := yxQ S R with hqdef
  obtain ⟨hKq, -⟩ := yx_par_q S R hS1 hR1
  have hlab := yx_par_label (a := a) (by linarith) hΔ0 hΔ1 m
  obtain ⟨hGw, hlow, hup⟩ := hdep D hDD1 q hq
  refine ⟨q, hq, hGw, hlow, hup, ?_⟩
  intro b Bc hBN hgap
  set h : ℝ := yoH a m with hhdef
  have h0 : 0 ≤ h := by linarith
  have hh' : h ≤ Real.sqrt ((m : ℝ) ^ 3) / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 * 2 ^ q := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  obtain ⟨hAlt1, hα0⟩ := yxm_alt hm1 h0 hh' Bc
  set α₀ : ℝ := boolNull (m := m) Bc with hα
  set Δ : ℝ := boolAlt m h Bc - α₀ with hΔdef
  have hΔ1' : Δ ≤ 1 := by linarith
  have hRΔ : 8 ≤ (R : ℝ) * Δ₀ := hR8
  set T : ℕ := ⌈(R : ℝ) * (α₀ + Δ₀ / 8)⌉₊ with hT
  have hTlo : (R : ℝ) * (α₀ + Δ₀ / 8) ≤ T := Nat.le_ceil _
  have hThi : (T : ℝ) < (R : ℝ) * (α₀ + Δ₀ / 8) + 1 := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hTR : T ≤ R + 1 := by
    have : T ≤ R := by
      rw [hT]
      apply Nat.ceil_le.mpr
      have h8 : α₀ + Δ₀ / 8 ≤ 1 := by linarith
      calc (R : ℝ) * (α₀ + Δ₀ / 8) ≤ (R : ℝ) * 1 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
        _ = R := mul_one _
    omega
  set τ : ℝ := α₀ + 3 * Δ₀ / 8 with hτdef
  have hd : (R : ℝ) * Δ₀ / 8 ≤ (R : ℝ) * τ - T := by
    have : (R : ℝ) * τ = (R : ℝ) * (α₀ + Δ₀ / 8) + (R : ℝ) * Δ₀ / 4 := by rw [hτdef]; ring
    linarith
  have hdn : (R : ℝ) * Δ₀ / 8 ≤ (T : ℝ) - R * α₀ := by
    have : (R : ℝ) * (α₀ + Δ₀ / 8) = (R : ℝ) * α₀ + (R : ℝ) * Δ₀ / 8 := by ring
    linarith
  have hc := yxm_cheb hS1 hΔ0 hε₁pos hR8 hSR hd
  have hcn := yxm_cheb hS1 hΔ0 hε₁pos hR8 hSR hdn
  have hS1' : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hS3 : (1 : ℝ) ≤ (S : ℝ) ^ 3 := one_le_pow₀ hS1'
  have hS3pos : (0 : ℝ) < (S : ℝ) ^ 3 := by linarith
  have hcle : yxCheb R ((R : ℝ) * τ - T) ≤ ε₁ := by
    exact le_trans hc (div_le_self hε₁pos.le hS3)
  have hc1 : yxCheb R ((R : ℝ) * τ - T) ≤ 1 := by linarith
  have hc0 : 0 ≤ yxCheb R ((R : ℝ) * τ - T) := by unfold yxCheb; positivity
  obtain ⟨hN, hsz, -, hnullb, hpow⟩ :=
    yx_main_box_explicit m b q S R T (ywR m) hm1 hS1 hKq h0 hamp Bc hBN
  have hTlt : (R : ℝ) * α₀ < T := by
    have : (1 : ℝ) ≤ (R : ℝ) * Δ₀ / 8 := by linarith
    linarith
  refine ⟨yxTest m b q S R T (ywR m) Bc, hN, ?_, ?_, ?_⟩
  · exact le_trans (Nat.cast_le.mpr hsz) (hcost T Bc.C.size hTR)
  · have h1 := hnullb hTlt
    have h2 : (S : ℝ) ^ 3 * yxCheb R ((T : ℝ) - R * α₀) ≤ ε₁ := by
      calc (S : ℝ) ^ 3 * yxCheb R ((T : ℝ) - R * α₀) ≤ (S : ℝ) ^ 3 * (ε₁ / (S : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hcn hS3pos.le
        _ = ε₁ := by field_simp
    linarith
  · have hΔpos : 0 < Δ := by linarith
    have hτle : τ ≤ α₀ + Δ / 2 - yoLabelErr h (1 / (S : ℝ)) := by
      have : yoLabelErr h (1 / (S : ℝ)) ≤ Δ₀ / 8 := hlab
      rw [hτdef]; linarith
    have hTτ : (T : ℝ) < R * τ := by
      have : (1 : ℝ) ≤ (R : ℝ) * Δ₀ / 8 := by linarith
      linarith
    have := hpow τ hΔpos hτle hTτ hc1
    rw [hGw]
    have hΔc : Δ * yxCheb R ((R : ℝ) * τ - T) ≤ ε₁ :=
      calc Δ * yxCheb R ((R : ℝ) * τ - T) ≤ 1 * yxCheb R ((R : ℝ) * τ - T) :=
            mul_le_mul_of_nonneg_right hΔ1' hc0
        _ ≤ ε₁ := by linarith
    have hE : yxErr m q S R (ywR m) h ≤ ε₁ / 2 := herr
    have e1 : Δ / 2 * (1 - yxCheb R ((R : ℝ) * τ - T)) = Δ / 2 - Δ * yxCheb R ((R : ℝ) * τ - T) / 2 := by ring
    linarith

theorem yx_main_equiv_box {τ₀ κ a ε Δ₀ : ℝ} (hτ : 0 < τ₀) (hκ : 0 < κ) (ha : 1 / 2 < a) (hε : 0 < ε)
    (hΔ0 : 0 < Δ₀) (hΔ1 : Δ₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      1 ≤ critM τ₀ D ∧
      D ^ 6 ≤ ((critM τ₀ D : ℝ) ^ 3) ∧ ((critM τ₀ D : ℝ) ^ 3) ≤ D ^ (6 + ε) ∧
      -- GW box prior -> Boolean lattice prior (Yw), same depth `D`, exact null
      (∀ (b : ℕ) (A : RCirc), A.N = (b + 1) * (2 * critM τ₀ D ^ 3) →
        ∃ Bc : RCirc, Bc.N = 2 * critM τ₀ D ^ 3 ∧
          (Bc.C.size : ℝ) ≤ A.C.size + 32 * (critM τ₀ D : ℝ) ^ 3 * Real.log ((critM τ₀ D : ℝ) ^ 3) ^ 5 ∧
          boolNull (m := critM τ₀ D) Bc = dNull (critM τ₀ D) b A ∧
          dAltBox (critM τ₀ D) b (gwAmp (critM τ₀ D) D κ) A - ε ≤
            boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc) ∧
      -- Boolean lattice prior -> GW box prior (Yx), depth `D' ∈ [D^{1-ε}, D]`
      (∃ q : ℕ, (2 : ℝ) ^ q ≤ C * Real.log ((critM τ₀ D : ℝ) ^ 3) ^ (6 * a) ∧
        D ^ (1 - ε) ≤ yxDepth κ a q (critM τ₀ D) ∧ yxDepth κ a q (critM τ₀ D) ≤ D ∧
        ∀ (b : ℕ) (Bc : RCirc), Bc.N = 2 * critM τ₀ D ^ 3 →
          Δ₀ ≤ boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc - boolNull (m := critM τ₀ D) Bc →
          ∃ A : RCirc, A.N = (b + 1) * (2 * critM τ₀ D ^ 3) ∧
            (A.C.size : ℝ) ≤ 2 ^ q * ((Bc.C.size : ℝ) +
              32 * (critM τ₀ D : ℝ) ^ 3 * Real.log ((critM τ₀ D : ℝ) ^ 3)) ∧
            dNull (critM τ₀ D) b A ≤ ε ∧
            (boolAlt (critM τ₀ D) (yoH a (critM τ₀ D)) Bc - boolNull (m := critM τ₀ D) Bc) / 2 - ε ≤
              dAltBox (critM τ₀ D) b (gwAmp (critM τ₀ D) (yxDepth κ a q (critM τ₀ D)) κ) A) := by
  obtain ⟨C, hC, D₁, hD₁, h1⟩ := yx_main_converse_box (κ := κ) hτ hκ ha hΔ0 hΔ1 hε
  obtain ⟨D₂, hD₂, h2⟩ := yw_main_equiv hτ hκ ha hε
  refine ⟨C, hC, max D₁ D₂, le_trans hD₁ (le_max_left _ _), ?_⟩
  intro D hD
  obtain ⟨hm, h6, h6ε, hi, -, -, -⟩ := h2 D (le_trans (le_max_right _ _) hD)
  obtain ⟨q, hq, -, hl, hu, hall⟩ := h1 D (le_trans (le_max_left _ _) hD)
  exact ⟨hm, h6, h6ε, hi, q, hq, hl, hu, hall⟩

end GwPaper.Yw
