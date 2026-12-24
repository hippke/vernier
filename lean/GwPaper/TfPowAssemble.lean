-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfPowSound
import GwPaper.TfTab0c0
import GwPaper.TfTab0c1
import GwPaper.TfTab0c2
import GwPaper.TfTab0c3
import GwPaper.TfTab0c4
import GwPaper.TfTab0c5
import GwPaper.TfTab0c6
import GwPaper.TfTab0c7
import GwPaper.TfTab0c8
import GwPaper.TfTab0c9
import GwPaper.TfTab0c10
import GwPaper.TfTab0c11
import GwPaper.TfTab0c12
import GwPaper.TfTab0c13
import GwPaper.TfTab0c14
import GwPaper.TfTab0c15
import GwPaper.TfTab0c16
import GwPaper.TfTab1c0
import GwPaper.TfTab1c1
import GwPaper.TfTab1c2
import GwPaper.TfTab1c3
import GwPaper.TfTab1c4
import GwPaper.TfTab1c5
import GwPaper.TfTab1c6
import GwPaper.TfTab1c7
import GwPaper.TfTab1c8
import GwPaper.TfTab1c9
import GwPaper.TfTab1c10
import GwPaper.TfTab1c11
import GwPaper.TfPowBlock0
import GwPaper.TfPowBlock1
import GwPaper.TfPowBlock2
import GwPaper.TfPowBlock3
import GwPaper.TfPowBlock4
import GwPaper.TfPowBlock5
import GwPaper.TfPowBlock6
import GwPaper.TfPowBlock7

/-!
# Tf package `TfPowAssemble` (the power hypothesis `hpow` of `tf_route` for the instance)

Statement: `9/10 ≤ Σ_{i<400} ofReal (1 - Σ_{k<2} betaLat 100 (dk) x_k L_k D (i/400) amp μ_k σ_k) / 400` at `D = 126.53`
(second design: executed σ = 0.3437 / 0.2557, `amp = tfAmp k = 1 + 1e-6`; the left Riemann sum of the certified power
over 400 orientation nodes with 100 offset atoms; checker value 0.9000205, margin 2.05e-5 (exact integers)),
in the syntactic form of `tf_route`'s `hpow` with `K = 1`, `n = 100`, `nc = 400`, `amp = tfAmp`.

Proof plan (~100 lines). (1) `htab0 : ∀ e ∈ tfTab0, ..` from the 17 chunk theorems `tf_tab0c*` (`tfTab0` is their `++`:
`List.mem_append`; `simp only [tfTab0, List.mem_append]` then `rcases`); `htab1` likewise (12 chunks). (2) For each
`i < 400`: `tf_node_sound htab0 htab1 i hi` (the cast `((400 : ℕ) : ℝ) = 400`: `simp`/`norm_num`).
(3) `Σ_i ofReal(1 - Σβ)/400 ≥ Σ_i ofReal(node_i/2^96)/400 = ofReal((Σ_i node_i)/2^96)/400` (`Finset.sum_le_sum`,
`ENNReal.sum_div`, `ENNReal.ofReal_sum_of_nonneg`, `Nat.cast_sum`). (4) `Σ_{i<400} node_i = Σ_{b<8} tfBlockSum (50 b) 50`
(`Finset.range_eq`/`Finset.sum_range_mul`-type regrouping, or `List.range` + `List.sum_append`) `≥ Σ_b tfBlockVal[b]`
(`tf_block0` .. `tf_block7`). (5) `10 · Σ_b tfBlockVal[b] ≥ 9 · 400 · 2^96` by `decide` (ℕ), so
`ofReal(Σ/2^96)/400 ≥ 9/10` (`ENNReal.ofReal_div_of_pos`, `ENNReal.le_div_iff_mul_le`, `ENNReal.ofReal_le_ofReal`).
-/

open Finset
open scoped ENNReal

namespace GwPaper.Ct

private theorem tfa_htab0 : ∀ e ∈ tfTab0, ncCdf (tfDk 0) ((e.1 : ℝ) / 2 ^ 20) (tfX 0) ≤ (e.2 : ℝ) / 2 ^ 64 := by
  intro e he
  simp only [tfTab0, List.mem_append] at he
  rcases he with ((((((((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he)
  · exact tf_tab0c0 e he
  · exact tf_tab0c1 e he
  · exact tf_tab0c2 e he
  · exact tf_tab0c3 e he
  · exact tf_tab0c4 e he
  · exact tf_tab0c5 e he
  · exact tf_tab0c6 e he
  · exact tf_tab0c7 e he
  · exact tf_tab0c8 e he
  · exact tf_tab0c9 e he
  · exact tf_tab0c10 e he
  · exact tf_tab0c11 e he
  · exact tf_tab0c12 e he
  · exact tf_tab0c13 e he
  · exact tf_tab0c14 e he
  · exact tf_tab0c15 e he
  · exact tf_tab0c16 e he

private theorem tfa_htab1 : ∀ e ∈ tfTab1, ncCdf (tfDk 1) ((e.1 : ℝ) / 2 ^ 20) (tfX 1) ≤ (e.2 : ℝ) / 2 ^ 64 := by
  intro e he
  simp only [tfTab1, List.mem_append] at he
  rcases he with (((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he)
  · exact tf_tab1c0 e he
  · exact tf_tab1c1 e he
  · exact tf_tab1c2 e he
  · exact tf_tab1c3 e he
  · exact tf_tab1c4 e he
  · exact tf_tab1c5 e he
  · exact tf_tab1c6 e he
  · exact tf_tab1c7 e he
  · exact tf_tab1c8 e he
  · exact tf_tab1c9 e he
  · exact tf_tab1c10 e he
  · exact tf_tab1c11 e he

private theorem tfa_blockSum_eq (n i0 : ℕ) :
    tfBlockSum i0 n = ∑ j ∈ range n, tfNodePow (i0 + j) := by
  unfold tfBlockSum
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

private theorem tfa_regroup (f : ℕ → ℕ) (m b : ℕ) :
    ∑ i ∈ range (m * b), f i = ∑ c ∈ range b, ∑ j ∈ range m, f (m * c + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := Finset.sum_range_add f (m * b) m
    have h2 := Finset.sum_range_succ (fun c => ∑ j ∈ range m, f (m * c + j)) b
    rw [Nat.mul_succ]
    omega

/-- Block sum as a constant function of the start index (kept opaque for the elaborator). -/
@[irreducible] private def tfaS (i : ℕ) : ℕ := tfBlockSum i 50

private theorem tfaS_eq (i : ℕ) : tfaS i = tfBlockSum i 50 := by
  unfold tfaS; rfl

private theorem tfa_agg (S : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 K : ℕ)
    (hK : K ≤ 10 * (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7))
    (h0 : v0 ≤ S 0) (h1 : v1 ≤ S 50) (h2 : v2 ≤ S 100) (h3 : v3 ≤ S 150) (h4 : v4 ≤ S 200)
    (h5 : v5 ≤ S 250) (h6 : v6 ≤ S 300) (h7 : v7 ≤ S 350) :
    K ≤ 10 * ∑ c ∈ range 8, S (50 * c) := by
  have e : ∑ c ∈ range 8, S (50 * c) = S 0 + S 50 + S 100 + S 150 + S 200 + S 250 + S 300 + S 350 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceMul]
  rw [e]
  omega

private theorem tfa_hv : 9 * 400 * 2 ^ 96 ≤ 10 * (tfBlockVal.getD 0 0 + tfBlockVal.getD 1 0 + tfBlockVal.getD 2 0
      + tfBlockVal.getD 3 0 + tfBlockVal.getD 4 0 + tfBlockVal.getD 5 0 + tfBlockVal.getD 6 0
      + tfBlockVal.getD 7 0) := by
  decide +kernel

private theorem tfa_nat :
    9 * 400 * 2 ^ 96 ≤ 10 * ∑ i ∈ range 400, tfNodePow i := by
  have h := tfa_regroup tfNodePow 50 8
  have e : (50 * 8 : ℕ) = 400 := by norm_num
  rw [e] at h
  have h' : ∑ i ∈ range 400, tfNodePow i = ∑ c ∈ range 8, tfaS (50 * c) := by
    rw [h]
    exact Finset.sum_congr rfl (fun c _ => (tfa_blockSum_eq 50 (50 * c)).symm.trans (tfaS_eq _).symm)
  have key := tfa_agg tfaS _ _ _ _ _ _ _ _ _ tfa_hv
    (by rw [tfaS_eq]; exact tf_block0) (by rw [tfaS_eq]; exact tf_block1)
    (by rw [tfaS_eq]; exact tf_block2) (by rw [tfaS_eq]; exact tf_block3)
    (by rw [tfaS_eq]; exact tf_block4) (by rw [tfaS_eq]; exact tf_block5)
    (by rw [tfaS_eq]; exact tf_block6) (by rw [tfaS_eq]; exact tf_block7)
  exact le_of_le_of_eq key (congrArg (10 * ·) h'.symm)

private theorem tfa_real (N : ℕ) (h : 9 * 400 * 2 ^ 96 ≤ 10 * N) :
    (9 / 10 : ℝ) * 400 ≤ (N : ℝ) / 2 ^ 96 := by
  rw [le_div_iff₀ (by positivity)]
  have h' : ((9 * 400 * 2 ^ 96 : ℕ) : ℝ) ≤ ((10 * N : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h'
  linarith

private theorem tfa_ennreal : (9 / 10 : ℝ≥0∞) * ((400 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((9 / 10 : ℝ) * 400) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem tf_hpow : (9 / 10 : ℝ≥0∞) ≤ ∑ i ∈ range 400, ENNReal.ofReal (1 - ∑ k ∈ range (1 + 1),
    betaLat 100 (tfDk k) (tfX k) (tfL k) tfDepth ((i : ℝ) / ((400 : ℕ) : ℝ)) (tfAmp k)
      (tfMu k) (tfSig k)) / ((400 : ℕ) : ℝ≥0∞) := by
  have hnode : ∀ i ∈ range 400, ENNReal.ofReal ((tfNodePow i : ℝ) / 2 ^ 96) / ((400 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (1 - ∑ k ∈ range (1 + 1),
        betaLat 100 (tfDk k) (tfX k) (tfL k) tfDepth ((i : ℝ) / ((400 : ℕ) : ℝ)) (tfAmp k)
          (tfMu k) (tfSig k)) / ((400 : ℕ) : ℝ≥0∞) := by
    intro i hi
    have h := tf_node_sound tfa_htab0 tfa_htab1 i (Finset.mem_range.mp hi)
    have e : ((400 : ℕ) : ℝ) = 400 := by norm_num
    rw [e]
    exact ENNReal.div_le_div_right h _
  refine le_trans ?_ (Finset.sum_le_sum hnode)
  rw [← ENNReal.sum_div, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
    ← Finset.sum_div, ← Nat.cast_sum]
  have h400 : ((400 : ℕ) : ℝ≥0∞) ≠ 0 := by norm_num
  have h400' : ((400 : ℕ) : ℝ≥0∞) ≠ ⊤ := by simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl h400) (Or.inl h400')]
  rw [tfa_ennreal]
  exact ENNReal.ofReal_le_ofReal (tfa_real _ tfa_nat)

end GwPaper.Ct
