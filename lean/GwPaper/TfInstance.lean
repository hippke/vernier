-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TfMain
import GwPaper.TfInstDet
import GwPaper.TfInstPad
import GwPaper.TfInstCount
import GwPaper.TfLeafCount
import GwPaper.TfInstWin
import GwPaper.TfInstChild
import GwPaper.TfInstSlab
import GwPaper.TfLeafSize
import GwPaper.TfLeafSig
import GwPaper.TfLeafCost
import GwPaper.TfPowAssemble

/-!
# Tf: the atlas certificate `smb-b2500_It_1Ct_wopt` end to end, SECOND design (headline `tf_b2500`) — package

Atlas row `smb-b2500_It_1Ct_wopt`:
two stages with A3* banks over the box f ∈ [20, 1500] Hz, fd ∈ [-1500/τ, 0], fdd ∈ [0, 5·1500/τ²] (τ = 10414008000 s);
stage 0 semicoherent INCOH_DIRECT (9 segments of 27.4 d, dof 36, threshold 85.471065), stage 1 coherent COH_SEGCOMB
`rec` (53 segments of 6.84 d, dof 4, threshold 130.8555...), children by the outer Minkowski ellipsoid with
`m_max = 4290`; the row certifies `D_P = 133.70`, `α = 0.01`, `p_det = 0.9`.

Second design (every hypothesis true for the CURRENT executor, as read):
* segment phase errors from the EXECUTED spectra: `P = 4` bins with nearest-bin reads, executed fd-column spacing
  (`y = 2` coarse, `1` fine), and the fdd residual against the spectra's single fdd column at the tile centre
  `fdd_c = tfO 2`; the residual is small only near `fdd_c`, so the power claim is for the sources of the slab
  `tfBoxZ` (`|fdd - fdd_c| ≤ 3.3e-20`, 0.095 % of the fdd range), whose rule templates lie in the template slab
  (`|fdd - fdd_c| ≤ 3.7e-20`, `tf_slab`), where `z ≤ 1 / 0.02`; `σ_k = sigmaE 4 y_k z_k ≤ 0.3437 / 0.2557`;
* the executor's shift law (uniform on the cube `[0,2)³`), tails at the guarded thresholds `x (1 - 1.5e-6)` and misses
  at `x` (the executed threshold lies in between), bank counts rounded up from the exact packing bounds;
* depth `126.53` (the largest two-decimal depth the power checker certifies with these σ; exact Lean law 126.59).

`tf_b2500`: size `≤ 1/100` for every shift value, power `≥ 9/10` at depth `126.53` for every source of the slab
`tfBoxZ` (over data and shifts, averaged over `c = |cos ι|` uniform on [0,1]), expected H0 cost `≤ C_incl =
1.3453455701245933e24`. Every number is proved (packages `TfLeaf*`, `TfTab*`, `TfPowBlock*`). Visible hypotheses:
* MODEL. `hnull`: under H0 every bank statistic is central chi-square with the stage dof. `hsig`: under source `θ`
  at orientation `c ∈ [0,1]`, the statistic of every bank template `v` of the template slab is non-central chi-square
  with non-centrality at least `ρ²(L_k) × retained power` of its phase error `2π · cubicPhase(θ - v) + Z k θ v`
  (signal model `ρ² = 0.24 g(c) L / D²`, paper, exact timing). `hZ`: R5 Lemma S2 for the executed spectra:
  the segment phase error `Z` of a template of the template slab has mean square `≤ amp · sigmaE(4, y_k, z_k)²`.
  `hgen`: the generators realise the covering mismatch `μ_k` for the sample phase metric with amplification
  `amp = 1 + 1e-6` (for the certificate's gapless uniform sample model: see the design notes of part Tf, "hgen").
* EXECUTOR. `hshift`: shifts uniform on `[0,2)³`. `hB`, `hBlat`: banks lie in finite sets of lattice points of the
  executor's padded box regions; `hBfull`: banks contain every lattice point of the box enlarged by `toSupp` of the
  generator rows (inside the R2 pad). `hchild`: the child map of a stage-0 template contains every stage-1 bank template
  in the window `tfWin`; `hcard`: at most 4290 children (`tf_child_count`: jointly satisfiable). `hPx`: the executed
  threshold lies between the tail and the miss threshold.
* MEASURABILITY side conditions as in `GwReach.design_guarantee` (`hSm`, `hEm`, `hSvm`, `hmissm`) and the choice of
  rule cell `F` (any measurable fundamental cell between the open and closed truncated octahedron, `tb_exists_fundCell`).

Proof plan (~200 lines). Apply `tf_route` with `K = 1`, `Box = tfBoxZ`, `Pθ`, `A = tfA`, `hA = tf_det_ne`,
`O = fun _ => tfO`, `F`, `sh`, `hshift` (as given: the cube law), `B`, `NB k = tfNB k`, `W = fun _ => tfWin`,
`mch = tfMch`, `dk = tfDk`, `xt = tfXt`, `x = tfX`, `L = tfL`, `amp = tfAmp`, `μ = tfMu`, `σ = tfSig`, `D = tfDepth`,
`Z' k θ u := Z k θ (ruleT (tfA k) tfO hF (sh k u) θ)` (same for `cZ`), `α = 1/100`, `n = 100`, `nc = 400`,
`π0 = 9/10`, `c0 = tfC0`, `a = tfRate`, `b = 0`, `E = tfTwo (tfNB 0) (4290 * Sv 0)`,
`Sv = tfTwo (tfNB 0 * ofReal (66521/10^10)) (1/100)`, `C = tfCost`. Discharges:
- `hNB`: `tf_card_le (tfA k) (tf_det_ne k) tfO (sh k u) tfLo tfHi (tfPadO k) .. (B k u) (hBlat k hk u) (tfNB k)
  (tf_count_leaf0/1)` (`k ≤ 1`: `interval_cases k`); `hbank`: `tf_hbank_pad P k (tfA k) (tf_det_ne k) tfO hF hFsub
  (sh k) tfLo tfHi (hBfull k hk) θ (θ ∈ tfBoxZ ⇒ θ ∈ tfBox)`; `hW`: `k = 0`, `tf_hW F hFsub`; `hchild`, `hcard`:
  given (`k = 0`); `hnull`, `hSm`, `hEm`, `hSvm`, `hmissm`, `hshift`, `hgen`: given (`tfAmp k` literally);
  `hPx`: given.
- `hZ`: at `v = ruleT (tfA k) tfO hF (sh k u) θ`, which is in the template slab by `tf_slab F hF hFsub k hk θ θ.2`;
  then `sigmaE 4 (tfY k) (tfZ k) ≤ tfSig k` (`tf_sig_leaf`), `sigmaE ≥ 0` (`Real.sqrt_nonneg`), `pow_le_pow_left`,
  `mul_le_mul_of_nonneg_left` (`tfAmp k ≥ 0`).
- `hsig`: from `hsig` at the same `v`, which is in `P.bank k (u, n) ⊆ B k u` (`hbank` above, `hB`) and in the slab.
- `hα`: `tf_size_leaf` (`tfXt 1 = x_1 (1 - 15/10^7)` by `norm_num [tfXt, tfX, tfTwo]`; `ENNReal.ofReal_mul`, the cast
  of `tfNB 1`); `hpow`: `tf_hpow`; `hE0`: `le_rfl`; `hSv`: `k = 0`: `Or.inl` with `tf_tail0_leaf`
  (`ENNReal.ofReal_le_ofReal`, `mul_le_mul_left'`); `k = 1`: `Or.inl` with `tf_size_leaf`; `hEs`: `k = 0`: `le_rfl`
  (`tfMch 0 = 4290`); `hC`: `tf_cost_leaf` through `ENNReal.ofReal` sums (`ENNReal.ofReal_add`, `ENNReal.ofReal_mul`,
  `Finset.sum_range_succ`, `b = 0`).
- positivity side conditions (`hdk`, `hxt`, `hx`, `hL`, `hamp`, `hμ`, `hσ`, `hn`, `hnc`): `norm_num [tfDk, tfX, tfXt, ..]`
  after `unfold tfTwo; split_ifs`.
-/

open MeasureTheory Real Finset PruneTree GwReach Matrix
open scoped ENNReal NNReal

namespace GwPaper.Ct

open Classical in
/-- **Headline (Tf): the atlas certificate `smb-b2500_It_1Ct_wopt` end to end, with the executor's real grids.**
Size `≤ 0.01` for every shift value, power `≥ 0.9` at depth `126.53` for every source of the fdd slab `tfBoxZ`
(the executor's segment spectra have one fdd column at the tile centre), expected H0 cost `≤ 1.3453455701245933e24`;
all numbers proved, the model and executor properties visible hypotheses. -/
theorem tf_b2500 {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]
    (P : RSearch (U × N) (Fin 3 → ℝ)) (ν : Measure U) [IsProbabilityMeasure ν]
    (P0 : Measure N) [IsProbabilityMeasure P0]
    (Pθ : tfBoxZ → ℝ → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    -- rule cell (a mathematical device: any measurable fundamental cell between the open and closed octahedron)
    (F : Set (Fin 3 → ℝ)) (hF : IsFundCell bccHom F) (hFm : MeasurableSet F) (hFsub : F ⊆ truncOct)
    (hFsup : truncOctOpen ⊆ F)
    -- executor: shifts (uniform on [0,2)³ per stage)
    (sh : ℕ → U → Fin 3 → ℝ) (hsh : ∀ k, Measurable (sh k))
    (hshift : ∀ k ≤ 1, ν.map (sh k) = cellUnif volume tbCube)
    -- executor: banks are lattice points of the padded box regions
    (B : ℕ → U → Finset (Fin 3 → ℝ)) (hB : ∀ k u n, P.bank k (u, n) ⊆ B k u)
    (hBlat : ∀ k ≤ 1, ∀ u, ∀ v ∈ B k u, ∃ j : Fin 3 → ℤ, v = tfO + tfA k *ᵥ (bccHom j + sh k u) ∧
      ∀ d, v d ∈ Set.Icc (tfLo d - tfPadO k d) (tfHi d + tfPadO k d))
    (hBfull : ∀ k ≤ 1, ∀ u n (j : Fin 3 → ℤ),
      (∀ d, (tfO + tfA k *ᵥ (bccHom j + sh k u)) d ∈
        Set.Icc (tfLo d - toSupp (fun e => tfA k d e)) (tfHi d + toSupp (fun e => tfA k d e))) →
      tfO + tfA k *ᵥ (bccHom j + sh k u) ∈ P.bank k (u, n))
    -- executor: children
    (hchild : ∀ u n, ∀ p ∈ P.bank 0 (u, n), ∀ q ∈ P.bank 1 (u, n), q - p ∈ tfWin → q ∈ P.ch 0 (u, n) p)
    (hcard : ∀ u n, ∀ p ∈ P.bank 0 (u, n), (P.ch 0 (u, n) p).card ≤ 4290)
    -- statistics: executed thresholds between the tail and the miss thresholds; the null model
    (hPx : ∀ k, tfXt k ≤ P.x k ∧ P.x k ≤ tfX k)
    (hnull : ∀ k ≤ 1, ∀ u, ∀ v ∈ B k u, P0.map (fun n => P.S k v (u, n)) = GwQ1.chi2 (tfDk k - 1))
    -- signal model: phase samples, generator scaling, segment errors, non-centrality
    {γs ιs : Type*} (G : ℕ → Finset γs) (sg : ℕ → γs → Finset ιs) (vw : ℕ → γs → ℝ)
    (ww : ℕ → γs → ιs → ℝ) (hw : ∀ k ≤ 1, IsWeights (G k) (sg k) (vw k) (ww k)) (tm : ℕ → γs → ιs → ℝ)
    (hgen : ∀ k ≤ 1, ∀ y, qform (phaseMetric (G k) (sg k) (vw k) (ww k) (tm k)) (tfA k *ᵥ y) ≤
      tfAmp k * (4 * tfMu k / 5 * sqn y))
    (Z : ℕ → tfBoxZ → (Fin 3 → ℝ) → γs → ιs → ℝ) (cZ : ℕ → tfBoxZ → (Fin 3 → ℝ) → γs → ℝ)
    (hZ : ∀ k ≤ 1, ∀ θ v, |v 2 - tfO 2| ≤ tfDzT →
      msPhase (G k) (sg k) (vw k) (ww k) (Z k θ v) (cZ k θ v) ≤ tfAmp k * sigmaE 4 (tfY k) (tfZ k) ^ 2)
    (hsig : ∀ k ≤ 1, ∀ (θ : tfBoxZ) (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 → ∀ u, ∀ v ∈ B k u, |v 2 - tfO 2| ≤ tfDzT →
      ∃ lam : ℝ≥0, (Pθ θ c).map (fun n => P.S k v (u, n)) = ncxD (tfDk k) lam ∧
      lamStage (tfL k) tfDepth c * retPow (G k) (sg k) (vw k) (ww k) (fun g i => 2 * π *
        cubicPhase ((θ : Fin 3 → ℝ) - v) (tm k g i) + Z k θ v g i) ≤ lam)
    -- measurability side conditions
    (hSm : ∀ k v, Measurable (P.S k v))
    (hEm : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞))
    (hmissm : ∀ (θ : tfBoxZ) k, k ≤ 1 → MeasurableSet
      {ω : U × N | P.S k (ruleT (tfA k) tfO hF (sh k ω.1) θ) ω < P.x k}) :
    (∀ u, P0 {n | (u, n) ∈ ralarm P 1} ≤ 1 / 100) ∧
    (∀ θ : tfBoxZ, (9 / 10 : ℝ≥0∞) ≤
      ∫⁻ c, (ν.prod (Pθ θ c)) (ralarm P 1) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    ∫⁻ ω, opCost P 1 tfC0 tfRate (fun _ => 0) ω ∂(ν.prod P0) ≤ tfCost := by
  have hlohi : ∀ d, tfLo d ≤ tfHi d := by
    intro d; fin_cases d <;> norm_num [tfLo, tfHi, tfTau]
  have hpad : ∀ k ≤ 1, ∀ d, 0 ≤ tfPadO k d := by
    intro k hk d
    interval_cases k <;> fin_cases d <;> norm_num [tfPadO, tfPadO0, tfPadO1, tfTwo]
  have hdk : ∀ k, 1 ≤ tfDk k := by
    intro k; unfold tfDk tfTwo; split_ifs <;> norm_num
  have hX : ∀ k, 0 ≤ tfX k := by
    intro k; unfold tfX tfTwo; split_ifs <;> norm_num
  have hXt : ∀ k, 0 ≤ tfXt k := by
    intro k; unfold tfXt; have := hX k; nlinarith
  have hL : ∀ k, 0 ≤ tfL k := by
    intro k; unfold tfL tfTwo; split_ifs <;> norm_num
  have hamp : ∀ k, 0 ≤ tfAmp k := by
    intro k; unfold tfAmp; norm_num
  have hmu : ∀ k, 0 ≤ tfMu k := by
    intro k; unfold tfMu tfTwo; split_ifs <;> norm_num
  have hsg : ∀ k, 0 ≤ tfSig k := by
    intro k; unfold tfSig tfTwo; split_ifs <;> norm_num
  have hNB : ∀ k ≤ 1, ∀ u, ((B k u).card : ℝ≥0∞) ≤ ((tfNB k : ℕ) : ℝ≥0∞) := by
    intro k hk u
    have : (B k u).card ≤ tfNB k := by
      refine tf_card_le (tfA k) (tf_det_ne k) tfO (sh k u) tfLo tfHi (tfPadO k) hlohi (hpad k hk) (B k u)
        (hBlat k hk u) (tfNB k) ?_
      interval_cases k
      · exact tf_count_leaf0
      · exact tf_count_leaf1
    exact_mod_cast this
  have hbank : ∀ θ ∈ tfBoxZ, ∀ k ≤ 1, ∀ u n, ruleT (tfA k) tfO hF (sh k u) θ ∈ P.bank k (u, n) := by
    intro θ hθ k hk u n
    exact tf_hbank_pad P k (tfA k) (tf_det_ne k) tfO hF hFsub (sh k) tfLo tfHi (hBfull k hk) θ hθ.1 u n
  have hW : ∀ k < 1, ∀ a ∈ F, ∀ b ∈ F, (tfA k).mulVec a - (tfA (k + 1)).mulVec b ∈ (fun _ => tfWin) k := by
    intro k hk a ha b hb
    obtain rfl : k = 0 := by omega
    exact tf_hW F hFsub a ha b hb
  have hsigE : ∀ k ≤ 1, sigmaE 4 (tfY k) (tfZ k) ^ 2 ≤ tfSig k ^ 2 := fun k hk =>
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (tf_sig_leaf k hk) 2
  have hα : ((tfNB 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (GwQ1.chiSf (tfDk 1 - 1) (tfXt 1)) ≤ 1 / 100 := by
    have h := tf_size_leaf
    have e : tfXt 1 = 13085554122172692 / 10 ^ 14 * (1 - 15 / 10 ^ 7) := by
      norm_num [tfXt, tfX, tfTwo]
    have e2 : tfDk 1 - 1 = 1 := by norm_num [tfDk, tfTwo]
    have e3 : tfNB 1 = 3717134201 * 10 ^ 15 := by norm_num [tfNB, tfTwo]
    rw [e, e2, e3, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    calc _ ≤ ENNReal.ofReal (1 / 100) := ENNReal.ofReal_le_ofReal h
      _ = 1 / 100 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hSv : ∀ k ≤ 1, ((tfNB k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (GwQ1.chiSf (tfDk k - 1) (tfXt k)) ≤
      tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) k ∨
      tfTwo ((tfNB 0 : ℕ) : ℝ≥0∞) (4290 * tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) 0) k ≤
      tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) k := by
    intro k hk
    interval_cases k
    · left
      have e : tfXt 0 = 85471065 / 10 ^ 6 * (1 - 15 / 10 ^ 7) := by norm_num [tfXt, tfX, tfTwo]
      have e2 : tfDk 0 - 1 = 17 := by norm_num [tfDk, tfTwo]
      rw [e, e2]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal tf_tail0_leaf) _
    · left
      exact hα
  have hC : tfC0 + ∑ k ∈ range (1 + 1), (tfRate k * tfTwo ((tfNB 0 : ℕ) : ℝ≥0∞)
      (4290 * tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) 0) k +
      (fun _ => (0 : ℝ≥0∞)) k * tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) k)
      ≤ tfCost := by
    have h0 : ((tfNB 0 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2506413419 * 10 ^ 12) := by
      rw [← ENNReal.ofReal_natCast]; norm_num [tfNB, tfTwo]
    have h4 : (4290 : ℝ≥0∞) = ENNReal.ofReal 4290 := by simp
    have hl : ENNReal.ofReal (3755060585103755 / 10 ^ 14 * (2506413419 * 10 ^ 12) +
        11709891100011711 / 10 ^ 12 * (4290 * ((2506413419 * 10 ^ 12) * (66521 / 10 ^ 10))) +
        12176496872496484 * 10 ^ 5) ≤ tfCost := by
      unfold tfCost
      refine ENNReal.ofReal_le_ofReal ?_
      have := tf_cost_leaf
      linarith
    refine le_trans (le_of_eq ?_) hl
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, tfTwo_zero, tfTwo_one, zero_mul, add_zero, zero_add, h0, h4,
      tfRate, tfC0]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    congr 1
    ring
  have hγ : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  refine tf_route P 1 ν P0 tfBoxZ Pθ tfA tf_det_ne (fun _ => tfO) F hF hFm hFsub hFsup sh hsh hshift B hB
    (fun k => ((tfNB k : ℕ) : ℝ≥0∞)) hNB hbank (fun _ => tfWin) hW ?_ tfMch ?_ tfDk hdk tfXt tfX hXt hX hPx hnull
    G sg vw ww hw tm tfL tfAmp tfMu tfSig hL hamp hmu hsg tfDepth hgen
    (fun k θ u => Z k θ (ruleT (tfA k) tfO hF (sh k u) θ)) (fun k θ u => cZ k θ (ruleT (tfA k) tfO hF (sh k u) θ))
    ?_ ?_ hSm hEm hSvm hmissm (1 / 100) hα 100 400 (by norm_num) (by norm_num) (9 / 10) ?_ tfC0 tfRate (fun _ => 0)
    (tfTwo ((tfNB 0 : ℕ) : ℝ≥0∞) (4290 * tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100) 0))
    (tfTwo (((tfNB 0 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (66521 / 10 ^ 10)) (1 / 100)) le_rfl hSv ?_ tfCost hC
  · intro k hk u n p hp q hq hqp
    obtain rfl : k = 0 := by omega
    exact hchild u n p hp q hq hqp
  · intro k hk u n p hp
    obtain rfl : k = 0 := by omega
    exact hcard u n p hp
  · intro k hk θ u
    exact (hZ k hk θ _ (tf_slab F hF hFsub k hk θ θ.2 (sh k u))).trans
      (mul_le_mul_of_nonneg_left (hsigE k hk) (hamp k))
  · intro k hk θ c hc u
    obtain ⟨n, -⟩ : (Set.univ : Set N).Nonempty := nonempty_of_measure_ne_zero (μ := P0) (s := Set.univ) (by simp)
    exact hsig k hk θ c hc u _ (hB k u n (hbank θ θ.2 k hk u n))
      (tf_slab F hF hFsub k hk θ θ.2 (sh k u))
  · exact tf_hpow
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [tfMch, tfTwo]

end GwPaper.Ct
