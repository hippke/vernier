-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.LcFdmtPreshift
import GwPaper.LcLadderTwelve
import GwPaper.LcLadderGw
import GwPaper.LcVernierCap
import GwPaper.LcFalseAlarm
import GwPaper.LcGate
import GwPaper.LcMembers
import GwPaper.LcHoughRegion
import GwPaper.LcHoughUniform
import GwPaper.LcCrossTwelve

/-!
# Part Lc: headline theorems — real pipelines are members of the formal classes; FDMT exactness (`LcMain`)

Every statement is the package theorem verbatim (proof: `apply <package theorem>`). Definitions: `LcFdmtDefs.lean`,
`LcDefs.lean`. Paper: Appendix C (line 476: "positive Boolean combinations of earlier passes with
polylogarithmic-width witnesses (covering pruning trees, shared work, early alarms and Vernier's survivor caps)";
line 480: "which covers Hough number counts"; line 481: "as in cross-correlation with signed weights"),
Sect. 3.2 (FDMT "exact for cubic phases by pre-shifting segment rows along the `f̈` parabola"), Sect. 3.3.

## FDMT (Vernier `incoh_tree.c`, Brady recursion `out_d[j] = L_{d>>1}[j] + R_{d>>1}[j - ((d+1)>>1)]`)
* `lc_main_fdmt_eq_track`: every node of the tree is the sum of its leaves along the Brady track
  `s ↦ j - bradyTrack L d s`; `lc_main_brady_closed`: closed form of the track
  (`∑_{bits k of s} (⌊d/2^(L-1-k)⌋ - ⌊d/2^(L-k)⌋)`); `lc_main_brady_last_of_lt`: drift `d` bins from the first to the
  last leaf; `lc_main_brady_mono`: monotone staircase; `lc_main_brady_dev`: within `L/2` bins of the straight line.
* `lc_main_fdmt_group`: leaf collapse of `G` segments; `lc_main_fdmt_preshift`, `lc_main_fdmt_preshift_group`: the
  tree on pre-shifted rows reads segment `s` at `j + off s - track` (identity on index maps);
  `lc_main_cs_two_half`: the CS-FDMT top level sums along a two-piece track.
* `lc_main_preshift_cubic_exact`: with the pre-shift `off_s = round(ν(t_s)/df - u_s) - k0_s` along the cubic-phase
  frequency parabola `ν(t) = f0 + fḋ t + f̈ t²/2`, the bin read in every segment is within `(L+1)/2` bins of the
  template's exact track, for every `f̈` (one rounding plus the Brady track error; no curvature term).

## Ladder searches (stages, F-statistic-type gates, child refinement, survivor caps, early alarms, shared work)
* `lc_main_fstat_gate`, `lc_main_gate_of_psd`: F-statistic-type threshold tests above the noise mean are gates.
* `lc_main_ladder_search`: every ladder (under the cap rule) is a `GwExponent.Search` with the same alarm and
  cost `#evaluated tests`; `lc_main_ladder_counts`: `#gates = 2(K+1)#V`, clause widths `≤ (w+1)(K+1)` and clause
  numbers `≤ (2K+3)(#V+1)^(w+1)(P+1)^((w+1)(K+1))` (`P` parents per template, caps `≤ w`); `lc_main_cost_le_work`:
  tests `≤ 2 ×` shared work.
* `lc_main_vernier_capRule`, `lc_main_vernier_capLE`: Vernier's declare-policy caps satisfy the cap rule.
* `lc_main_alarmEv_le`: null probability of the alarm event by the certificate terms (union bound over the final bank,
  early-alarm tests, Markov terms `E₀ #chains / (c+1)` of the capped stages).
* `lc_main_ladder_twelve` (abstract footprint) and `lc_main_ladder_twelve_gw` (GW chirps on uniform samples,
  unconditional): expected shared work `≥ cε D^(12-ε)`.
* `lc_main_single_stage`: fully coherent searches and Weave are single-stage ladders.

## Segment powers and symmetric tests
* `lc_main_peakmap_member`, `lc_main_twelve_segment_powers_mult`: FrequencyHough peakmap counts (local maxima) and
  all tests that are functions of the powers of orthogonal frequency pieces of time segments (multiplicity `m`).
* `lc_main_cross_gate`, `lc_main_twoDet_exists`, `lc_main_twelve_cross`: cross-correlation with signed weights is an
  `XqGate`; two co-located detectors are an isometric embedding; exponent 12 for such searches.
-/

open MeasureTheory GwExponent GwExponent.Algebra
open scoped ENNReal

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace GwPaper.Lc

theorem lc_main_fdmt_eq_track (L : ℕ) (x : ℕ → ℤ → ℝ) (o : ℕ) (d j : ℤ) :
    fdmtAt L x o d j = ∑ s ∈ Finset.range (2 ^ L), x (o + s) (j - bradyTrack L d s) := by
  apply lc_fdmt_eq_track <;> assumption

theorem lc_main_brady_closed (L : ℕ) (d : ℤ) {s : ℕ} (hs : s < 2 ^ L) :
    bradyTrack L d s = bradyClosed L d s := by
  apply lc_brady_closed <;> assumption

theorem lc_main_brady_last_of_lt (L : ℕ) {d : ℤ} (h0 : 0 ≤ d) (hd : d < 2 ^ L) :
    bradyTrack L d (2 ^ L - 1) = d := by
  apply lc_brady_last_of_lt <;> assumption

theorem lc_main_brady_mono (L : ℕ) {d : ℤ} (hd : 0 ≤ d) {s s' : ℕ} (hss : s ≤ s') (hs' : s' < 2 ^ L) :
    bradyTrack L d s ≤ bradyTrack L d s' := by
  apply lc_brady_mono <;> assumption

theorem lc_main_brady_dev (L : ℕ) (d : ℤ) {s : ℕ} (hs : s < 2 ^ L) :
    |(bradyTrack L d s : ℝ) - (d : ℝ) * s / 2 ^ L| ≤ (L : ℝ) / 2 := by
  apply lc_brady_dev <;> assumption

theorem lc_main_fdmt_group (L G : ℕ) (x : ℕ → ℤ → ℝ) (d j : ℤ) :
    fdmtAt L (lcGroupRows G x) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L * G), x s (j - bradyTrack L d (s / G)) := by
  apply lc_fdmt_group <;> assumption

theorem lc_main_fdmt_preshift (L : ℕ) (x : ℕ → ℤ → ℝ) (π : ℕ → ℕ) (off : ℕ → ℤ) (d j : ℤ) :
    fdmtAt L (fun s i => x (π s) (i + off s)) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L), x (π s) (j + off s - bradyTrack L d s) := by
  apply lc_fdmt_preshift <;> assumption

theorem lc_main_fdmt_preshift_group (L G : ℕ) (y : ℕ → ℤ → ℝ) (off : ℕ → ℤ) (d j : ℤ) :
    fdmtAt L (lcGroupRows G (lcPreRows y off)) 0 d j =
      ∑ s ∈ Finset.range (2 ^ L * G), y s (j + off s - bradyTrack L d (s / G)) := by
  apply lc_fdmt_preshift_group <;> assumption

theorem lc_main_cs_two_half (L : ℕ) (x : ℕ → ℤ → ℝ) (u v a b j : ℤ) :
    fdmtAt L x 0 u (j + a) + fdmtAt L x (2 ^ L) v (j + b) =
      ∑ s ∈ Finset.range (2 ^ L), x s (j + a - bradyTrack L u s) +
        ∑ s ∈ Finset.range (2 ^ L), x (2 ^ L + s) (j + b - bradyTrack L v s) := by
  apply lc_cs_two_half <;> assumption

theorem lc_main_preshift_cubic_exact (L : ℕ) (f0 fd fdd df : ℝ) (u t : ℕ → ℝ) (k0 : ℕ → ℤ) (c d : ℤ)
    {s : ℕ} (hs : s < 2 ^ L) :
    |((lcRound (lcBaseBin f0 fd fdd df u t s) - k0 s + c - bradyTrack L d s : ℤ) : ℝ) -
        (lcBaseBin f0 fd fdd df u t s - k0 s + c - (d : ℝ) * s / 2 ^ L)| ≤ ((L : ℝ) + 1) / 2 := by
  apply lc_preshift_cubic_exact <;> assumption

theorem lc_main_fstat_gate {d m : ℕ} (u : Fin m → Sp d) (h : ∃ r, u r ≠ 0) (η : ℝ) (hη : ∑ r, ‖u r‖ ^ 2 ≤ η) :
    ∃ g : Gate d, ∀ x, g.Pass 0 x ↔ η ≤ ∑ r, (inner ℝ (u r) x) ^ 2 := by
  apply lc_fstat_gate <;> assumption

theorem lc_main_gate_of_psd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) (hne : A ≠ 0) (η : ℝ)
    (hη : A.trace ≤ η) :
    ∃ g : Gate d, (∀ x, g.Pass 0 x ↔ η ≤ qf A x) ∧ ∀ s, response g s = qf A s / Real.sqrt (frob2 A) := by
  apply lc_gate_of_psd <;> assumption

theorem lc_main_vernier_capRule {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (adj : V → V → Prop) (capC capT : ℕ → Option ℕ) (pick : ℕ → Finset V → Finset V)
    (hch : ∀ k v, L.ch k v ⊆ L.bank (k + 1))
    (hdecl : ∀ k S st, L.decl k S st = lcVernierDecl adj L.tile (capC k) (capT k) (pick k) S)
    (hcap : ∀ k, L.cap k = lcOptMin (capC k) (capT k)) : L.CapRule := by
  apply lc_vernier_capRule <;> assumption

theorem lc_main_vernier_capLE {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (capC capT : ℕ → Option ℕ) (hcap : ∀ k, L.cap k = lcOptMin (capC k) (capT k)) {w : ℕ}
    (hC : ∀ k a, capC k = some a → a ≤ w) (hT : ∀ k b, capT k = some b → b ≤ w) : L.CapLE w := by
  apply lc_vernier_capLE <;> assumption

theorem lc_main_ladder_twelve (a c C₀ : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (d K : ℕ) (V : Type) [Fintype V] [DecidableEq V] (L : Ladder d K V) (blk : ℕ → V → Finset V)
        (P w : ℕ), L.CapRule → L.ParentsLE P → L.CapLE w → (∀ k v, v ∈ blk k v) →
        ((2 * (K + 1) * Fintype.card V : ℕ) : ℝ) ≤ D ^ a →
        ((lcClauseBound K w (Fintype.card V) P : ℕ) : ℝ) ≤ D ^ a →
        (((w + 1) * (K + 1) : ℕ) : ℝ) ≤ Real.log D ^ c →
        ∀ (Λ : Type) [MeasurableSpace Λ] (μ : Measure Λ) [IsProbabilityMeasure μ] (s : Λ → Sp d),
        Measurable s →
        (∀ k ≤ K, ∀ v, ∫⁻ l, ENNReal.ofReal (response (L.gate k v) (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        (∀ k ≤ K, ∀ v g, L.egate k v = some g → ∫⁻ l, ENNReal.ofReal (response g (s l) ^ 6) ∂μ ≤
          ENNReal.ofReal (C₀ * D ^ (-12 : ℝ))) →
        γ d L.lcAlarmEvSet ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ l, γ d {x | L.alarm (x + s l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) := by
  apply lc_ladder_twelve <;> assumption

theorem lc_main_ladder_twelve_gw (a c κmax M Lb : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ Lb) {α π : ℝ} (hα : 0 ≤ α)
    (hαπ : α < π) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 0 ≤ T → 1 ≤ B → 4 * Lb * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 →
        0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox Lb) →
      ∀ (K : ℕ) (V : Type) [Fintype V] [DecidableEq V] (L : Ladder d K V) (blk : ℕ → V → Finset V)
        (P w : ℕ), L.CapRule → L.ParentsLE P → L.CapLE w → (∀ k v, v ∈ blk k v) →
        ((2 * (K + 1) * Fintype.card V : ℕ) : ℝ) ≤ D ^ a →
        ((lcClauseBound K w (Fintype.card V) P : ℕ) : ℝ) ≤ D ^ a →
        (((w + 1) * (K + 1) : ℕ) : ℝ) ≤ Real.log D ^ c →
        γ d L.lcAlarmEvSet ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ l, γ d {x | L.alarm (x + gwSignal U (ytUniform n B) B D κ l)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε)) ≤ ∫⁻ x, (L.lcWork blk x : ℝ≥0∞) ∂(γ d) := by
  apply lc_ladder_twelve_gw <;> assumption

theorem lc_main_peakmap_member {n d Q N m : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (V : Fin Q → Submodule ℝ (Sp d))
    (horth : Pairwise fun q q' => (V q).IsOrtho (V q')) (J : Fin Q → Finset (Fin n))
    (hJm : ∀ j, (Finset.univ.filter (fun q => j ∈ J q)).card ≤ m)
    (hJs : ∀ q, ∀ v ∈ V q, ∃ z : Fin n → ℂ, v = U z ∧ ∀ j ∉ J q, z j = 0) {R : ℝ}
    (hR : ∀ q, (Module.finrank ℝ (V q) : ℝ) ≤ R)
    (cen lo hi : Fin N → Fin Q) (η w : Fin N → ℝ) (k0 : ℝ) :
    ∃ T : XpSegTest d, T.passSet = {x | xpSegPow V x ∈ lcPeakRegion cen lo hi η w k0} ∧
      XpGwAdaptedMult U T m ∧ ∀ q, (Module.finrank ℝ (T.V q) : ℝ) ≤ R := by
  apply lc_peakmap_member <;> assumption

theorem lc_main_twelve_segment_powers_mult (b κmax L M : ℝ) {α π : ℝ} (hα : 0 ≤ α) (hαπ : α < π) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D₀ cε : ℝ, 0 < cε ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * (n * (κ / (D ^ 2 * B))) ≤ Real.log D ^ b →
      ∀ R : ℝ, 1 ≤ R →
      ∀ (ι : Type) (bank : ι → XpSegTest d) (S : XpSearch d ι),
        (∀ j, S.pass j = (bank j).passSet) →
        (∀ j ∈ S.failSet, XpGwAdaptedMult U (bank j) m) →
        (∀ j ∈ S.failSet, ∀ q, (Module.finrank ℝ ((bank j).V q) : ℝ) ≤ R) →
        ∑ j ∈ S.failSet, γ d (S.pass j) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤ ∫⁻ lam, γ d {x | S.alarm (x + gwSignal U (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cε * D ^ (12 - ε) / R) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ d) := by
  apply lc_twelve_segment_powers_mult <;> assumption

theorem lc_main_cross_gate {d : ℕ} {I₁ I₂ : Finset (Fin d)} (hdisj : Disjoint I₁ I₂) {W : Fin d → Fin d → ℝ}
    (hW : ∃ i ∈ I₁, ∃ j ∈ I₂, W i j ≠ 0) (η : ℝ) :
    ∃ g : XqGate d, (∀ x, g.Pass 0 x ↔ η ≤ lcCrossStat I₁ I₂ W x) ∧ g.A.trace = 0 := by
  apply lc_cross_gate <;> assumption

theorem lc_main_twoDet_exists {n d : ℕ} (U : (Fin n → ℂ) →ₗ[ℝ] Sp d) (hU : ∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ U₂ : (Fin n → ℂ) →ₗ[ℝ] Sp (d + d), (∀ z, ‖U₂ z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) ∧
      ∀ z (i : Fin d), U₂ z (Fin.castAdd d i) = a * U z i ∧ U₂ z (Fin.natAdd d i) = b * U z i := by
  apply lc_twoDet_exists <;> assumption

theorem lc_main_twelve_cross (c κmax L M : ℝ) {α αh π ε δ : ℝ} (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α < 1)
    (hπ : Real.exp (5 * ε / 2) * αh < π) (hδ : 0 < δ) :
    ∃ D₀ cδ : ℝ, 0 < cδ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (n d : ℕ) (U : (Fin n → ℂ) →ₗ[ℝ] Sp d), (∀ z, ‖U z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2) →
      ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      ∃ U₂ : (Fin n → ℂ) →ₗ[ℝ] Sp (d + d),
        (∀ z (i : Fin d), U₂ z (Fin.castAdd d i) = a * U z i ∧ U₂ z (Fin.natAdd d i) = b * U z i) ∧
      ∀ (T B κ : ℝ), 1 ≤ B → 4 * L * (1 + T) ^ 2 ≤ B → (n : ℝ) ≤ B * T + 1 → 0 ≤ κ → κ ≤ κmax →
      ∀ (μ : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure μ],
        μ ≤ ENNReal.ofReal M • volume.restrict (ytBox L) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : XqSearch (d + d) ι) (t : ι → ℝ) (H Λ : ℝ),
        (∀ i, ∃ (W : Fin (d + d) → Fin (d + d) → ℝ) (η : ℝ), ∀ x, (S.bank i).Pass 0 x ↔
          η ≤ lcCrossStat (Finset.univ.image (Fin.castAdd d)) (Finset.univ.image (Fin.natAdd d)) W x) →
        (n : ℝ) * κmax / (D ^ 2 * B) ≤ H → 2 * ε ≤ H → H ≤ Real.log D ^ c →
        ε < Λ → Λ ≤ Real.log D ^ c →
        (∀ i, 0 < t i ∧ t i ≤ Real.log D ^ c) →
        (∀ i ∈ S.uncond, Real.exp (-Λ) ≤ (S.bank i).proxy (t i)) →
        ∑ i ∈ S.uncond, (S.bank i).proxy (t i) ≤ αh →
        γ (d + d) (S.alarmEv.xqSet S.bank 0) ≤ ENNReal.ofReal α →
        ENNReal.ofReal π ≤
          ∫⁻ lam, γ (d + d) {x | S.alarm (x + gwSignal U₂ (ytUniform n B) B D κ lam)} ∂μ →
        ENNReal.ofReal (cδ * D ^ (12 - δ)) ≤ ∫⁻ x, (S.cost x : ℝ≥0∞) ∂(γ (d + d)) := by
  apply lc_twelve_cross <;> assumption

theorem lc_main_ladder_search {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (hR : L.CapRule) :
    ∃ T : Search d (LcIdx K V), T.bank = L.lcBank ∧ T.act = L.lcAct ∧ T.alarmEv = L.lcAlarmEv ∧
      (∀ x, T.alarm x ↔ L.alarm x) ∧ ∀ x, T.cost x = (L.lcEvalGates x).card :=
  L.lc_ladder_search hR

theorem lc_main_ladder_counts {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    {P w : ℕ} (hP : L.ParentsLE P) (hw : L.CapLE w) :
    Fintype.card (LcIdx K V) = (K + 1) * Fintype.card V * 2 ∧
    (∀ i, (L.lcAct i).clauses.card ≤ lcClauseBound K w (Fintype.card V) P ∧
      ∀ cl ∈ (L.lcAct i).clauses, cl.card ≤ (w + 1) * (K + 1)) ∧
    L.lcAlarmEv.clauses.card ≤ lcClauseBound K w (Fintype.card V) P ∧
    ∀ cl ∈ L.lcAlarmEv.clauses, cl.card ≤ (w + 1) * (K + 1) :=
  ⟨Ladder.lc_card_idx (K := K) (V := V), fun i => ⟨L.lc_act_count hP w i, L.lc_act_width w i⟩, L.lc_alarm_count hP hw,
    L.lc_alarm_width hw⟩

theorem lc_main_cost_le_work {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V)
    (blk : ℕ → V → Finset V) (hblk : ∀ k v, v ∈ blk k v) (x : Sp d) :
    (L.lcEvalGates x).card ≤ 2 * L.lcWork blk x :=
  L.lc_cost_le_work blk hblk x

theorem lc_main_alarmEv_le {d K : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d K V) :
    γ d L.lcAlarmEvSet ≤
      ∑ v ∈ L.bank K, γ d {x | (L.gate K v).Pass 0 x} +
      ∑ k ∈ Finset.range (K + 1), ∑ v ∈ L.bank k, (L.egate k v).elim 0 (fun g => γ d {x | g.Pass 0 x}) +
      ∑ k ∈ Finset.range (K + 1),
        (L.cap k).elim 0 (fun c => (∑ v ∈ L.bank k, γ d (L.lcChainSet k v)) / ((c : ℝ≥0∞) + 1)) :=
  L.lc_alarmEv_le

theorem lc_main_single_stage {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (L : Ladder d 0 V)
    (hR : L.CapRule) (hcap : L.cap 0 = none) (hE : ∀ v, L.egate 0 v = none) (x : Sp d) :
    L.lcEval 0 x = L.bank 0 ∧ (L.alarm x ↔ ∃ v ∈ L.bank 0, (L.gate 0 v).Pass 0 x) ∧
      (L.lcEvalGates x).card = (L.bank 0).card :=
  L.lc_single_stage hR hcap hE x

end GwPaper.Lc
