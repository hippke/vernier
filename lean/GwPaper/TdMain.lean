-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TaMain
import GwQ4.Gauss
import GwPaper.TdLawProj
import GwPaper.TdBridge
import GwPaper.TdOrient

/-!
# Td: statistics of a stage and the ladder power (interface of sub-part Td, group Ct)

Paper (rigorous bounds under stationary Gaussian noise; miss probabilities of the stages summed and
integrated over source orientations). Sources: `cert.py` (`arb_chi2_sf`, `ncx2_cdf_table`, `PowerCertifier`),
`plan_law.ladder_pdet` (left Riemann sum over `c`, offset atoms), `docs/lean.md` ("What is assumed": `hq`, `hmiss`,
`hβ`, `hπ`). Existing: `GwQ1` (`chi2`, `chiSf`, `poisW`, `ncx2` for 4 dof), `GwQ4.Gauss` (`‖Z + m‖²` in `ℝ⁴`).

Statements:
* `td_law_ncxD`, `td_law_proj`: for standard Gaussian data in any dimension, the squared norm of the projection onto
  `2d` orthonormal directions of data plus signal has law `ncxD d λ`, `λ` the squared norm of the projected signal
  (generalises `GwQ1.law_norm_sq_add_eq_ncx2` from `ℝ⁴`); `td_ncxD_two`: `ncxD 2 = GwQ1.ncx2`;
* `td_ncxD_Iio`, `td_chi2_Ici`: the CDF / survival function as the series `ncCdf` / closed form `chiSf`;
* `td_ncCdf_antitone`, `td_ncCdf_mem`: the miss probability decreases in the non-centrality and lies in `[0,1]`;
* `td_tail_of_law`, `td_miss_of_law`: bridge to the hypotheses `hq`, `hmiss` of `GwReach.design_guarantee`;
* `td_missfun_mono`: the lattice-law miss is nondecreasing in the normalised offset `t` (input of `tb_offset_avg`);
* `td_betaLat_antitone`: the certified stage miss `betaLat` decreases in `c ∈ [0,1]`;
* `td_left_riemann`: left Riemann sums of a monotone function bound its integral from below;
* `td_ladder_power` (headline): the certificate's power sum (left Riemann nodes `i/nc`, offset atoms, stage misses
  `betaLat`) bounds `∫ (1 - Σ_k β_k(c)) dγ` from below, `γ` uniform on `c = |cos ι| ∈ [0,1]` (the `hπ` hypothesis).
Proof plans: the design notes of part Td; packages (2026-12-23), each headline is a restatement (`exact`):
* `td_ncxD_isProb` := `td_ncxD_prob d lam` (TdNcxProb); `td_ncxD_two` := `td_ncxD_two_eq lam` (TdNcxProb);
* `td_law_ncxD` := `td_law_norm_sq d hd m lam hm` (TdLawNcx);
* `td_law_proj` := `td_law_proj_eq M d hd e he s lam hlam` (TdLawProj);
* `td_ncxD_Iio` := `td_ncxD_Iio_eq d lam x hx` (TdNcxCdf); `td_chi2_Ici` := `td_chi2_Ici_eq n x hx` (TdChiTail);
* `td_ncCdf_antitone` := `td_ncCdf_antitoneOn d x hx` (TdNcxMono); `td_ncCdf_mem` := `td_ncCdf_bounds d lam x hlam hx`
  (TdNcxProb);
* `td_tail_of_law` := `td_tail_eq_of_law P0 S hS n hlaw x hx`; `td_miss_of_law` := `td_miss_le_of_law Pθ S hS d hd lam
  hlaw lamLo hlo0 hlo x hx` (TdBridge; the guarded versions `td_tail_le_guard`, `td_miss_le_guard` are there too);
* `td_missfun_mono` := `td_missfun_monotone d hd x L D c amp μ σ hx hL hamp hμ hσ` (TdMissMono);
* `td_betaLat_antitone` := `td_betaLat_antitoneOn n d hd x L D amp μ σ hx hL` (TdBetaMono);
* `td_left_riemann` := `td_left_riemann_le h hmono nc hn` (TdRiemann);
* `td_ladder_power` := `td_ladder_power_le K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hsum` (TdLadder; the
  population form for `cos ι ~ U[-1,1]` is `td_ladder_power_sym`, TdOrient).
-/

open MeasureTheory Real Finset ProbabilityTheory
open scoped ENNReal NNReal

namespace GwPaper.Ct

theorem td_ncxD_isProb (d : ℕ) (lam : ℝ≥0) : IsProbabilityMeasure (ncxD d lam) := by
  exact td_ncxD_prob d lam

theorem td_ncxD_two (lam : ℝ≥0) : ncxD 2 lam = GwQ1.ncx2 lam := by
  exact td_ncxD_two_eq lam

theorem td_law_ncxD (d : ℕ) (hd : 1 ≤ d) (m : EuclideanSpace ℝ (Fin (2 * d))) (lam : ℝ≥0)
    (hm : ‖m‖ ^ 2 = lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin (2 * d)))).map (fun z => ‖z + m‖ ^ 2) = ncxD d lam := by
  exact td_law_norm_sq d hd m lam hm

theorem td_law_proj (M d : ℕ) (hd : 1 ≤ d) (e : Fin (2 * d) → EuclideanSpace ℝ (Fin M))
    (he : Orthonormal ℝ e) (s : EuclideanSpace ℝ (Fin M)) (lam : ℝ≥0)
    (hlam : ∑ j, (inner ℝ (e j) s) ^ 2 = lam) :
    (stdGaussian (EuclideanSpace ℝ (Fin M))).map (fun z => ∑ j, (inner ℝ (e j) (z + s)) ^ 2) = ncxD d lam := by
  exact td_law_proj_eq M d hd e he s lam hlam

theorem td_ncxD_Iio (d : ℕ) (hd : 1 ≤ d) (lam : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) :
    ncxD d lam (Set.Iio x) = ENNReal.ofReal (ncCdf d lam x) := by
  exact td_ncxD_Iio_eq d lam x hx

theorem td_chi2_Ici (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    GwQ1.chi2 n (Set.Ici x) = ENNReal.ofReal (GwQ1.chiSf n x) := by
  exact td_chi2_Ici_eq n x hx

theorem td_ncCdf_antitone (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (hx : 0 ≤ x) :
    AntitoneOn (fun lam => ncCdf d lam x) (Set.Ici 0) := by
  exact td_ncCdf_antitoneOn d x hx

theorem td_ncCdf_mem (d : ℕ) (hd : 1 ≤ d) (lam x : ℝ) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    0 ≤ ncCdf d lam x ∧ ncCdf d lam x ≤ 1 := by
  exact td_ncCdf_bounds d lam x hlam hx

/-- Bridge to `hq`: a statistic with central chi-square law (`2n+2` dof) under `P0`. -/
theorem td_tail_of_law {N : Type*} [MeasurableSpace N] (P0 : Measure N) (S : N → ℝ) (hS : Measurable S)
    (n : ℕ) (hlaw : P0.map S = GwQ1.chi2 n) (x : ℝ) (hx : 0 ≤ x) :
    P0 {ω | x ≤ S ω} = ENNReal.ofReal (GwQ1.chiSf n x) := by
  exact td_tail_eq_of_law P0 S hS n hlaw x hx

/-- Bridge to `hmiss`: a statistic with law `ncxD d λ`, `λ ≥ λlo ≥ 0`, misses the threshold `x` with probability at
most `ncCdf d λlo x`. -/
theorem td_miss_of_law {N : Type*} [MeasurableSpace N] (Pθ : Measure N) (S : N → ℝ) (hS : Measurable S)
    (d : ℕ) (hd : 1 ≤ d) (lam : ℝ≥0) (hlaw : Pθ.map S = ncxD d lam) (lamLo : ℝ) (hlo0 : 0 ≤ lamLo)
    (hlo : lamLo ≤ lam) (x : ℝ) (hx : 0 ≤ x) :
    Pθ {ω | S ω < x} ≤ ENNReal.ofReal (ncCdf d lamLo x) := by
  exact td_miss_le_of_law Pθ S hS d hd lam hlaw lamLo hlo0 hlo x hx

/-- The lattice-law miss is nondecreasing in the normalised offset `t`. -/
theorem td_missfun_mono (d : ℕ) (hd : 1 ≤ d) (x L D c amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hamp : 0 ≤ amp) (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) :
    Monotone fun t => ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ t)) x) := by
  exact td_missfun_monotone d hd x L D c amp μ σ hx hL hamp hμ hσ

theorem td_betaLat_antitone (n d : ℕ) (hd : 1 ≤ d) (x L D amp μ σ : ℝ) (hx : 0 ≤ x) (hL : 0 ≤ L) :
    AntitoneOn (fun c => betaLat n d x L D c amp μ σ) (Set.Icc 0 1) := by
  exact td_betaLat_antitoneOn n d hd x L D amp μ σ hx hL

theorem td_left_riemann (h : ℝ → ℝ≥0∞) (hmono : MonotoneOn h (Set.Icc 0 1)) (nc : ℕ) (hn : 1 ≤ nc) :
    ∑ i ∈ range nc, h ((i : ℝ) / nc) / nc ≤ ∫⁻ c in Set.Icc (0 : ℝ) 1, h c := by
  exact td_left_riemann_le h hmono nc hn

/-- **Headline (Td): ladder power.** Stages `k ≤ K` with dof `2 (dk k)`, thresholds `x k`, spans `L k`, laws
`(amp k, μ k, σ k)`; offset atoms `n`, Riemann nodes `nc`. If the left Riemann sum of the clipped certified power is
at least `π`, then `π ≤ ∫ (1 - Σ_k β_k(c)) dγ` with `β_k(c) = betaLat ...` and `γ` uniform on `[0,1]`. -/
theorem td_ladder_power (K n nc : ℕ) (hn : 1 ≤ n) (hnc : 1 ≤ nc) (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k)
    (x L amp μ σ : ℕ → ℝ) (D : ℝ) (hx : ∀ k, 0 ≤ x k) (hL : ∀ k, 0 ≤ L k) (π0 : ℝ≥0∞)
    (hsum : π0 ≤ ∑ i ∈ range nc, ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D ((i : ℝ) / nc) (amp k) (μ k) (σ k)) / nc) :
    π0 ≤ ∫⁻ c, (1 - ∑ k ∈ range (K + 1),
        ENNReal.ofReal (betaLat n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k)))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  exact td_ladder_power_le K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hsum

end GwPaper.Ct
