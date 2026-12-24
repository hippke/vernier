-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TaMain
import GwPaper.TbMain
import GwPaper.TcMain
import GwPaper.TdMain
import GwReach.Design
import GwPaper.TfDefs
import GwPaper.TfRouteHq
import GwPaper.TfRouteChain
import GwPaper.TfRouteMiss
import GwPaper.TfRouteOffset
import GwPaper.TfRoutePower

/-!
# Tf: the certificate route end to end (interface of sub-part Tf, group Ct)

Paper and `docs/lean.md` ("What is assumed"). `tf_route` is `GwReach.design_guarantee` for a ladder of
A3* (BCC) banks with uniform random shifts in the Gaussian model, with the hypotheses `hq`, `hc`, `hmap`, `hmiss`,
`hβ`, `hπ` DISCHARGED by Ta-Td: what remains are
* the model: under H0 every bank statistic is central chi-square (`hnull`; Gaussian stationary noise, `td_law_proj`
  derives it from orthogonal projections), and under source `θ` at orientation `c` the rule template's statistic is
  non-central chi-square with non-centrality at least `ρ²(L_k) × retained power` of its actual phase error
  (`hsig`; signal model `ρ² = 0.24 g L/D²` of the paper, exact timing), the phase error being the cubic-phase
  offset plus a segment error of mean square `≤ amp σ²` (`hZ`); the generator scaling `hgen` (covering mismatch `μ`);
* executor properties: banks contain the rule templates of sources in the box (`hbank`), child maps contain the
  window (`hchild`), child counts (`hcard`), the shift law (`hshift`: uniform on the cube `[0,2)³`), the executed
  thresholds between the tail and the miss thresholds (`hPx`);
* plain numeric inequalities: `hα` (size), `hpow` (left Riemann power sum), the cost recursion.
The instance theorem for the atlas row `smb-b2500_It_1Ct_wopt` (`tf_b2500`, second design: D = 126.53 on the fdd slab
of the executor) and its numeric leaves are in `Tf*.lean` .
## Second design (2026-12-23): changes against the original statement
* Two thresholds (Td's guard): the executed threshold `P.x k` lies in `[xt k, x k]`; H0 tails (size, survivors) at the
  TAIL threshold `xt k = x k (1 - 1.5e-6)`, misses at the MISS threshold `x k` (`cert.py`: tails at `x(1 - guard)`).
* Shift law: `hshift` is the executor's raw law, uniform on the cube `tbCube = [0,2)³` (two BCC cells; `bank.c`), not on a
  BCC fundamental cell `F'` (the arguments `F'`, `hF'`, `hF'm` are gone). The offset variable of `design_guarantee` is
  the shift itself, and `hβ` is Tb's `tb_offset_avg_cube`.
## Proof plan of `tf_route` (package `TfMain`, ~120 lines)
`have hγ : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩` and then
`exact GwReach.design_guarantee P K ν P0 Pθ (volume.restrict (Set.Icc 0 1)) B hB NB hNB
  (fun k => ENNReal.ofReal (GwQ1.chiSf (dk k - 1) (xt k)))
  (tf_hq P K P0 B dk xt hxt (fun k => (hPx k).1) hnull hSm) α hα
  (fun θ k u => ruleT (A k) (O k) hF (sh k u) θ) (tf_hc P K Box A hA O hF sh W hW hbank hchild)
  (D := fun _ => Fin 3 → ℝ) (fun θ k u => sh k u) (fun θ k => hsh k) (fun _ => GwReach.cellUnif volume tbCube)
  (fun θ k hk => hshift k hk)
  (fun θ c k s => tfMissFun (dk k) (x k) (L k) D c (amp k) (μ k) (σ k) (ruleOff (A k) (O k) hF s θ))
  (fun θ c k => tf_hm_shift (A k) (O k) hF hFm θ (dk k) (hdk k) (x k) (L k) D c (amp k) (μ k) (σ k) (hx k) (hL k)
    (hamp k) (hμ k) (hσ k))
  (tf_hmiss P K Box Pθ A hA O hF sh dk hdk x hx (fun k => (hPx k).2) G sg vw ww hw tm L amp μ σ hL hamp hμ hσ D hgen
    Z cZ hZ hsig hSm)
  hmissm (fun k c => tfBetaFun n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k))
  (fun θ c k hk => tf_hbeta (A k) (O k) F hF hFm hFsub hFsup θ n hn (dk k) (hdk k) (x k) (L k) D c (amp k) (μ k)
    (σ k) (hx k) (hL k) (hamp k) (hμ k) (hσ k))
  π0 (tf_hpi K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hpow) c0 a b mch hcard hSm hEm hSvm E Sv hE0 hSv hEs C hC`
(argument order as in `GwReach.design_guarantee`; `tf_hmiss`'s conclusion is `hmiss` with `off θ k u = sh k u` after
beta reduction; adjust implicit/explicit arguments as Lean requires; `hSv` matches with `q k = ofReal (chiSf ..)`
definitionally).
-/

open MeasureTheory Real Finset PruneTree GwReach
open scoped ENNReal NNReal

namespace GwPaper.Ct

-- `ruleT`, `ruleOff`: moved unchanged to `GwPaper.TfDefs`, so that the route packages can use them.

open Classical in
/-- **Headline (Tf): the route.** Size `≤ α` for every shift, power `≥ π` for every source in the box `Box`, expected
H0 cost `≤ C`, for a ladder of A3* banks in the Gaussian model; all certificate inputs except the model, the executor
properties and plain numeric inequalities are proved. -/
theorem tf_route {U N : Type*} [MeasurableSpace U] [MeasurableSpace N]
    (P : RSearch (U × N) (Fin 3 → ℝ)) (K : ℕ)
    (ν : Measure U) [IsProbabilityMeasure ν] (P0 : Measure N) [IsProbabilityMeasure P0]
    (Box : Set (Fin 3 → ℝ)) (Pθ : Box → ℝ → Measure N) [∀ θ c, IsProbabilityMeasure (Pθ θ c)]
    -- stage lattices, rule cells, shifts
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ k, (A k).det ≠ 0) (O : ℕ → Fin 3 → ℝ)
    (F : Set (Fin 3 → ℝ)) (hF : IsFundCell bccHom F) (hFm : MeasurableSet F) (hFsub : F ⊆ truncOct)
    (hFsup : truncOctOpen ⊆ F)
    (sh : ℕ → U → Fin 3 → ℝ) (hsh : ∀ k, Measurable (sh k))
    (hshift : ∀ k ≤ K, ν.map (sh k) = cellUnif volume tbCube)
    -- banks and their counts
    (B : ℕ → U → Finset (Fin 3 → ℝ)) (hB : ∀ k u n, P.bank k (u, n) ⊆ B k u) (NB : ℕ → ℝ≥0∞)
    (hNB : ∀ k ≤ K, ∀ u, ((B k u).card : ℝ≥0∞) ≤ NB k)
    (hbank : ∀ θ ∈ Box, ∀ k ≤ K, ∀ u n, ruleT (A k) (O k) hF (sh k u) θ ∈ P.bank k (u, n))
    -- child windows (executor) and child counts
    (W : ℕ → Set (Fin 3 → ℝ))
    (hW : ∀ k < K, ∀ a ∈ F, ∀ b ∈ F, (A k).mulVec a - (A (k + 1)).mulVec b ∈ W k)
    (hchild : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), ∀ q ∈ P.bank (k + 1) (u, n), q - p ∈ W k →
      q ∈ P.ch k (u, n) p)
    (mch : ℕ → ℕ) (hcard : ∀ k < K, ∀ u n, ∀ p ∈ P.bank k (u, n), (P.ch k (u, n) p).card ≤ mch k)
    -- stage statistics: dof, thresholds (tail `xt` ≤ executed `P.x` ≤ miss `x`), null model
    (dk : ℕ → ℕ) (hdk : ∀ k, 1 ≤ dk k) (xt x : ℕ → ℝ) (hxt : ∀ k, 0 ≤ xt k) (hx : ∀ k, 0 ≤ x k)
    (hPx : ∀ k, xt k ≤ P.x k ∧ P.x k ≤ x k)
    (hnull : ∀ k ≤ K, ∀ u, ∀ v ∈ B k u, P0.map (fun n => P.S k v (u, n)) = GwQ1.chi2 (dk k - 1))
    -- signal model: phase samples, segment errors, generator scaling, non-centrality
    {γs ιs : Type*} (G : ℕ → Finset γs) (sg : ℕ → γs → Finset ιs) (vw : ℕ → γs → ℝ)
    (ww : ℕ → γs → ιs → ℝ) (hw : ∀ k ≤ K, IsWeights (G k) (sg k) (vw k) (ww k)) (tm : ℕ → γs → ιs → ℝ)
    (L amp μ σ : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k) (hamp : ∀ k, 0 ≤ amp k) (hμ : ∀ k, 0 ≤ μ k)
    (hσ : ∀ k, 0 ≤ σ k) (D : ℝ)
    (hgen : ∀ k ≤ K, ∀ y, qform (phaseMetric (G k) (sg k) (vw k) (ww k) (tm k)) ((A k).mulVec y) ≤ amp k * (4 * μ k / 5 * sqn y))
    (Z : ℕ → Box → U → γs → ιs → ℝ) (cZ : ℕ → Box → U → γs → ℝ)
    (hZ : ∀ k ≤ K, ∀ θ u, msPhase (G k) (sg k) (vw k) (ww k) (Z k θ u) (cZ k θ u) ≤ amp k * σ k ^ 2)
    (hsig : ∀ k ≤ K, ∀ (θ : Box) (c : ℝ), c ∈ Set.Icc (0 : ℝ) 1 → ∀ u, ∃ lam : ℝ≥0,
      (Pθ θ c).map (fun n => P.S k (ruleT (A k) (O k) hF (sh k u) θ) (u, n)) = ncxD (dk k) lam ∧
      lamStage (L k) D c * retPow (G k) (sg k) (vw k) (ww k) (fun g i => 2 * π *
        cubicPhase ((θ : Fin 3 → ℝ) - ruleT (A k) (O k) hF (sh k u) θ) (tm k g i) + Z k θ u g i) ≤ lam)
    -- measurability side conditions (as in `design_guarantee`)
    (hSm : ∀ k v, Measurable (P.S k v))
    (hEm : ∀ k, Measurable fun ω => ((evalSet P k ω).card : ℝ≥0∞))
    (hSvm : ∀ k, Measurable fun ω => ((survSet P k ω).card : ℝ≥0∞))
    (hmissm : ∀ (θ : Box) k, k ≤ K → MeasurableSet
      {ω : U × N | P.S k (ruleT (A k) (O k) hF (sh k ω.1) θ) ω < P.x k})
    -- numeric inequalities: size, power (left Riemann sum, offset atoms), cost
    (α : ℝ≥0∞) (hα : NB K * ENNReal.ofReal (GwQ1.chiSf (dk K - 1) (xt K)) ≤ α)
    (n nc : ℕ) (hn : 1 ≤ n) (hnc : 1 ≤ nc) (π0 : ℝ≥0∞)
    (hpow : π0 ≤ ∑ i ∈ range nc, ENNReal.ofReal (1 - ∑ k ∈ range (K + 1),
        betaLat n (dk k) (x k) (L k) D ((i : ℝ) / nc) (amp k) (μ k) (σ k)) / nc)
    (c0 : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) (E Sv : ℕ → ℝ≥0∞) (hE0 : NB 0 ≤ E 0)
    (hSv : ∀ k ≤ K, NB k * ENNReal.ofReal (GwQ1.chiSf (dk k - 1) (xt k)) ≤ Sv k ∨ E k ≤ Sv k)
    (hEs : ∀ k < K, (mch k : ℝ≥0∞) * Sv k ≤ E (k + 1)) (C : ℝ≥0∞)
    (hC : c0 + ∑ k ∈ range (K + 1), (a k * E k + b k * Sv k) ≤ C) :
    (∀ u, P0 {n | (u, n) ∈ ralarm P K} ≤ α) ∧
    (∀ θ : Box, π0 ≤ ∫⁻ c, (ν.prod (Pθ θ c)) (ralarm P K) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    ∫⁻ ω, opCost P K c0 a b ω ∂(ν.prod P0) ≤ C := by
  have hγ : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩
  exact GwReach.design_guarantee P K ν P0 Pθ (volume.restrict (Set.Icc 0 1)) B hB NB hNB
    (fun k => ENNReal.ofReal (GwQ1.chiSf (dk k - 1) (xt k)))
    (tf_hq P K P0 B dk xt hxt (fun k => (hPx k).1) hnull hSm) α hα
    (fun θ k u => ruleT (A k) (O k) hF (sh k u) θ) (tf_hc P K Box A hA O hF sh W hW hbank hchild)
    (D := fun _ => Fin 3 → ℝ) (fun θ k u => sh k u) (fun θ k => hsh k) (fun _ => GwReach.cellUnif volume tbCube)
    (fun θ k hk => hshift k hk)
    (fun θ c k s => tfMissFun (dk k) (x k) (L k) D c (amp k) (μ k) (σ k) (ruleOff (A k) (O k) hF s θ))
    (fun θ c k => tf_hm_shift (A k) (O k) hF hFm θ (dk k) (hdk k) (x k) (L k) D c (amp k) (μ k) (σ k) (hx k) (hL k)
      (hamp k) (hμ k) (hσ k))
    (tf_hmiss P K Box Pθ A hA O hF sh dk hdk x hx (fun k => (hPx k).2) G sg vw ww hw tm L amp μ σ hL hamp hμ hσ D hgen
      Z cZ hZ hsig hSm)
    hmissm (fun k c => tfBetaFun n (dk k) (x k) (L k) D c (amp k) (μ k) (σ k))
    (fun θ c k hk => tf_hbeta (A k) (O k) F hF hFm hFsub hFsup θ n hn (dk k) (hdk k) (x k) (L k) D c (amp k) (μ k)
      (σ k) (hx k) (hL k) (hamp k) (hμ k) (hσ k))
    π0 (tf_hpi K n nc hn hnc dk hdk x L amp μ σ D hx hL π0 hpow) c0 a b mch hcard hSm hEm hSvm E Sv hE0 hSv hEs C hC

end GwPaper.Ct
