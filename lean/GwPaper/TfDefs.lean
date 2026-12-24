-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.TbDefs
import GwReach.Shift

/-!
# Tf: definitions of the route and of the instance `smb-b2500_It_1Ct_wopt` (sub-part Tf, group Ct)

* `ruleT`, `ruleOff` (moved here unchanged from `TfMain.lean`, so that the route packages can use them; the statement of
  `tf_route` is unchanged): the rule template of a source on the stage lattice `O + A (bccHom ℤ³ + s)` and its c-space
  offset.
* The instance (atlas row `smb-b2500_It_1Ct_wopt`), SECOND design
  (2026-12-23, every constant matched to the CURRENT executor): stage generators `tfA k` (the executor's upper-triangular
  A3* generators, `twins_bank.lattice_gen`, float64 values as exact dyadic rationals; stage 0 with the f-contraction
  0.998020269 of the plan), the parameter box `tfBox` (f in [20, 1500] Hz, fd in [-1500/τ, 0], fdd in [0, 5·1500/τ²],
  τ = 10414008000 s; `rect_at_fmax`), the box centre `tfO` (bank origin of both stages and the centre track of every
  tile: `dechirp: tile_centre`, one tile in fd and fdd), the executor's padded regions (`tfPadO k`), the child window
  `tfWin` (outer Minkowski ellipsoid of children.c), the stage data (dof `2·tfDk k`; MISS thresholds `tfX k` and TAIL
  thresholds `tfXt k = tfX k (1 - 1.5e-6)` (`cert.THRESH_GUARD_CERT`: the executed threshold lies in between); spans
  `tfL k`; mismatches `tfMu k`; amplification `tfAmp = 1 + 1e-6`), and the EXECUTED segment phase errors:
  `sigmaE 4 (tfY k) (tfZ k) ≤ tfSig k` with `P = 4` (the spectra's bins, nearest-bin reads), `tfY = 2 / 1` (executed
  fd-column spacing `y/T_seg²`: 405031 coarse / 50751 fine columns over the widened fd range), `tfZ = 1 / 0.02` (fdd
  residual `z/(2 T_seg³)`): the spectra have ONE fdd column at the tile centre `fdd_c = tfO 2`, so `z` is small only
  for templates in the slab `|fdd - fdd_c| ≤ tfDzT = 3.7e-20`; the sources of the power claim are the box slab
  `tfBoxZ` (`|fdd - fdd_c| ≤ tfDz = 3.3e-20`, 0.095 % of the fdd range; their rule templates lie in the template slab,
  `TfInstSlab`). Depth `tfDepth = 126.53` (largest D with 2 decimals that the power checker certifies; the row's
  certificate says 133.70). Bank counts: exact rational packing bounds rounded UP to 10 significant digits.
Every constant is an exact rational.
-/

open MeasureTheory Real Set Finset Matrix
open scoped ENNReal NNReal

noncomputable section

namespace GwPaper.Ct

/-- The rule template of a source at parameter `θ` on the stage lattice `O + A (bccHom j + s)` with shift `s`:
the lattice point whose (shifted, mapped) rule cell `F` contains `θ`. -/
noncomputable def ruleT (A : Matrix (Fin 3) (Fin 3) ℝ) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (s θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  O + A.mulVec (bccHom (GwReach.cellIdx hF (A⁻¹.mulVec (θ - O) - s)) + s)

/-- Its c-space offset (uniform on `F` under a uniform shift, `tb_offset_avg`). -/
noncomputable def ruleOff (A : Matrix (Fin 3) (Fin 3) ℝ) (O : Fin 3 → ℝ) {F : Set (Fin 3 → ℝ)}
    (hF : GwReach.IsFundCell bccHom F) (s θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  GwReach.cellRep hF (A⁻¹.mulVec (θ - O) - s)

/-! ## The instance `smb-b2500_It_1Ct_wopt` -/

/-- Stage-indexed value: `a` at stage 0, `b` at every later stage. -/
def tfTwo {α : Type*} (a b : α) : ℕ → α := fun k => if k = 0 then a else b

@[simp] lemma tfTwo_zero {α : Type*} (a b : α) : tfTwo a b 0 = a := rfl
@[simp] lemma tfTwo_one {α : Type*} (a b : α) : tfTwo a b 1 = b := rfl

/-- Stage-0 generator (semicoherent metric, N = 9, L = 21289128.9 s, μ = 0.0645; f-column contracted). -/
def tfA0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1996385033865021 / 37778931862957161709568 : ℝ), 0, (-2281916320466543 / 37778931862957161709568 : ℝ);
     0, (171499523586021 / 19807040628566084398385987584 : ℝ), 0;
     0, 0, (8545253488162301 / 2658455991569831745807614120560689152 : ℝ)]

/-- Stage-1 generator (coherent metric, T = 31342328.7 s, μ = 0.0496). -/
def tfA1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(4235384290058877 / 1208925819614629174706176 : ℝ), 0, (-2426121138302699 / 302231454903657293676544 : ℝ);
     0, (8780658489313741 / 10141204801825835211973625643008 : ℝ), 0;
     0, 0, (6951679679410925 / 21267647932558653966460912964485513216 : ℝ)]

/-- Stage generators. -/
def tfA : ℕ → Matrix (Fin 3) (Fin 3) ℝ := tfTwo tfA0 tfA1

/-- Spin-down age `τ` (s) of the box rules. -/
def tfTau : ℝ := 10414008000

/-- Lower corner of the parameter box (f, fd, fdd). -/
def tfLo : Fin 3 → ℝ := ![20, -(1500 / tfTau), 0]

/-- Upper corner of the parameter box. -/
def tfHi : Fin 3 → ℝ := ![1500, 0, 5 * 1500 / tfTau ^ 2]

/-- The parameter box of the search (the sources of the power claim). -/
def tfBox : Set (Fin 3 → ℝ) := {θ | ∀ d, θ d ∈ Icc (tfLo d) (tfHi d)}

/-- Bank origin of both stages: the box centre. -/
def tfO : Fin 3 → ℝ := fun d => (tfLo d + tfHi d) / 2

/-- Stage-0 executor pads (exact differences of the float64 region bounds and the box). -/
def tfPadO0 : Fin 3 → ℝ :=
  ![(394627 / 4398046511104 : ℝ), (6135753485554743 / 633825300114114700748351602688 : ℝ),
    (4776941921124525 / 1329227995784915872903807060280344576 : ℝ)]

/-- Stage-1 executor pads. -/
def tfPadO1 : Fin 3 → ℝ :=
  ![(2756309 / 281474976710656 : ℝ), (2454268658664517 / 2535301200456458802993406410752 : ℝ),
    (104669328872575573533191 / 286413934283508623473900736852234555149516800 : ℝ)]

/-- The executor's padded bank regions are `[tfLo - tfPadO k, tfHi + tfPadO k]`. -/
def tfPadO : ℕ → Fin 3 → ℝ := tfTwo tfPadO0 tfPadO1

-- The raw shift law of the executor (`2 u`, `u` uniform on `[0,1)³`, `bank.c vn_bank_realise`) is the cube
-- `tbCube = [0,2)³` of `GwPaper.TbDefs` (two BCC cells); the first design's `tfCube` is replaced by it.

/-- Half-width of the source slab around the tile's fdd centre (Hz/s²). -/
def tfDz : ℝ := 33 / 10 ^ 21

/-- The sources of the power claim: the box slab `|fdd - fdd_c| ≤ tfDz` (the executor's segment spectra have one fdd
column at `fdd_c = tfO 2`, so the segment phase error is small only near it; see the design notes of part Tf, second design). -/
def tfBoxZ : Set (Fin 3 → ℝ) := {θ | θ ∈ tfBox ∧ |θ 2 - tfO 2| ≤ tfDz}

/-- Half-width of the template slab: `tfDz` plus the fdd extent `|tfA k 2 2| ≤ 3.3e-21` of the rule cell. -/
def tfDzT : ℝ := 37 / 10 ^ 21

/-- Executed fd-column spacing of the segment spectra in units of `1/T_seg²` (coarse, fine). -/
def tfY : ℕ → ℝ := tfTwo 2 1

/-- Executed fdd residual bound in units of `1/(2 T_seg³)`: `2 · tfDzT · T_seg³ ≤ tfZ k` (0.979 / 0.0153). -/
def tfZ : ℕ → ℝ := tfTwo 1 (1 / 50)

/-- Amplification of the metric and the segment error (covers the discrete-sample factor and float rounding). -/
def tfAmp : ℕ → ℝ := fun _ => 1 + 1 / 10 ^ 6

/-- `tfA1⁻¹ * tfA0`, exactly (upper triangular). -/
def tfK : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(21294773694560224 / 1411794763352959 : ℝ), 0,
       (51932467249941500586286583126656 / 9814344967899520747950975677075 : ℝ);
     0, (87807756076042752 / 8780658489313741 : ℝ), 0;
     0, 0, (68362027905298408 / 6951679679410925 : ℝ)]

/-- The executor's pencil parameter of the outer Minkowski ellipsoid (children.c, float64, exact). -/
def tfT : ℝ := 3098178662187707 / 281474976710656

/-- The child enclosure in the stage-1 c-space: `(1 + 1/t) (5/4) K Kᵀ + (1 + t) (5/4) I`. -/
def tfE : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + 1 / tfT) • ((5 / 4 : ℝ) • (tfK * tfK.transpose)) + (1 + tfT) • ((5 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- The child window (support form of the ellipsoid `{z : (A₁⁻¹ z)ᵀ tfE⁻¹ (A₁⁻¹ z) ≤ 1}`). -/
def tfWin : Set (Fin 3 → ℝ) :=
  {z | ∀ a : Fin 3 → ℝ, (∑ i, a i * (tfA1⁻¹ *ᵥ z) i) ^ 2 ≤ qform tfE a}

/-- Dominating matrix factor of the child-count bound (`R Rᵀ ≥ (1 + 1/t₂) tfE + (1 + t₂)(5/4) I`, `t₂ = 12.59`). -/
def tfR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(809214765381 / 40000000000 : ℝ), 0, 0;
     0, (1678817489063 / 125000000000 : ℝ), 0;
     (94647453283 / 25000000000 : ℝ), 0, (6348092362347 / 500000000000 : ℝ)]

/-- Child-count pencil parameter. -/
def tfT2 : ℝ := 1259 / 100

/-- Half the degrees of freedom (dof 36 and 4). -/
def tfDk : ℕ → ℕ := tfTwo 18 2

/-- Miss thresholds (the plan's `select.x`). -/
def tfX : ℕ → ℝ := tfTwo (85471065 / 10 ^ 6) (13085554122172692 / 10 ^ 14)

/-- Tail thresholds `x (1 - 1.5e-6)` (`cert.THRESH_GUARD_CERT`; the executed threshold lies in `[tfXt k, tfX k]`). -/
def tfXt : ℕ → ℝ := fun k => tfX k * (1 - 15 / 10 ^ 7)

/-- Sub-spans `L_k` (s). -/
def tfL : ℕ → ℝ := tfTwo (2128912891294515 / 10 ^ 8) (31342328677391477 / 10 ^ 9)

/-- Lattice mismatches. -/
def tfMu : ℕ → ℝ := tfTwo (6451041062917685 / 10 ^ 17) (4958352077405808 / 10 ^ 17)

/-- Segment phase errors (radians RMS): rational upper bounds of the executed `sigmaE 4 (tfY k) (tfZ k)`
(0.343605 / 0.255610, `TfLeafSig`). -/
def tfSig : ℕ → ℝ := tfTwo (3437 / 10 ^ 4) (2557 / 10 ^ 4)

/-- Depth certified by the instance (the row's certificate: 133.70). -/
def tfDepth : ℝ := 12653 / 100

/-- Bank counts: the exact rational parity packing bounds of the executor's padded regions (2506413418052558598528,
3717134200912141494582133) rounded UP to 10 significant digits. -/
def tfNB : ℕ → ℕ := tfTwo (2506413419 * 10 ^ 12) (3717134201 * 10 ^ 15)

/-- Child bound `m_max` of the plan (`bank.m_max`, enforced by the executor). -/
def tfMch : ℕ → ℕ := tfTwo 4290 0

/-- Fixed price `c0` (`lean_inputs.fixed_b`). -/
def tfC0 : ℝ≥0∞ := ENNReal.ofReal (12176496872496484 * 10 ^ 5)

/-- Per-template prices `a_k` (`lean_inputs.per_stage_rates`). -/
def tfRate : ℕ → ℝ≥0∞ :=
  tfTwo (ENNReal.ofReal (3755060585103755 / 10 ^ 14)) (ENNReal.ofReal (11709891100011711 / 10 ^ 12))

/-- The row's cost `C_incl`. -/
def tfCost : ℝ≥0∞ := ENNReal.ofReal (13453455701245933 * 10 ^ 8)

end GwPaper.Ct

namespace GwPaper.Ct

/-- The per-stage miss function of the route (the `m` of `design_guarantee`): at orientation `c ∈ [0,1]` the
non-central chi-square CDF at the retained non-centrality of the c-space offset `δ` (`t = sqn δ / (5/4)`), else 1. -/
noncomputable def tfMissFun (d : ℕ) (x L D c amp μ σ : ℝ) (δ : Fin 3 → ℝ) : ℝ≥0∞ :=
  if c ∈ Set.Icc (0 : ℝ) 1 then
    ENNReal.ofReal (ncCdf d (lamStage L D c * retCos2 (latMis amp μ σ (sqn δ / (5 / 4)))) x)
  else 1

/-- The per-stage certified miss of the route (the `β` of `design_guarantee`). -/
noncomputable def tfBetaFun (n d : ℕ) (x L D c amp μ σ : ℝ) : ℝ≥0∞ :=
  if c ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (betaLat n d x L D c amp μ σ) else 1

end GwPaper.Ct
