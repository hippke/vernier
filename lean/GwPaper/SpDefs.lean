-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.OpDefs
import GwPaper.ScDefs
import GwPaper.SdDefs
import GwPaper.SbDefs

/-!
# Sp: Theorem S2 under the physical prior — certificate data, d = 2 cap family and kernel checker
(fully defined, no sorry)

Targets `GwPaper.Op.S2PhysCertAt D Cmax` (OpDefs); with `Op.op_s2_phys_of_cert` this gives Theorem S2 for the
physical orientation prior (`ψ`, `φ₀`, `cos ι` uniform).

## The d = 2 cap family (plain caps, no obstacle)
For `t > 0` the ideal profile is `spProfP λ t u = ell2 λ (min u t)` (`≤ ell2 λ u` for `u ≥ 0`, `ell2` increasing).
It has a kink at `u = t`; the admissible (`Op.Prof2`, `C¹`) member of the family is the smoothed profile
`spCapH λ t η u = e^{-λ/2} + ∫_0^u spCapG`, `spCapG = clamp(u/η) clamp((t-u)/η) ℓ₂'(u)`
(`ℓ₂' = spEll2D`, `ell2 λ = e^{-λ/2} sbBesF 0 (λu/4)`, `ℓ₂' = e^{-λ/2} (λ/4) sbBesF 1 (λu/4)`): `spCapG` is continuous,
zero for `u ≤ 0` and `u ≥ t`, and `0 ≤ spCapG ≤ ℓ₂'·1_{u ≤ t}`. Hence `spCapH` is `C¹`, constant outside `[0,t]`,
`e^{-λ/2} ≤ spCapH ≤ spProfP` on `[0,∞)`, its mass loses at most `2η ℓ₂'(t)`, and its second moment and energy are at
most those of the ideal profile.

## Closed forms (`μ = λ/2`, `x = t/2`, `G_0 = 1`, `G_{k+1} = 1 - chiSf k t`, `spG`)
* mass   `∫_{Ioi 0} spProfP ρ₂ = Σ_k poisW μ k · G_k`        (antitone in `λ`, also every truncation: Abel, GwQ9)
* second `∫_{Ioi 0} spProfP² ρ₂ = e^{-λ} Σ_k a_k μ^k G_k`,  `a_k = C(2k,k)/k! = (2k)!/k!³` (`spA`)
* energy `∫_{Ioc 0 t} 4u ℓ₂'² ρ₂ = e^{-λ} Σ_k cE2_k μ^{k+2} (1 - chiSf (k+1) t)`, `cE2_k = 2(2k+2)!/((k+1)! k! (k+2)!)`
(`ell2 ρ₂ = Σ poisW μ k densF k`, Cauchy squares of `sbBesF 0`, `sbBesF 1` with Vandermonde).
Bounds for `λ ∈ [λlo, λhi]` (`spMassBound`, `spSqBound`, `spEnBound`): mass at `λhi` truncated (lower);
second moment and energy `e^{-λlo} × (series at λhi, truncated, + twice the last term bound)`, valid when the term
ratio at `K` is `≤ 1/2` (ratios decrease in `k`).

## The checker (fixed point, `ℕ` only, same primitives as Sc: `scExp`, `scPrec`, `scNT`, `scJ`, `scK`, `scPowFacHi`)
* `spPois`: `A ≤ q Σ_{j<J} μ^{j+1}/(j+1)! (1 - chiSf j t)`; mass lower bound `(q + A)/EmU`.
* `spUpLoop o rn rd`: generic upper loop `S ≥ q Σ_{k<K} c_k (1 - chiSf (k+o) t)`, `c_{k+1} = c_k rn(k) μ / rd(k)`;
  returns `(S, c_K)` with `c_K ≥ q coef_K`. Energy: `o = 1`, `c_0 = 2μ²`, `rn = (2k+4)(2k+3)`, `rd = (k+2)(k+1)(k+3)`.
  Second moment (without its `k = 0` term `1`): `o = 0`, `c_0 = 2μ`, `rn = 2(2j+3)`, `rd = (j+2)²`.
* `spProfNums λlo λhi t = some (mLo, sqHi, enHi)`; `spProfOk` adds the strict test `m < mLo` (room for the smoothing).
* `spCheckEdge`: trivial branch, or side conditions, both profiles, and Sc's square-root-free tangent tests
  `scTanOk1`, `scTanOk2` with `H0 = mR mL`, `E = eR sL + sR eL`.

## Certificate format (Sd's, with physical edges)
`SpEdge` = Sd's edge fields (`a b i mbB wN … uN sZ`) + two λ boxes (`/2^32`), two thresholds `tR = tRN/tRD`,
`tL = tLN/tLD`, the six profile numbers (`/2^40`) and `p0N/1000`. `SpCert.toSd` forgets the physical fields (shadow
`SdEdge`s), so Sd's head, packing and suffix checks and their soundness lemmas are reused verbatim;
`spCheckEdgeLocal` checks the physical λ clauses: `lamRGW mb (Dn/Dd) (i/M) = 3 mb (M+i)⁴ Dd² / (118400 M⁴ Dn²)`,
`lamLGW … = 3 mb (M-i)⁴ Dd² / (118400 M⁴ Dn²)` (`i ≤ M`).
-/

set_option linter.unusedVariables false

open Real Finset GwQ1 MeasureTheory Set

namespace GwPaper.Sp

open GwPaper.Op GwPaper.Sg

/-! ## Real functions (noncomputable) -/

section RealDefs

noncomputable section

/-- `G_0 = 1`, `G_{k+1} = 1 - chiSf k t` (regularised lower gamma `P(k+1, t/2)`; `G_0 = 1` by convention). -/
def spG : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, t => 1 - chiSf k t

/-- Derivative of `ell2 λ` in `u`: `e^{-λ/2} (λ/4) Σ_k (λu/4)^k/(k!(k+1)!)`. -/
def spEll2D (lam u : ℝ) : ℝ := Real.exp (-lam / 2) * (lam / 4) * sbBesF 1 (lam * u / 4)

/-- Ideal plain cap profile `ell2 λ (min u t)`. -/
def spProfP (lam t u : ℝ) : ℝ := ell2 lam (min u t)

/-- Mass of the ideal profile under χ²₂. -/
def spMassIdeal (lam t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), spProfP lam t u * rho2 u

/-- Second moment of the ideal profile under χ²₂. -/
def spSqIdeal (lam t : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), spProfP lam t u ^ 2 * rho2 u

/-- Gradient energy of the ideal profile (`ℓ₂'` below the kink, `0` beyond). -/
def spEnIdeal (lam t : ℝ) : ℝ := ∫ u in Ioc (0 : ℝ) t, 4 * u * spEll2D lam u ^ 2 * rho2 u

/-- Energy coefficient `cE2_k = 2 (2k+2)! / ((k+1)! k! (k+2)!)` (`cE2_0 = 2`). -/
def spCE2 (k : ℕ) : ℝ :=
  2 * ((2 * k + 2).factorial : ℝ) / (((k + 1).factorial : ℝ) * (k.factorial : ℝ) * ((k + 2).factorial : ℝ))

/-- Second-moment coefficient `a_k = (2k)! / k!³ = C(2k,k)/k!` (`a_0 = 1`, `a_1 = 2`). -/
def spA (k : ℕ) : ℝ := ((2 * k).factorial : ℝ) / ((k.factorial : ℝ) ^ 3)

/-- Lower bound of the mass for `λ ≤ λhi`: the truncated Poisson mixture at `λhi`. -/
def spMassBound (J : ℕ) (lamHi t : ℝ) : ℝ :=
  ∑ k ∈ range (J + 1), poisW (lamHi / 2) k * spG k t

/-- Upper bound of the energy for `λ ∈ [λlo, λhi]` (valid when the tail ratio at `K` is `≤ 1/2`). -/
def spEnBound (K : ℕ) (lamLo lamHi t : ℝ) : ℝ :=
  Real.exp (-lamLo) *
    (∑ k ∈ range K, spCE2 k * (lamHi / 2) ^ (k + 2) * (1 - chiSf (k + 1) t)
      + 2 * (spCE2 K * (lamHi / 2) ^ (K + 2) * ((t / 2) ^ (K + 2) / ((K + 2).factorial : ℝ))))

/-- Upper bound of the second moment for `λ ∈ [λlo, λhi]` (valid when the tail ratio at `K` is `≤ 1/2`). -/
def spSqBound (K : ℕ) (lamLo lamHi t : ℝ) : ℝ :=
  Real.exp (-lamLo) *
    (1 + ∑ j ∈ range K, spA (j + 1) * (lamHi / 2) ^ (j + 1) * (1 - chiSf j t)
      + 2 * (spA (K + 1) * (lamHi / 2) ^ (K + 1) * ((t / 2) ^ (K + 1) / ((K + 1).factorial : ℝ))))

/-- Term ratio of the energy tail at `k`: `(2k+4)(2k+3) μ x / ((k+2)(k+1)(k+3)(k+3))`. -/
def spEnRatio (k : ℕ) (mu x : ℝ) : ℝ :=
  (2 * k + 4) * (2 * k + 3) * mu * x / ((k + 2) * (k + 1) * (k + 3) * (k + 3))

/-- Term ratio of the second-moment tail at `j`: `2(2j+3) μ x / (j+2)³`. -/
def spSqRatio (j : ℕ) (mu x : ℝ) : ℝ := 2 * (2 * j + 3) * mu * x / ((j + 2) * (j + 2) * (j + 2))

/-- Continuous derivative profile of the smoothed plain cap. -/
def spCapG (lam t η u : ℝ) : ℝ := sbClamp (u / η) * sbClamp ((t - u) / η) * spEll2D lam u

/-- The smoothed plain cap profile (a `C¹` function on `ℝ`). -/
def spCapH (lam t η u : ℝ) : ℝ := Real.exp (-lam / 2) + ∫ v in (0 : ℝ)..u, spCapG lam t η v

end

end RealDefs

/-! ## Fixed-point loops (computable, `ℕ` only) -/

/-- Mass loop. Parameters `μ = an/ad`, `x = xn/xd`, `EL ≤ q e^x ≤ EU`. State: index `j`,
`w ≤ q μ^{j+1}/(j+1)!`, `xp ≥ q x^j/j!`, `T ≥ q Σ_{i ≤ j} x^i/i!`, `acc`. Adds `w P / q` with
`P = (EL - T) q / EU ≤ q (1 - chiSf j t)`. -/
def spPoisLoop (q an ad xn xd EL EU : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ acc => acc)
    (fun _ ih j w xp T acc =>
      let P := (EL - T) * q / EU
      let xp' := xp * xn / (xd * (j + 1)) + 1
      ih (j + 1) (w * an / (ad * (j + 2))) xp' (T + xp') (acc + w * P / q))

/-- `A ≤ q Σ_{j<J} μ^{j+1}/(j+1)! (1 - chiSf j t)` (start `w = ⌊q μ⌋`, `xp = q`, `T = q`). -/
def spPois (q an ad xn xd EL EU J : ℕ) : ℕ :=
  spPoisLoop q an ad xn xd EL EU J 0 (q * an / ad) q q 0

/-- Generic upper loop. Parameters `μ = an/ad`, `x = xn/xd`, `EL ≤ q e^x ≤ EU`, offset `o`, coefficient ratio
`c_{k+1} = c_k · rn k · μ / rd k`. State: index `k`, `c ≥ q c_k`, `xl ≤ q x^{k+o}/(k+o)!`,
`T ≤ q Σ_{i ≤ k+o} x^i/i!`, `acc`. Adds `c P / q + 1` with `P = (EU - T) q / EL + 1 ≥ q (1 - chiSf (k+o) t)`.
Returns `(acc, c)`. -/
def spUpLoop (q an ad xn xd EL EU o : ℕ) (rn rd : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ c _ _ acc => (acc, c))
    (fun _ ih k c xl T acc =>
      let P := (EU - T) * q / EL + 1
      let xl' := xl * xn / (xd * (k + o + 1))
      ih (k + 1) (c * (rn k * an) / (rd k * ad) + 1) xl' (T + xl') (acc + c * P / q + 1))

/-- Energy coefficient ratio numerator `(2k+4)(2k+3)`. -/
def spRnE (k : ℕ) : ℕ := (2 * k + 4) * (2 * k + 3)
/-- Energy coefficient ratio denominator `(k+2)(k+1)(k+3)`. -/
def spRdE (k : ℕ) : ℕ := (k + 2) * (k + 1) * (k + 3)
/-- Second-moment coefficient ratio numerator `2(2j+3)`. -/
def spRnQ (j : ℕ) : ℕ := 2 * (2 * j + 3)
/-- Second-moment coefficient ratio denominator `(j+2)²`. -/
def spRdQ (j : ℕ) : ℕ := (j + 2) * (j + 2)

/-- `(S, c)`: `S ≥ q Σ_{k<K} cE2_k μ^{k+2} (1 - chiSf (k+1) t)`, `c ≥ q cE2_K μ^{K+2}`
(start `c = ⌈2 q μ²⌉`, `xl = ⌊q x⌋`, `T = q + xl`). -/
def spEn (q an ad xn xd EL EU K : ℕ) : ℕ × ℕ :=
  let xl := q * xn / xd
  spUpLoop q an ad xn xd EL EU 1 spRnE spRdE K 0 (2 * q * (an * an) / (ad * ad) + 1) xl (q + xl) 0

/-- `(S, c)`: `S ≥ q Σ_{j<K} a_{j+1} μ^{j+1} (1 - chiSf j t)`, `c ≥ q a_{K+1} μ^{K+1}`
(start `c = ⌈2 q μ⌉`, `xl = q`, `T = q`). -/
def spSq (q an ad xn xd EL EU K : ℕ) : ℕ × ℕ :=
  spUpLoop q an ad xn xd EL EU 0 spRnQ spRdQ K 0 (2 * q * an / ad + 1) q q 0

/-- Tail test `rn K μ x ≤ rd K (K+o+2) / 2` in integers (`μ = an/ad`, `x = xn/xd`). -/
def spTailOk (o : ℕ) (rn rd : ℕ → ℕ) (an ad xn xd K : ℕ) : Bool :=
  Nat.ble (2 * (rn K * an * xn)) (rd K * (K + o + 2) * (ad * xd))

/-! ## One profile -/

/-- Bounds `some (mLo, sqHi, enHi)` with, for every `λ ∈ [λlo, λhi]`, `mLo ≤ spMassIdeal λ t`,
`spSqIdeal λ t ≤ sqHi`, `spEnIdeal λ t ≤ enHi`; `none` if an exponential or a tail test fails. -/
def spProfNums (lamLo lamHi t : ℚ) : Option (ℚ × ℚ × ℚ) :=
  let p := scPrec lamHi
  let q := Nat.pow 2 p
  let N := scNT p
  let lln := scQN lamLo
  let lld := lamLo.den
  let lhn := scQN lamHi
  let lhd := lamHi.den
  let tn := scQN t
  let td := t.den
  let J := scJ lamHi
  let K := scK lamHi t
  match scExp q N lhn (2 * lhd), scExp q N tn (2 * td), scExp q N lln lld with
  | some (_, EmU), some (ExL, ExU), some (ElL, _) =>
    if 0 < EmU ∧ 0 < ExL ∧ 0 < ElL ∧ spTailOk 1 spRnE spRdE lhn (2 * lhd) tn (2 * td) K = true ∧
        spTailOk 0 spRnQ spRdQ lhn (2 * lhd) tn (2 * td) K = true then
      let A := spPois q lhn (2 * lhd) tn (2 * td) ExL ExU J
      let SE := spEn q lhn (2 * lhd) tn (2 * td) ExL ExU K
      let SQ := spSq q lhn (2 * lhd) tn (2 * td) ExL ExU K
      let xuE := scPowFacHi q tn (2 * td) (K + 2)
      let xuQ := scPowFacHi q tn (2 * td) (K + 1)
      some (((q + A : ℕ) : ℚ) / EmU,
        ((q + SQ.1 + 2 * (SQ.2 * xuQ / q + 1) : ℕ) : ℚ) / ElL,
        ((SE.1 + 2 * (SE.2 * xuE / q + 1) : ℕ) : ℚ) / ElL)
    else none
  | _, _, _ => none

/-- Profile test: side conditions and `m < mLo`, `sqHi ≤ sq`, `enHi ≤ e`. Sound (SpProfSound):
`∀ λ ∈ [λlo, λhi], ∃ H, Prof2 λ H ∧ m ≤ mass2 H ∧ sq2 H ≤ sq ∧ en2 H ≤ e`. -/
def spProfOk (lamLo lamHi t m sq e : ℚ) : Bool :=
  if 0 ≤ lamLo ∧ 0 < t then
    match spProfNums lamLo lamHi t with
    | some (mL, sH, eH) => decide (m < mL ∧ sH ≤ sq ∧ eH ≤ e)
    | none => false
  else false

/-! ## Edges -/

/-- One physical certificate edge in compact natural-number form (module header). -/
structure SpEdge where
  a : ℕ
  b : ℕ
  i : ℕ
  mbB : ℕ
  wN : ℕ
  lamRLoN : ℕ
  lamRHiN : ℕ
  lamLLoN : ℕ
  lamLHiN : ℕ
  tRN : ℕ
  tRD : ℕ
  tLN : ℕ
  tLD : ℕ
  mRN : ℕ
  mLN : ℕ
  sRN : ℕ
  sLN : ℕ
  eRN : ℕ
  eLN : ℕ
  p0N : ℕ
  uN : ℕ
  sZ : ℤ
  deriving Repr

/-- The rational edge (`Op.EdgePhysQ`) of a compact edge. -/
def SpEdge.toEdgePhysQ (r : SpEdge) : EdgePhysQ where
  lamRLo := mkRat r.lamRLoN (2 ^ 32)
  lamRHi := mkRat r.lamRHiN (2 ^ 32)
  lamLLo := mkRat r.lamLLoN (2 ^ 32)
  lamLHi := mkRat r.lamLHiN (2 ^ 32)
  mR := mkRat r.mRN (2 ^ 40)
  mL := mkRat r.mLN (2 ^ 40)
  sR := mkRat r.sRN (2 ^ 40)
  sL := mkRat r.sLN (2 ^ 40)
  eR := mkRat r.eRN (2 ^ 40)
  eL := mkRat r.eLN (2 ^ 40)
  p0 := mkRat r.p0N 1000
  cF := lamCert / (r.mbB : ℚ)
  u := mkRat (-(r.uN : ℤ)) (2 ^ 40)
  sAct := mkRat r.sZ (2 ^ 40)

/-- Edge test on rational data with the two cap thresholds `tR`, `tL`. -/
def spCheckEdgeQ (e : EdgePhysQ) (tR tL : ℚ) : Bool :=
  if e.u ≤ 0 ∧ e.u + e.sAct ≤ 0 then true
  else if 0 ≤ e.mR ∧ 0 ≤ e.mL ∧ 0 ≤ e.sR ∧ 0 ≤ e.sL ∧ 0 ≤ e.eR ∧ 0 ≤ e.eL ∧ 0 < e.p0 ∧ e.p0 < 1 ∧
      0 ≤ e.cF then
    let H0 := e.mR * e.mL
    let E := e.eR * e.sL + e.sR * e.eL
    spProfOk e.lamRLo e.lamRHi tR e.mR e.sR e.eR && spProfOk e.lamLLo e.lamLHi tL e.mL e.sL e.eL &&
      scTanOk1 e.p0 e.cF e.u E && scTanOk2 e.p0 e.cF H0 e.sAct E
  else false

/-- **The physical edge checker** (sound: `spCheckEdge r = true → EdgePhysValid r.toEdgePhysQ`). -/
def spCheckEdge (r : SpEdge) : Bool :=
  spCheckEdgeQ r.toEdgePhysQ (mkRat r.tRN r.tRD) (mkRat r.tLN r.tLD)

/-! ## Certificates -/

/-- Shadow `SdEdge` (dual data only; the isotropic fields are zero and never used). -/
def SpEdge.toSd (r : SpEdge) : SdEdge := ⟨r.a, r.b, r.i, r.mbB, r.wN, 0, 0, 0, 1, 0, 0, r.uN, r.sZ⟩

/-- A physical-prior Theorem S2 certificate (Sd's fields, physical edges). -/
structure SpCert where
  Dn : ℕ
  Dd : ℕ
  Cn : ℕ
  mbs : List ℕ
  M : ℕ
  wCap : ℕ
  wDen : ℕ
  bins : List (List SpEdge)
  nuN : List ℕ
  UN : ℕ
  DnegN : ℕ
  LN : ℕ
  LD : ℕ

/-- The shadow Sd certificate (same dual data). -/
def SpCert.toSd (c : SpCert) : SdCert :=
  ⟨c.Dn, c.Dd, c.Cn, c.mbs, c.M, c.wCap, c.wDen, c.bins.map (List.map SpEdge.toSd), c.nuN, c.UN, c.DnegN,
    c.LN, c.LD⟩

/-- All edges. -/
def SpCert.edges (c : SpCert) : List SpEdge := c.bins.flatten

/-- `mb (M+i)⁴` (right-circular bracket). -/
def spRpoly (M i mb : ℕ) : ℕ := mb * ((M + i) * (M + i) * ((M + i) * (M + i)))

/-- `mb (M-i)⁴` (left-circular bracket; natural subtraction, used for `i ≤ M`). -/
def spLpoly (M i mb : ℕ) : ℕ := mb * ((M - i) * (M - i) * ((M - i) * (M - i)))

/-- Local clauses of one edge of bin `i`: index, shell, checkpoint, `i < M`, the four exact λ clauses. -/
def spCheckEdgeLocal (c : SpCert) (i : ℕ) (r : SpEdge) : Bool :=
  let K := c.mbs.length
  let den := 118400 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)
  let num := 2 ^ 32 * 3 * (c.Dd * c.Dd)
  Nat.beq r.i i && Nat.ble r.a r.b && Nat.blt r.b K && Nat.beq r.mbB (c.mbs.getD r.b 0) && Nat.blt i c.M &&
    Nat.ble (r.lamRLoN * den) (num * spRpoly c.M i r.mbB) &&
    Nat.ble (num * spRpoly c.M (i + 1) r.mbB) (r.lamRHiN * den) &&
    Nat.ble (r.lamLLoN * den) (num * spLpoly c.M (i + 1) r.mbB) &&
    Nat.ble (num * spLpoly c.M i r.mbB) (r.lamLHiN * den)

/-- All bins: local clauses and Sd's packing test on the shadow bin. -/
def spCheckBins (c : SpCert) : ℕ → List (List SpEdge) → Bool
  | _, [] => true
  | i, bin :: rest =>
      bin.all (spCheckEdgeLocal c i) && sdCheckPackBin c.wCap (bin.map SpEdge.toSd) && spCheckBins c (i + 1) rest

/-- **The dual checker**: every clause of `S2PhysCertAt (Dn/Dd) Cn` except `EdgePhysValid`
(head and suffix: Sd's checks on the shadow certificate). -/
def spCheck (c : SpCert) : Bool :=
  sdCheckHead c.toSd && spCheckBins c 0 c.bins && sdCheckSuffix c.toSd

end GwPaper.Sp
