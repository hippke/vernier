-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SdSoundBins
import GwPaper.SdSumLemmas

/-!
# Sd: the λ-range clauses of `S2CertAt` from the integer test (package)

`lamGW mb D c = epsInst · mb · gOrient c / D²` with `epsInst = 2 · (24/100) / 2960 = 3/18500`,
`gOrient c = ((1 + c²)²/4 + c²)/(8/10)`. At `D = Dn/Dd`, `c = i/M`:
`gOrient (i/M) = 5 ((M² + i²)² + 4 i² M²) / (16 M⁴)`, hence
`lamGW mb (Dn/Dd) (i/M) = 15 · sdGpoly M i mb · Dd² / (296000 · M⁴ · Dn²)`.

Proof plans:
* `sd_lamGW_eq`: `unfold lamGW epsInst gOrient sdGpoly`; `push_cast`; `field_simp`; `ring`
  (needs `(M : ℝ) ≠ 0`, `(Dd : ℝ) ≠ 0`, `(Dn : ℝ) ≠ 0`).
* `sd_lam_range`: `sdCheckEdgeLocal_spec` gives the two natural-number inequalities; cast them to `ℝ`
  (`exact_mod_cast`), rewrite `lamLo = lamLoN / 2^32` with `sd_mkRat_cast` (the `toEdgeQ` field is
  `mkRat lamLoN (2^32)`; `simp only [SdEdge.toEdgeQ]`), use `sd_lamGW_eq` (with `i + 1` for the upper end:
  `((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1` by `push_cast`), and conclude with `div_le_div_iff₀` (all denominators
  positive).
-/

namespace GwPaper.Sg

theorem sd_lamGW_eq (mb Dn Dd M i : ℕ) (hDn : 0 < Dn) (hDd : 0 < Dd) (hM : 0 < M) :
    lamGW mb ((Dn : ℝ) / Dd) ((i : ℝ) / M) =
      15 * (sdGpoly M i mb : ℝ) * ((Dd : ℝ) ^ 2) / (296000 * (M : ℝ) ^ 4 * (Dn : ℝ) ^ 2) := by
  have hDn' : (Dn : ℝ) ≠ 0 := by exact_mod_cast hDn.ne'
  have hDd' : (Dd : ℝ) ≠ 0 := by exact_mod_cast hDd.ne'
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold lamGW epsInst gOrient sdGpoly
  push_cast
  field_simp
  ring

theorem sd_lam_range {c : SdCert} {i : ℕ} {r : SdEdge} (hDn : 0 < c.Dn) (hDd : 0 < c.Dd) (hM : 0 < c.M)
    (h : sdCheckEdgeLocal c i r = true) :
    ((r.toEdgeQ.lamLo : ℚ) : ℝ) ≤ lamGW r.mbB ((c.Dn : ℝ) / c.Dd) ((i : ℝ) / c.M) ∧
      lamGW r.mbB ((c.Dn : ℝ) / c.Dd) (((i : ℝ) + 1) / c.M) ≤ ((r.toEdgeQ.lamHi : ℚ) : ℝ) := by
  obtain ⟨_, _, _, _, h5, h6⟩ := sdCheckEdgeLocal_spec h
  have hM0 : (0 : ℝ) < (c.M : ℝ) := by exact_mod_cast hM
  have hDn0 : (0 : ℝ) < (c.Dn : ℝ) := by exact_mod_cast hDn
  have hDd0 : (0 : ℝ) < (c.Dd : ℝ) := by exact_mod_cast hDd
  have h5' : ((r.lamLoN * (296000 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) : ℕ) : ℝ) ≤
      ((2 ^ 32 * 15 * (c.Dd * c.Dd) * sdGpoly c.M i r.mbB : ℕ) : ℝ) := by
    exact_mod_cast h5
  have h6' : ((2 ^ 32 * 15 * (c.Dd * c.Dd) * sdGpoly c.M (i + 1) r.mbB : ℕ) : ℝ) ≤
      ((r.lamHiN * (296000 * (c.M * c.M * c.M * c.M) * (c.Dn * c.Dn)) : ℕ) : ℝ) := by
    exact_mod_cast h6
  push_cast at h5' h6'
  have hi1 : ((i : ℝ) + 1) / (c.M : ℝ) = (((i + 1 : ℕ)) : ℝ) / (c.M : ℝ) := by push_cast; ring
  simp only [SdEdge.toEdgeQ]
  rw [sd_mkRat_cast _ _ (by positivity), sd_mkRat_cast _ _ (by positivity), hi1,
    sd_lamGW_eq _ _ _ _ _ hDn hDd hM, sd_lamGW_eq _ _ _ _ _ hDn hDd hM]
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h5']
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h6']

end GwPaper.Sg
