-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SgDefs
import GwPaper.SdC1e8
import GwPaper.SdC1e9
import GwPaper.SdC1e10
import GwPaper.SdCKnee

/-!
# Sd: Theorem S2 certificates for the GW model at the paper's depths (frozen interface)

Source: the S2 certificate generator,
the S2 certificate verifier (regenerated for this model: checkpoints in instants,
`cF = 3/mb`, rational `λ` ranges per bin, edge count sized for the 6 GB per-compile cap).

Targets (paper Sect. 4.2): `D90 ≤ 9.9, 29.4, 86.7` at `1e8, 1e9, 1e10` expected samples, and the
knee: at `D = 142.37` (the unlimited-cost ceiling) `2.88e10` samples (`× 1.5 = 4.32e10` operations,
"near 4.3e10"). Each certificate: data files + chunked `decide +kernel` checks of `checkEdge` (Sc)
and of the rational dual clauses.

Sd design: the four theorems below are PROVED by assembly from
`sd_cert_1e8`, `sd_cert_1e9`, `sd_cert_1e10`, `sd_cert_Knee` (files `SdC*.lean`: data in natural numbers,
dual checker `sdCheck` run by `decide +kernel`, soundness `sdCheck_sound` in `SdSound.lean`); their only
remaining `sorry`s are the soundness packages `SdSound*` and the chunk checks `sd_ok_*` (Sc's `checkEdge`).
-/

noncomputable section

namespace GwPaper.Sg

theorem cert_1e8 : S2CertAt (99 / 10) (10 ^ 8) := by
  have h := sd_cert_1e8
  norm_num at h ⊢
  exact h

theorem cert_1e9 : S2CertAt (294 / 10) (10 ^ 9) := by
  have h := sd_cert_1e9
  norm_num at h ⊢
  exact h

theorem cert_1e10 : S2CertAt (867 / 10) (10 ^ 10) := by
  have h := sd_cert_1e10
  norm_num at h ⊢
  exact h

theorem cert_knee : S2CertAt (14237 / 100) (288 * 10 ^ 8) := by
  have h := sd_cert_Knee
  norm_num at h ⊢
  exact h

end GwPaper.Sg
