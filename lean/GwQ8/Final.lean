-- SPDX-License-Identifier: GPL-3.0-or-later
import GwQ4.GaussModel
import GwQ5.Main
import GwQ5.Headline

/-!
# Q8: the reachable top bound for Gaussian data, with no numeric hypothesis

Combines Q4 (`GwQ1.q1_certified_gauss_std`, `GwQ1.maxTest_achieves_exact_gauss`: Q1 with the data model
"N independent cells, `Y_i = ‖Z_i + s_i‖²`, `Z_i` iid standard Gaussian in `ℝ⁴`") with Q5 (`GwQ5.hcert_kernel`,
`GwQ5.hpow_kernel`: Q1's power inequality proved by kernel evaluation, `decide +kernel`, no `native_decide`).

* `q1_gauss_headline`: D = 145.263 (`Dcert = 145263/1000`), the statement of `q1_certified_gauss_std`
 without its hypothesis `hcert` (discharged by `hcert_kernel`, M = 200 000, J = 150).
* `q1_gauss_kernel`: D = 145.26 (`7263/50`), from `hpow_kernel` (M = 20 000, J = 110), Q1's exact size
 certificate `size_cert_exact` and the Gaussian bridge `maxTest_achieves_exact_gauss`.
* `*_sig` versions: the same for every signal family `sig` with `‖sig c‖² = λ(D, c)` on `[0, 1]`.

`Ncells = 41177·10^18`, `tThr = 2·60.7963 = 121.5926`, size `≤ 1/100` (exact law of the maximum),
population-averaged power `≥ 9/10`.
-/

open MeasureTheory Set GwQ1
open scoped ENNReal

namespace GwQ8

/-- **Reachable top bound, Gaussian data, D = 145.263, hypothesis-free**:
`GwQ1.q1_certified_gauss_std` with `hcert := GwQ5.hcert_kernel`. -/
theorem q1_gauss_headline :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells (sigStd Dcert) (maxTest Ncells tThr) :=
  q1_certified_gauss_std GwQ5.hcert_kernel

/-- `q1_gauss_headline` for every signal family of squared norm `λ(145.263, c)`. -/
theorem q1_gauss_headline_sig (sig : ℝ → E4)
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf Dcert c) :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells sig (maxTest Ncells tThr) :=
  q1_certified_gauss GwQ5.hcert_kernel sig hsig

/-- `q1_gauss_kernel_sig`: Gaussian data, D = 145.26, every signal family of squared norm `λ(145.26, c)`. -/
theorem q1_gauss_kernel_sig (sig : ℝ → E4)
    (hsig : ∀ c ∈ Icc (0 : ℝ) 1, ‖sig c‖ ^ 2 = lamOf (7263 / 50) c) :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells sig (maxTest Ncells tThr) :=
  maxTest_achieves_exact_gauss Ncells 110 20000 (by norm_num) GwQ5.Dk tThr (1 / 100) (9 / 10)
    tThr_nonneg (by norm_num) size_cert_exact GwQ5.hpow_kernel sig hsig

/-- **Reachable top bound, Gaussian data, D = 145.26, hypothesis-free** (standard signal
direction `sigStd D c = √λ(D,c) e₁`). -/
theorem q1_gauss_kernel :
    gaussCells Ncells 0 (maxTest Ncells tThr) ≤ ENNReal.ofReal (1 / 100) ∧
      ENNReal.ofReal (9 / 10) ≤ popPowerG Ncells (sigStd (7263 / 50)) (maxTest Ncells tThr) :=
  q1_gauss_kernel_sig (sigStd (7263 / 50)) (fun c _ => norm_sigStd_sq (7263 / 50) c)

end GwQ8
