-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs

/-!
# TcDefs: definitions of sub-part Tc (group Ct)

* `cellImg A O s F k`: the mapped cell `{O + A (bccHom k + s + x) | x ∈ F}` of the BCC lattice point `k` of a bank
  `θ = O + A (N + s)` (`twins_bank.py` header, `bank.c` geometry), for a fundamental cell `F` of `bccHom`
  (`TbMain.tb_exists_fundCell`).
No other definitions: every Tc statement is written with the explicit rule-template expression
`O + A (bccHom (cellIdx hF (A⁻¹ (θ - O) - s)) + s)`, which is `TfMain.ruleT` by `rfl`.
-/

open Matrix

namespace GwPaper.Ct

/-- The mapped cell `{O + A (bccHom k + s + x) | x ∈ F}` of the lattice point `k`. -/
noncomputable def cellImg (A : Matrix (Fin 3) (Fin 3) ℝ) (O s : Fin 3 → ℝ) (F : Set (Fin 3 → ℝ))
    (k : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  (fun x => O + A *ᵥ (bccHom k + s + x)) '' F

end GwPaper.Ct
