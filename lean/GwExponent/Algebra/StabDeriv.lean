-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.StabFwd
import GwExponent.Algebra.StabRev

/-!
# Contexts are formal derivatives (package `StabDeriv`, STABLE sect. 1 definition of `Q_g`)

`Q_g := (∂F_g/∂y)(g(x), x)` (STABLE's definition) equals the reverse-accumulated `ctx C g` used everywhere else.

Proof plan. `stab_ctxDeriv_eq_outD` (StabFwd) and `stab_outD_eq_ctx` (StabRev).
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reverse-accumulated context equals the formal derivative `ctxDeriv`: both equal the output's
`y`-derivative `outD` (`stab_outD_eq_ctx` for the reverse side, `stab_ctxDeriv_eq_outD` for the forward side). -/
theorem stab_ctx_eq_deriv (C : Circuit ι) (g : ℕ) : ctx C g = ctxDeriv C g := by
  exact (stab_outD_eq_ctx C g).symm.trans (stab_ctxDeriv_eq_outD C g).symm

end GwExponent.Algebra
