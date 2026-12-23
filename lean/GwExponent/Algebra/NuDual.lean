-- SPDX-License-Identifier: GPL-3.0-or-later
import GwExponent.Algebra.NuSymT

/-!
# Dual certificates for the re-decomposition norm (package `NuDual`)

Source: NORMN.md Prop 2 (b): `ν_C(P) = max { ⟨P, G⟩ : G ∈ Sym^j, ‖P_{V_σ} G‖ ≤ 1 ∀ σ }`. Formalised: the weak
duality direction (`≥`), which is what certifies lower bounds on `ν` (the "certified dual" of `normn/nuopt.py`).
`‖P_V G‖ ≤ 1` is written as `⟨t, G⟩ ≤ ‖t‖` for all `t ∈ V`. Strong duality is not formalised (see report).

Statements.
* `nu_weak_dual`: generic: spaces `V a` (predicates), `P = Sym(∑_{a ∈ s} t_a)` with `t_a ∈ V a`, `G` symmetric with
  `⟨t, G⟩ ≤ ‖t‖` on every `V a`: `⟨P, G⟩ ≤ ∑_a ‖t_a‖`.
* `nu_weak_dual_own`: for the circuit's own spaces: `OwnDecomp C j d P N` and such a `G` give `⟨P, G⟩ ≤ N`.

Proof plan.
* `nu_weak_dual`: `wInner P G = wInner (symT X) G` (`funext`/`Finset.sum_congr` from `hP`), `= wInner X (symT G)`
  (`nu_wInner_symT`), `= wInner X G` (`hG`), `= ∑_a wInner (t a) G` (unfold `wInner`, `Finset.sum_mul`,
  `Finset.sum_comm`), each `≤ ‖t a‖`.
* `nu_weak_dual_own`: unfold `OwnDecomp`; `nu_weak_dual` with `s = shapes j d`, `V σ = ownSpace C (canonChain j σ)`;
  then the cost bound.
-/

open Finset

namespace GwExponent.Algebra

open GwExponent.Streaming

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem nu_weak_dual {α : Type*} (s : Finset α) (V : α → ((Fin j → ι) → ℝ) → Prop)
    (t : α → (Fin j → ι) → ℝ) (ht : ∀ a ∈ s, V a (t a)) (G : (Fin j → ι) → ℝ)
    (hG : ∀ w, symT G w = G w) (hdual : ∀ a ∈ s, ∀ T, V a T → wInner T G ≤ tNorm T)
    (P : (Fin j → ι) → ℝ) (hP : ∀ w, P w = symT (fun w' => ∑ a ∈ s, t a w') w) :
    wInner P G ≤ ∑ a ∈ s, tNorm (t a) := by
  have hPeq : P = symT (fun w' => ∑ a ∈ s, t a w') := funext hP
  have hGeq : symT G = G := funext hG
  have hsum : wInner (fun w' => ∑ a ∈ s, t a w') G = ∑ a ∈ s, wInner (t a) G := by
    unfold wInner
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  calc wInner P G = wInner (symT (fun w' => ∑ a ∈ s, t a w')) G := by rw [hPeq]
    _ = wInner (fun w' => ∑ a ∈ s, t a w') (symT G) := nu_wInner_symT _ _
    _ = wInner (fun w' => ∑ a ∈ s, t a w') G := by rw [hGeq]
    _ = ∑ a ∈ s, wInner (t a) G := hsum
    _ ≤ ∑ a ∈ s, tNorm (t a) := Finset.sum_le_sum fun a ha => hdual a ha (t a) (ht a ha)

theorem nu_weak_dual_own (C : Circuit ι) {d : ℕ} {P : (Fin j → ι) → ℝ} {N : ℝ} (hP : OwnDecomp C j d P N)
    (G : (Fin j → ι) → ℝ) (hG : ∀ w, symT G w = G w)
    (hdual : ∀ σ ∈ shapes j d, ∀ T, ownSpace C (canonChain j σ) T → wInner T G ≤ tNorm T) :
    wInner P G ≤ N := by
  obtain ⟨t, ht, hPt, hcost⟩ := hP
  exact (nu_weak_dual (shapes j d) (fun σ => ownSpace C (canonChain j σ)) t ht G hG hdual P hPt).trans hcost

end GwExponent.Algebra
