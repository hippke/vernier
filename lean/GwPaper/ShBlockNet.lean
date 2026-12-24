-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ShBlockPrefix
import GwPaper.ShOrdBasic

/-!
# ShBlockNet: the block-driven lazy design reads whole blocks (instants)


Statement `blockDesign_net`: for the block order (`0 < r`), read `k` of the lazy design is
coordinate `k % r` of an instant, and that instant is the instant of read `r · (k / r)` (the first
read of its block). For `r = 4`, `B = Fin nInst` this is `IsNetDesign` (package `ShInstDesign`).

## Proof plan
Let `O = blockOrd B r C hC`, `hpre = bord_prefix hr hC p`, `Lk = bord r (used p (ofill p O k z))`.
* `opos_spec p O k z : Lk[k]? = some (opos p O k z)` (the `ord` field of `O` is `bord r`, `rfl`).
  `getElem?_flatMap_block hr` rewrites `Lk[k]?` as
  `(lpad (instsOf …))[k / r]?.map (fun b => (b, ⟨k % r, _⟩))`; so `opos p O k z = (b, ⟨k % r, _⟩)`
  for `b` with `(lpad …)[k/r]? = some b` (`Option.map_eq_some'`). This gives the first conjunct.
* For `k0` with `(k0 : ℕ) = r * (k / r)`: `k0 ≤ k` (`Nat.mul_div_le`), so
  `opos_eq_of_order p O hpre z k0 k _ : Lk[k0]? = some (opos p O k0 z)`; again
  `getElem?_flatMap_block` with `k0 / r = k / r` (`Nat.mul_div_cancel_left _ hr`) shows that the
  instant of `opos p O k0 z` is the same `b`.
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

variable {B : Type} [DecidableEq B] [Fintype B] {r : ℕ}

theorem blockDesign_net (hr : 0 < r) {C : ℕ} (hC : r * Fintype.card B = C) (p : Prog (B × Fin r))
    (z : Fin C → ℝ) (k : Fin C) :
    (opos p (blockOrd B r C hC) k z).2.val = (k : ℕ) % r ∧
      ∀ k0 : Fin C, (k0 : ℕ) = r * ((k : ℕ) / r) →
        (opos p (blockOrd B r C hC) k z).1 = (opos p (blockOrd B r C hC) k0 z).1 := by
  have hpre := bord_prefix hr hC p
  have h1 := opos_spec p (blockOrd B r C hC) k z
  have hfl : ∀ j : ℕ, ((blockOrd B r C hC).ord (used p (ofill p (blockOrd B r C hC) (k : ℕ) z)))[j]? =
      ((lpad (instsOf (used p (ofill p (blockOrd B r C hC) (k : ℕ) z))))[j / r]?).map
        (fun b => (b, (⟨j % r, Nat.mod_lt j hr⟩ : Fin r))) := by
    intro j
    exact getElem?_flatMap_block hr _ j
  rw [hfl] at h1
  obtain ⟨b, hb, hb2⟩ := Option.map_eq_some_iff.1 h1
  refine ⟨by rw [← hb2], ?_⟩
  intro k0 hk0
  have h2 := opos_eq_of_order p (blockOrd B r C hC) hpre z k0 (k : ℕ)
    (by rw [hk0]; exact Nat.mul_div_le _ _)
  rw [hfl] at h2
  have hdiv : (k0 : ℕ) / r = (k : ℕ) / r := by
    rw [hk0]; exact Nat.mul_div_cancel_left _ hr
  rw [hdiv, hb] at h2
  obtain ⟨b', hb', hb2'⟩ := Option.map_eq_some_iff.1 h2
  have : b' = b := by simpa using hb'.symm
  subst this
  rw [← hb2, ← hb2']

end GwPaper.Sg
