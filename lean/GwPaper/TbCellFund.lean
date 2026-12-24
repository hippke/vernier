-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.TbLex
import GwPaper.TbLatFin

/-!
# Tb package `TbCellFund`: the tie-break nearest-point cell is a fundamental cell of `bccHom`

Statement: `tb_cell_fund : GwReach.IsFundCell bccHom tbCell`, i.e. for every `g` there is exactly one `k` with
`g - bccHom k ∈ tbCell` (`IsFundCell L F := ∀ g, ∃! i, g - L i ∈ F`).

Proof plan (fix `g`; write `b k := bccHom k`).
* Key identity: `(g - b k) - b j = g - b (k + j)` (`map_add`, `sub_sub`).
* Existence. `S := {k | sqn (g - b k) ≤ sqn g}` is finite (`tb_near_finite g`) and contains `0`
  (`map_zero`, `sub_zero`). Take `k ∈ hS.toFinset` minimising `fun k => tbKey (g - b k)`
  (`Finset.exists_min_image hS.toFinset _ ⟨0, by simp⟩`; the codomain `Lex (ℝ × Lex (ℝ × Lex (ℝ × ℝ)))` is a linear
  order). Claim `g - b k ∈ tbCell`: let `j ≠ 0`. By the key identity the competitor is `g - b (k + j)`.
  - If `k + j ∈ S`: minimality gives `tbKey (g - b k) ≤ tbKey (g - b (k + j))`; the two points differ (else
    `b j = 0`, contradicting `tb_bccHom_ne_zero j hj`), so the keys differ (`tb_key_injective`); hence `<`
    (`lt_of_le_of_ne`).
  - If `k + j ∉ S`: `sqn g < sqn (g - b (k + j))` and `sqn (g - b k) ≤ sqn g` (`k ∈ S`), so
    `tb_key_lt_of_sqn` gives `<`.
* Uniqueness. If `g - b i ∈ tbCell` and `g - b i' ∈ tbCell` with `i ≠ i'`: `g - b i' = (g - b i) - b (i' - i)` and
  `g - b i = (g - b i') - b (i - i')` (`map_sub`, `abel`); both differences are nonzero, so
  `tbKey (g - b i) < tbKey (g - b i')` and `tbKey (g - b i') < tbKey (g - b i)`: `lt_asymm`. Use
  `⟨k, hk, fun i' hi' => by_contra ...⟩` for `∃!`.
-/

open MeasureTheory Real Set Finset
open scoped ENNReal

namespace GwPaper.Ct

theorem tb_cell_fund : GwReach.IsFundCell bccHom tbCell := by
  intro g
  have hid : ∀ k j : Fin 3 → ℤ, (g - bccHom k) - bccHom j = g - bccHom (k + j) := by
    intro k j; rw [map_add, sub_sub]
  have hmem : ∀ i i' : Fin 3 → ℤ, g - bccHom i ∈ tbCell → i' ≠ i →
      tbKey (g - bccHom i) < tbKey (g - bccHom i') := by
    intro i i' hi hne
    have h := hi (i' - i) (sub_ne_zero.2 hne)
    have e : (g - bccHom i) - bccHom (i' - i) = g - bccHom i' := by
      rw [hid]; congr 2; abel
    rwa [e] at h
  have hS := tb_near_finite g
  obtain ⟨k, hkS, hkmin⟩ := Finset.exists_min_image hS.toFinset (fun k => tbKey (g - bccHom k))
    ⟨0, by simp⟩
  have hk : sqn (g - bccHom k) ≤ sqn g := by simpa using hkS
  have hex : g - bccHom k ∈ tbCell := by
    intro j hj
    rw [hid]
    by_cases hmemS : k + j ∈ hS.toFinset
    · have hle := hkmin (k + j) hmemS
      refine lt_of_le_of_ne hle ?_
      intro h
      have h2 := tb_key_injective h
      have h3 : bccHom (k + j) = bccHom k := by
        have := congrArg (fun x => g - x) h2
        simpa using this
      rw [map_add] at h3
      exact tb_bccHom_ne_zero j hj (by simpa using h3)
    · have h1 : ¬ sqn (g - bccHom (k + j)) ≤ sqn g := by simpa using hmemS
      exact tb_key_lt_of_sqn _ _ (lt_of_le_of_lt hk (lt_of_not_ge h1))
  refine ⟨k, hex, fun i' hi' => ?_⟩
  by_contra hne
  exact lt_asymm (hmem k i' hex hne) (hmem i' k hi' (Ne.symm hne))

end GwPaper.Ct
