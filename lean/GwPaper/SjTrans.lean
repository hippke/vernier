-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.SjOperand

/-!
# SjTrans: the real-word translation of a complex-word program has the same path


Statement `toReal_sem`: for every complex-word program `p`, real data `x`, complex read registers
`rds` and operation results `env`, the translated program started with the real registers
`rds.flatMap cSplit` and the same `env`
* gives the same output as `p` on the complex data `cData x`, and
* uses as operands exactly the split complex operand positions, in the same order:
  `refs (cToReal p) x (rds.flatMap cSplit) env = (refs p (cData x) rds env).flatMap cSplit`.
Corollaries at the start of the program (`rds = []`, `env = []`): `out_toReal`, `refs_toReal`.

## Proof plan
Prove `toReal_sem` by recursion on `p` with equation-compiler pattern matching (as Q13's
`agree_all`: `| .halt d, x, rds, env => …`, recursive calls on `next` and `next v`).
* `halt d`: `simp [cToReal, out, refs]` (both `refs` are `[]`, `[].flatMap _ = []`).
* `read q next`: `cToReal (read q next) = read (cRe q) (read (cIm q) (cToReal next))` (`rfl`);
  `simp only [cToReal, out, refs]` turns the left sides into those of `cToReal next` at registers
  `rds.flatMap cSplit ++ [cRe q] ++ [cIm q]`; rewrite this as `(rds ++ [q]).flatMap cSplit`
  (`← flatMap_cSplit_append`) and apply the recursive call `toReal_sem next x (rds ++ [q]) env`.
* `op n w f args next`: `simp only [cToReal, out, refs]`; set
  `v := opv (cData x) rds env f args`; rewrite the real operation value with
  `opv_toReal x rds env f args` (now both continue with `next v`, `env ++ [v]`), the real operand list
  with `opRefs_toReal rds args`; use `List.flatMap_append` on the right; apply the recursive call
  `toReal_sem (next v) x rds (env ++ [v])` to both components.

Check (compiled on a scratch file with the `SjOperand` lemmas as `sorry`): this proof works.
```
  | .halt d, x, rds, env => simp [cToReal, out, refs]
  | .read q next, x, rds, env =>
      have ih := toReal_sem next x (rds ++ [q]) env
      rw [flatMap_cSplit_append] at ih
      simpa only [cToReal, out, refs] using ih
  | .op n w f args next, x, rds, env =>
      have ih := toReal_sem (next (opv (cData x) rds env f args)) x rds
        (env ++ [opv (cData x) rds env f args])
      simp only [cToReal, out, refs]
      rw [opv_toReal, opRefs_toReal, List.flatMap_append]
      exact ⟨ih.1, by rw [ih.2]⟩
```
(replace `:= by sorry` by the match arms, i.e. `theorem toReal_sem : ∀ …, … ∧ …` followed directly by
the arms.)
-/

noncomputable section

open MeasureTheory Finset GWCeiling.Q13 GWCeiling.Q13.Prog

namespace GwPaper.Sg

theorem toReal_sem : ∀ (p : Prog CPos) (x : Coord → ℝ) (rds : List CPos) (env : List ℝ),
    out (cToReal p) x (rds.flatMap cSplit) env = out p (cData x) rds env ∧
      refs (cToReal p) x (rds.flatMap cSplit) env = (refs p (cData x) rds env).flatMap cSplit := by
  intro p x rds env
  match p, x, rds, env with
  | .halt d, x, rds, env => simp [cToReal, out, refs]
  | .read q next, x, rds, env =>
      have ih := toReal_sem next x (rds ++ [q]) env
      rw [flatMap_cSplit_append] at ih
      simpa only [cToReal, out, refs] using ih
  | .op n w f args next, x, rds, env =>
      have ih := toReal_sem (next (opv (cData x) rds env f args)) x rds
        (env ++ [opv (cData x) rds env f args])
      simp only [cToReal, out, refs]
      rw [opv_toReal, opRefs_toReal, List.flatMap_append]
      exact ⟨ih.1, by rw [ih.2]⟩

theorem out_toReal (p : Prog CPos) (x : Coord → ℝ) :
    out (cToReal p) x [] [] = out p (cData x) [] [] := by
  simpa using (toReal_sem p x [] []).1

theorem refs_toReal (p : Prog CPos) (x : Coord → ℝ) :
    refs (cToReal p) x [] [] = (refs p (cData x) [] []).flatMap cSplit := by
  simpa using (toReal_sem p x [] []).2

end GwPaper.Sg
