-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CtDefs
import GwPaper.NvDefs

/-!
# Tf: a kernel-checkable lower bound of the truncated non-central chi-square series (any even dof)

`ncPart d J μ x = Σ_{j<J} poisW(μ, j) · chiSf(d-1+j, x)`, so that `ncCdf d λ x ≤ 1 - ncPart d J (λ/2) x`
(`tf_ncCdf_le_trunc`, package `TfNcTrunc`). `tfNcLo p d J μn μd xn xd` computes a fixed-point lower bound
`acc / 2^p` of `ncPart d J (μn/μd) (xn/xd)` with floor rounding (all quantities are nonnegative and every step is
monotone), from lower enclosures of `e^{-μ}` and `e^{-x/2}` by Nv's `ivExp` (`GwPaper.NvDefs`, frozen; soundness
`GwPaper.Nv.mem_ivExp`). Recursions (O(J + d) steps): `p_{j+1} = p_j μ/(j+1)`, `t_{i+1} = t_i (x/2)/(i+1)`,
`c_0 = Σ_{i<d} t_i`, `c_{j+1} = c_j + t_{d+j}`, `acc = Σ_j p_j c_j`.
`tfTabOk` checks a chunk of table entries `(Ln, Tn)`: `1 - acc/2^p ≤ Tn/2^64` at `μ = Ln/2^21` (`λ = Ln/2^20`).
-/

open Real Finset

namespace GwPaper.Ct

/-- The truncated series `Σ_{j<J} poisW(μ, j) chiSf(d-1+j, x)`. -/
noncomputable def ncPart (d J : ℕ) (μ x : ℝ) : ℝ :=
  ∑ j ∈ range J, GwQ1.poisW μ j * GwQ1.chiSf (d - 1 + j) x

/-- Inner loop: `(c, t)` after adding `n` further terms `t_i`, `i = i0 .. i0+n-1`, starting from `t = t_{i0}`
(lower bounds; `t_{i+1} = ⌊t_i xn / (2 xd (i+1))⌋`). Returns `(Σ t_i, t_{i0+n})`. -/
def tfChiLoop (xn xd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, t => (c, t)
  | n + 1, i, c, t => tfChiLoop xn xd n (i + 1) (c + t) (t * xn / (2 * xd * (i + 1)))

/-- Outer loop over `j`: state `(j, p_j, c_j, t_{d-1+j+1}, acc)`; `S = 2^p`. -/
def tfNcLoop (S d μn μd xn xd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | n + 1, j, p, c, t, acc =>
      tfNcLoop S d μn μd xn xd n (j + 1) (p * μn / (μd * (j + 1))) (c + t)
        (t * xn / (2 * xd * (d + j + 1))) (acc + p * c / S)

/-- Fixed-point lower bound (scale `2^p`) of `ncPart d J (μn/μd) (xn/xd)`; `none` if an exponential enclosure fails. -/
def tfNcLo (p d J μn μd xn xd : ℕ) : Option ℕ :=
  match Nv.ivExp p (Nv.ivRat p (-(μn : ℤ)) μd), Nv.ivExp p (Nv.ivRat p (-(xn : ℤ)) (2 * xd)) with
  | some (pl, _), some (el, _) =>
      if pl < 0 ∨ el < 0 then none else
        let ct := tfChiLoop xn xd d 0 0 el.toNat
        some (tfNcLoop (2 ^ p) d μn μd xn xd J 0 pl.toNat ct.1 ct.2 0)
  | _, _ => none

/-- Check of one table entry `(Ln, Tn)`: `(2^p - acc) 2^64 ≤ Tn 2^p` with `acc` the lower bound at `μ = Ln / 2^21`. -/
def tfEntryOk (p d J xn xd : ℕ) (e : ℕ × ℕ) : Bool :=
  match tfNcLo p d J e.1 (2 ^ 21) xn xd with
  | some acc => decide (acc ≤ 2 ^ p) && decide ((2 ^ p - acc) * 2 ^ 64 ≤ e.2 * 2 ^ p)
  | none => false

/-- Check of a chunk of table entries with a common truncation length `J`. -/
def tfTabOk (p d J xn xd : ℕ) (l : List (ℕ × ℕ)) : Bool := l.all (tfEntryOk p d J xn xd)

end GwPaper.Ct
